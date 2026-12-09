package main

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"math"
	"net"
	"net/http"
	"net/http/httptest"
	"os"
	"os/exec"
	"path/filepath"
	"reflect"
	"regexp"
	"slices"
	"strconv"
	"strings"
	"sync"
	"syscall"
	"testing"
	"time"

	"github.com/modelcontextprotocol/go-sdk/mcp"
	"go.yaml.in/yaml/v4"
)

const specExample = `
mode: http
port: 8080

servers:
  git:
    tools:
      - name: log
        description: Show recent commits.
        command: git
        args: [log, --oneline, {param: count}, "--", {param: paths}]
        params:
          - {name: count, type: integer, flag: "--max-count=", min: 1, max: 100, default: 20}
          - {name: paths, type: array, max_items: 10}
        timeout: 45s
        max_output: 1MiB
        env:
          values: {NO_COLOR: "1"}
          inherit: [GH_TOKEN]
    api_keys:
      - laptop: "$argon2id$v=19$m=65536,t=2,p=1$<salt>$<hash>"
  json:
    tools:
      - name: query
        description: Run a jq filter over a JSON document.
        command: jq
        args: [{param: filter}]
        params:
          - {name: filter, type: string, required: true, max_length: 500}
          - {name: document, type: string, required: true}
        stdin: {param: document}
`

func toolYAML(lines ...string) string {
	return "servers:\n  s:\n    tools:\n      - name: t\n        command: echo\n        " +
		strings.Join(lines, "\n        ") + "\n"
}

func TestParseExample(t *testing.T) {
	c, err := parseConfig([]byte(specExample))
	if err != nil {
		t.Fatal(err)
	}
	if c.Mode != "http" || c.Port != 8080 || len(c.Servers) != 2 {
		t.Fatalf("mode %q, port %d, %d servers", c.Mode, c.Port, len(c.Servers))
	}

	git := c.Servers["git"]
	if want := []*apiKey{{name: "laptop", argon2id: "$argon2id$v=19$m=65536,t=2,p=1$<salt>$<hash>"}}; !reflect.DeepEqual(git.APIKeys, want) {
		t.Errorf("api_keys = %+v", git.APIKeys[0])
	}
	log := git.Tools[0]
	if log.Name != "log" || log.Description != "Show recent commits." || log.Command != "git" {
		t.Errorf("log tool = %+v", log)
	}
	if want := []arg{{literal: "log"}, {literal: "--oneline"}, {param: "count"}, {literal: "--"}, {param: "paths"}}; !reflect.DeepEqual(log.Args, want) {
		t.Errorf("args = %+v", log.Args)
	}
	if log.Timeout != 45*time.Second || log.MaxOutput != 1<<20 || log.Stdin != nil {
		t.Errorf("timeout %s, max_output %s, stdin %v", log.Timeout, log.MaxOutput, log.Stdin)
	}
	if want := (env{Values: map[string]string{"NO_COLOR": "1"}, Inherit: []string{"GH_TOKEN"}}); !reflect.DeepEqual(log.Env, want) {
		t.Errorf("env = %+v", log.Env)
	}
	count, paths := log.Params[0], log.Params[1]
	if count.Name != "count" || count.Type != "integer" || count.Flag != "--max-count=" ||
		*count.Min != 1 || *count.Max != 100 || count.Default != json.Number("20") || count.Required {
		t.Errorf("count = %+v", count)
	}
	if paths.Type != "array" || *paths.MaxItems != 10 || paths.MaxLength != nil || paths.Default != nil {
		t.Errorf("paths = %+v", paths)
	}

	query := c.Servers["json"].Tools[0]
	if query.Timeout != 30*time.Second || query.MaxOutput != 256<<10 {
		t.Errorf("defaults: timeout %s, max_output %s", query.Timeout, query.MaxOutput)
	}
	if query.Stdin == nil || query.Stdin.Param != "document" || len(c.Servers["json"].APIKeys) != 0 {
		t.Errorf("stdin = %+v, api_keys = %v", query.Stdin, c.Servers["json"].APIKeys)
	}
	if f := query.Params[0]; !f.Required || *f.MaxLength != 500 || f.re != nil {
		t.Errorf("filter = %+v", f)
	}
}

func TestParseValid(t *testing.T) {
	tests := []struct {
		name, yaml string
		check      func(*testing.T, *config)
	}{
		{"empty file is local mode", "", func(t *testing.T, c *config) {
			t.Helper()
			if c.Mode != "local" || len(c.Servers) != 0 {
				t.Errorf("mode %q, servers %v", c.Mode, c.Servers)
			}
		}},
		{"local mode ignores port", "mode: local\nport: 0\n", nil},
		{"empty server", "servers: {s: }\n", func(t *testing.T, c *config) {
			t.Helper()
			if c.Servers["s"] == nil {
				t.Error("server is nil")
			}
		}},
		{"unknown keys ignored", "color: blue\n" + toolYAML("shell: true", "args: [{param: x, extra: 1}]",
			"params: [{name: x, type: string, secret: yes}]", "env: {values: {A: b}, clear: true}"), func(t *testing.T, c *config) {
			t.Helper()
			if tl := c.Servers["s"].Tools[0]; tl.Args[0].param != "x" || tl.Env.Values["A"] != "b" {
				t.Errorf("tool = %+v", tl)
			}
		}},
		{"non-string literals keep their text", toolYAML("args: [1, true, 1.50, '']"), func(t *testing.T, c *config) {
			t.Helper()
			if want := []arg{{literal: "1"}, {literal: "true"}, {literal: "1.50"}, {}}; !reflect.DeepEqual(c.Servers["s"].Tools[0].Args, want) {
				t.Errorf("args = %+v", c.Servers["s"].Tools[0].Args)
			}
		}},
		{"null timeout and max_output keep the defaults", toolYAML("timeout:", "max_output: ~"), func(t *testing.T, c *config) {
			t.Helper()
			if tl := c.Servers["s"].Tools[0]; tl.Timeout != 30*time.Second || tl.MaxOutput != 256<<10 {
				t.Errorf("timeout %s, max_output %s", tl.Timeout, tl.MaxOutput)
			}
		}},
		{"units", toolYAML("timeout: 1m30s", "max_output: 2MB"), func(t *testing.T, c *config) {
			t.Helper()
			if tl := c.Servers["s"].Tools[0]; tl.Timeout != 90*time.Second || tl.MaxOutput != 2_000_000 {
				t.Errorf("timeout %s, max_output %s", tl.Timeout, tl.MaxOutput)
			}
		}},
		{"pattern is anchored", toolYAML("args: [{param: x}]", "params: [{name: x, type: string, pattern: 'a|b'}]"), func(t *testing.T, c *config) {
			t.Helper()
			re := c.Servers["s"].Tools[0].Params[0].re
			if re == nil || !re.MatchString("a") || !re.MatchString("b") || re.MatchString("ab") || re.MatchString("xa") {
				t.Errorf("re = %v", re)
			}
		}},
		{"limits on the types they apply to", toolYAML("args: [{param: s}, {param: i}, {param: n}, {param: b}, {param: a}]", "params:",
			"  - {name: s, type: string, enum: [x, y], pattern: '[a-z]', max_length: 1, default: x}",
			"  - {name: i, type: integer, min: 0, max: 9, default: 3}",
			"  - {name: n, type: number, min: 0.5, max: 1.5, default: 1.25}",
			"  - {name: b, type: boolean, flag: --verbose, default: true}",
			"  - {name: a, type: array, enum: [x, y], pattern: '[a-z]', max_length: 1, max_items: 2, default: [x, y]}"), nil},
		{"stdin default may start with a dash", toolYAML("stdin: {param: x}", "params: [{name: x, type: string, default: '-x'}]"), nil},
		{"same tool name in two servers", "servers:\n  a: {tools: [{name: t, command: echo}]}\n  b: {tools: [{name: t, command: echo}]}\n", nil},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			c, err := parseConfig([]byte(tt.yaml))
			if err != nil {
				t.Fatal(err)
			}
			if tt.check != nil {
				tt.check(t, c)
			}
		})
	}
}

func TestParseErrors(t *testing.T) {
	param := func(p string) string { return toolYAML("args: [{param: x}]", "params: [{name: x, "+p+"}]") }
	tests := []struct {
		name, yaml, want string
	}{
		{"malformed yaml", "servers: [", "yaml"},
		{"unknown mode", "mode: tcp\n", `mode "tcp"`},
		{"http without port", "mode: http\n", "port 1-65535"},
		{"http port too large", "mode: http\nport: 65536\n", "port 1-65535"},
		{"server name", "servers: {'a b': {}}\n", `server "a b"`},
		{"tool name", "servers: {s: {tools: [{name: a.b, command: echo}]}}\n", `server "s": tool 1: name`},
		{"tool without name", "servers: {s: {tools: [{command: echo}]}}\n", `server "s": tool 1: name`},
		{"null tool", "servers: {s: {tools: [~]}}\n", `server "s": tool 1`},
		{"duplicate tool in a server", "servers: {s: {tools: [{name: t, command: a}, {name: t, command: b}]}}\n", `full name "s_t" is already used by server "s" tool "t"`},
		{"duplicate full name across servers", "servers:\n  a: {tools: [{name: b_c, command: x}]}\n  a_b: {tools: [{name: c, command: x}]}\n",
			`server "a_b" tool "c": full name "a_b_c" is already used by server "a" tool "b_c"`},
		{"api key without name", "servers: {s: {api_keys: [{\"\": x}]}}\n", `server "s": api_keys entry 1 needs a name and a hash`},
		{"api key without hash", "servers: {s: {api_keys: [{a: x}, {b: \"\"}]}}\n", `server "s": api_keys entry 2 needs a name and a hash`},
		{"api key in the old form", "servers: {s: {api_keys: [{name: a, argon2id: x}]}}\n", `an api_keys entry must be a single NAME: HASH pair`},

		{"zero timeout", toolYAML("timeout: 0s"), `server "s": tool "t": timeout must be > 0`},
		{"negative timeout", toolYAML("timeout: -1s"), "timeout must be > 0"},
		{"timeout without unit", toolYAML("timeout: 30"), "line 6: time: missing unit"},
		{"timeout not a duration", toolYAML("timeout: soon"), "line 6: time: invalid duration"},
		{"max_output unit", toolYAML("max_output: 1XB"), `line 6: invalid size "1XB"`},
		{"max_output negative", toolYAML("max_output: -1"), `invalid size "-1"`},
		{"arg is a list", toolYAML("args: [[a]]"), "line 6: an arg must be a string or {param: NAME}"},
		{"arg map without param", toolYAML("args: [{parm: x}]"), "an arg must be a string or {param: NAME}"},

		{"param without name", toolYAML("params: [{type: string}]"), `tool "t": param 1: needs a name`},
		{"duplicate param", toolYAML("args: [{param: x}]", "params: [{name: x, type: string}, {name: x, type: string}]"), `param "x": defined more than once`},
		{"unknown arg reference", toolYAML("args: [{param: y}]"), `tool "t": args reference unknown param "y"`},
		{"unknown stdin reference", toolYAML("stdin: {param: y}"), `stdin references unknown param "y"`},
		{"stdin without param", toolYAML("stdin: {}"), `stdin references unknown param ""`},
		{"stdin param not a string", toolYAML("stdin: {param: x}", "params: [{name: x, type: array}]"), `param "x": used for stdin, so it must be type string`},
		{"param never referenced", toolYAML("params: [{name: x, type: string}]"), `param "x": must be referenced exactly once in args or stdin, found 0`},
		{"param referenced twice in args", toolYAML("args: [{param: x}, {param: x}]", "params: [{name: x, type: string}]"), `param "x": must be referenced exactly once in args or stdin, found 2`},
		{"param in args and stdin", toolYAML("args: [{param: x}]", "stdin: {param: x}", "params: [{name: x, type: string}]"), "found 2 references"},

		{"missing type", param("flag: -x"), `param "x": type ""`},
		{"unknown type", param("type: text"), `param "x": type "text"`},
		{"max_length on integer", param("type: integer, max_length: 3"), `param "x": enum, pattern and max_length apply only to string and array, not integer`},
		{"enum on number", param("type: number, enum: [a]"), "apply only to string and array, not number"},
		{"pattern on boolean", param("type: boolean, flag: -x, pattern: a"), "apply only to string and array, not boolean"},
		{"min on string", param("type: string, min: 1"), `param "x": min and max apply only to integer and number, not string`},
		{"max on array", param("type: array, max: 1"), "min and max apply only to integer and number, not array"},
		{"max on boolean", param("type: boolean, flag: -x, max: 1"), "min and max apply only to integer and number, not boolean"},
		{"max_items on string", param("type: string, max_items: 1"), `param "x": max_items applies only to array, not string`},
		{"max_items on integer", param("type: integer, max_items: 1"), "max_items applies only to array, not integer"},
		{"boolean without flag", param("type: boolean"), `param "x": boolean needs a flag`},
		{"boolean flag ending in =", param("type: boolean, flag: --x="), `boolean needs a flag that does not end in "=", got "--x="`},
		{"pattern does not compile", param("type: string, pattern: '('"), `param "x": pattern: error parsing regexp`},
		{"pattern closing the anchor group", param("type: string, pattern: 'a)|(b'"), `param "x": pattern: error parsing regexp`},

		{"default of the wrong type", param("type: integer, default: many"), `server "s": tool "t": param "x": default: `},
		{"default above max", param("type: integer, max: 20, default: 25"), `param "x": default: `},
		{"default not in enum", param("type: string, enum: [a, b], default: c"), `param "x": default: `},
		{"default longer than max_length", param("type: string, max_length: 2, default: abc"), `param "x": default: `},
		{"default fails pattern", param("type: string, pattern: '[a-z]+', default: abc1"), `param "x": default: `},
		{"default with too many items", param("type: array, max_items: 1, default: [a, b]"), `param "x": default: `},
		{"default starting with a dash", param("type: string, default: '-x'"), `param "x": default: `},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			c, err := parseConfig([]byte(tt.yaml))
			if err == nil {
				t.Fatalf("no error, config = %+v", c)
			}
			if !strings.Contains(err.Error(), tt.want) {
				t.Errorf("error %q does not contain %q", err, tt.want)
			}
		})
	}
}

func TestParseSize(t *testing.T) {
	tests := []struct {
		in   string
		want size
		str  string
	}{
		{"0", 0, "0B"},
		{"4096", 4096, "4KiB"},
		{"500B", 500, "500B"},
		{"1KB", 1000, "1KB"},
		{"3MB", 3_000_000, "3MB"},
		{"2GB", 2_000_000_000, "2GB"},
		{"256KiB", 256 << 10, "256KiB"},
		{"1MiB", 1 << 20, "1MiB"},
		{"1024KiB", 1 << 20, "1MiB"},
		{"5GiB", 5 << 30, "5GiB"},
		{"8589934591GiB", 8589934591 << 30, "8589934591GiB"},
	}
	for _, tt := range tests {
		got, err := parseSize(tt.in)
		if err != nil || got != tt.want || got.String() != tt.str {
			t.Errorf("parseSize(%q) = %d (%s), %v; want %d (%s)", tt.in, got, got, err, tt.want, tt.str)
		}
		if back, err := parseSize(got.String()); err != nil || back != got {
			t.Errorf("parseSize(%q) = %d, %v; want %d", got.String(), back, err, got)
		}
	}
	for _, in := range []string{"", "KiB", "-1", "+1", "1.5MiB", "1 MiB", "1kb", "1mib", "1TB", "1e3", "0x10", "8589934592GiB", "99999999999999999999"} {
		if got, err := parseSize(in); err == nil {
			t.Errorf("parseSize(%q) = %d, want an error", in, got)
		}
	}
}

func TestDurationParse(t *testing.T) {
	tests := []struct {
		in   string
		want time.Duration
	}{
		{"30s", 30 * time.Second},
		{"250ms", 250 * time.Millisecond},
		{"1h2m3s", time.Hour + 2*time.Minute + 3*time.Second},
		{"1.5m", 90 * time.Second},
	}
	for _, tt := range tests {
		c, err := parseConfig([]byte(toolYAML("timeout: " + tt.in)))
		if err != nil {
			t.Errorf("timeout %q: %v", tt.in, err)
			continue
		}
		if got := c.Servers["s"].Tools[0].Timeout; got != tt.want || got.String() != tt.want.String() {
			t.Errorf("timeout %q = %s, want %s", tt.in, got, tt.want)
		}
	}
	for _, in := range []string{"30", "1d", "fast", "[1s]", "{s: 1}"} {
		if c, err := parseConfig([]byte(toolYAML("timeout: " + in))); err == nil {
			t.Errorf("timeout %q = %s, want an error", in, c.Servers["s"].Tools[0].Timeout)
		}
	}
}

func TestLoad(t *testing.T) {
	dir := t.TempDir()
	good, bad := filepath.Join(dir, "good.yaml"), filepath.Join(dir, "bad.yaml")
	if err := os.WriteFile(good, []byte(specExample), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(bad, []byte("mode: tcp\n"), 0o600); err != nil {
		t.Fatal(err)
	}

	c, _, err := loadConfig(good)
	if err != nil {
		t.Fatal(err)
	}
	if c.Mode != "http" || len(c.Servers["git"].Tools) != 1 {
		t.Errorf("config = %+v", c)
	}
	if _, _, err := loadConfig(bad); err == nil || !strings.Contains(err.Error(), bad) || !strings.Contains(err.Error(), `mode "tcp"`) {
		t.Errorf("loadConfig(bad) error = %v", err)
	}
	if _, _, err := loadConfig(filepath.Join(dir, "missing.yaml")); !os.IsNotExist(err) {
		t.Errorf("loadConfig(missing) error = %v", err)
	}
}

func TestLoadExampleFile(t *testing.T) {
	c, _, err := loadConfig("cli-to-mcp.example.yaml")
	if err != nil {
		t.Fatal(err)
	}
	if c.Mode != "http" || c.Port != 8080 || len(c.Servers) != 2 {
		t.Errorf("mode %q, port %d, %d servers", c.Mode, c.Port, len(c.Servers))
	}
}

func TestTimeoutOff(t *testing.T) {
	c, err := parseConfig([]byte("servers:\n  s:\n    tools:\n      - {name: t, description: d, command: echo, timeout: off}\n"))
	if err != nil {
		t.Fatal(err)
	}
	if got := c.Servers["s"].Tools[0].Timeout; got != timeoutOff {
		t.Errorf("timeout = %s (%d), want off", got, got)
	}
}

func TestRenderParam(t *testing.T) {
	type num = json.Number
	tests := []struct {
		name  string
		p     param
		v     any
		stdin bool
		want  []string
		bad   bool
	}{

		{name: "string", p: param{Type: "string"}, v: "abc", want: []string{"abc"}},
		{name: "string empty", p: param{Type: "string"}, v: "", want: []string{""}},
		{name: "string shell text", p: param{Type: "string"}, v: "$(id); rm -rf / | `x` 'q'", want: []string{"$(id); rm -rf / | `x` 'q'"}},
		{name: "string flag", p: param{Type: "string", Flag: "--x"}, v: "a b", want: []string{"--x", "a b"}},
		{name: "string flag=", p: param{Type: "string", Flag: "--x="}, v: "a b", want: []string{"--x=a b"}},
		{name: "string from json number", p: param{Type: "string"}, v: num("5"), bad: true},
		{name: "string from int", p: param{Type: "string"}, v: 5, bad: true},
		{name: "string from bool", p: param{Type: "string"}, v: true, bad: true},
		{name: "string from null", p: param{Type: "string"}, v: nil, bad: true},
		{name: "string from array", p: param{Type: "string"}, v: []any{"a"}, bad: true},
		{name: "string newline", p: param{Type: "string"}, v: "a\nb", bad: true},
		{name: "string tab", p: param{Type: "string"}, v: "a\tb", bad: true},
		{name: "string nul", p: param{Type: "string"}, v: "a\x00b", bad: true},
		{name: "string del", p: param{Type: "string"}, v: "a\x7fb", bad: true},
		{name: "string c1 control", p: param{Type: "string"}, v: "a\u0085b", bad: true},
		{name: "string control with flag=", p: param{Type: "string", Flag: "--x="}, v: "a\nb", bad: true},
		{name: "string dash", p: param{Type: "string"}, v: "-rf", bad: true},
		{name: "string dash with flag", p: param{Type: "string", Flag: "--x"}, v: "--rf", bad: true},
		{name: "string dash with flag=", p: param{Type: "string", Flag: "--x="}, v: "-rf", want: []string{"--x=-rf"}},
		{name: "string inner dash", p: param{Type: "string"}, v: "a-b", want: []string{"a-b"}},
		{name: "enum ok", p: param{Type: "string", Enum: []string{"a", "b"}}, v: "b", want: []string{"b"}},
		{name: "enum reject", p: param{Type: "string", Enum: []string{"a", "b"}}, v: "c", bad: true},
		{name: "pattern ok", p: param{Type: "string", Pattern: "[a-z]+"}, v: "abc", want: []string{"abc"}},
		{name: "pattern suffix", p: param{Type: "string", Pattern: "[a-z]+"}, v: "abc1", bad: true},
		{name: "pattern prefix", p: param{Type: "string", Pattern: "[a-z]+"}, v: "1abc", bad: true},
		{name: "pattern alternation is whole", p: param{Type: "string", Pattern: "a|b"}, v: "ab", bad: true},
		{name: "pattern invalid", p: param{Type: "string", Pattern: "("}, v: "a", bad: true},
		{name: "pattern precompiled ok", p: param{Type: "string", Pattern: "x", re: regexp.MustCompile(`^(?:x)$`)}, v: "x", want: []string{"x"}},
		{name: "pattern precompiled reject", p: param{Type: "string", Pattern: "x", re: regexp.MustCompile(`^(?:x)$`)}, v: "xx", bad: true},
		{name: "max_length ok", p: param{Type: "string", MaxLength: new(3)}, v: "héé", want: []string{"héé"}},
		{name: "max_length reject", p: param{Type: "string", MaxLength: new(3)}, v: "abcd", bad: true},
		{name: "stdin exempt", p: param{Type: "string"}, v: "-x\n\x00", stdin: true, want: []string{"-x\n\x00"}},
		{name: "stdin still limited", p: param{Type: "string", MaxLength: new(2)}, v: "abc", stdin: true, bad: true},
		{name: "stdin wrong type", p: param{Type: "string"}, v: num("1"), stdin: true, bad: true},
		{name: "stdin not a string param", p: param{Type: "integer"}, v: num("1"), stdin: true, bad: true},

		{name: "integer json", p: param{Type: "integer"}, v: num("5"), want: []string{"5"}},
		{name: "integer not a json number", p: param{Type: "integer"}, v: 5, bad: true},
		{name: "integer zero", p: param{Type: "integer"}, v: num("0"), want: []string{"0"}},
		{name: "integer exact", p: param{Type: "integer"}, v: num("9007199254740993"), want: []string{"9007199254740993"}},
		{name: "integer flag", p: param{Type: "integer", Flag: "-n"}, v: num("5"), want: []string{"-n", "5"}},
		{name: "integer flag=", p: param{Type: "integer", Flag: "--n="}, v: num("5"), want: []string{"--n=5"}},
		{name: "integer from string", p: param{Type: "integer"}, v: "5", bad: true},
		{name: "integer fraction", p: param{Type: "integer"}, v: num("1.5"), bad: true},
		{name: "integer exponent", p: param{Type: "integer"}, v: num("1e3"), bad: true},
		{name: "integer float64", p: param{Type: "integer"}, v: 1.5, bad: true},
		{name: "integer bool", p: param{Type: "integer"}, v: true, bad: true},
		{name: "integer null", p: param{Type: "integer"}, v: nil, bad: true},
		{name: "integer too big", p: param{Type: "integer"}, v: num("99999999999999999999"), bad: true},
		{name: "integer uint64 too big", p: param{Type: "integer"}, v: uint64(math.MaxUint64), bad: true},
		{name: "integer negative", p: param{Type: "integer"}, v: num("-1"), bad: true},
		{name: "integer negative with flag", p: param{Type: "integer", Flag: "-n"}, v: num("-1"), bad: true},
		{name: "integer negative with flag=", p: param{Type: "integer", Flag: "--n="}, v: num("-1"), want: []string{"--n=-1"}},
		{name: "integer min ok", p: param{Type: "integer", Min: new(1.0), Max: new(100.0)}, v: num("1"), want: []string{"1"}},
		{name: "integer max ok", p: param{Type: "integer", Min: new(1.0), Max: new(100.0)}, v: num("100"), want: []string{"100"}},
		{name: "integer below min", p: param{Type: "integer", Min: new(1.0), Max: new(100.0)}, v: num("0"), bad: true},
		{name: "integer above max", p: param{Type: "integer", Min: new(1.0), Max: new(100.0)}, v: num("101"), bad: true},

		{name: "number json", p: param{Type: "number"}, v: num("1.5"), want: []string{"1.5"}},
		{name: "number json integer", p: param{Type: "number"}, v: num("5"), want: []string{"5"}},
		{name: "number json exponent", p: param{Type: "number"}, v: num("1e3"), want: []string{"1000"}},
		{name: "number not a json number", p: param{Type: "number"}, v: 2.5, bad: true},
		{name: "number flag", p: param{Type: "number", Flag: "--r"}, v: num("0.5"), want: []string{"--r", "0.5"}},
		{name: "number from string", p: param{Type: "number"}, v: "1.5", bad: true},
		{name: "number bool", p: param{Type: "number"}, v: false, bad: true},
		{name: "number overflow", p: param{Type: "number"}, v: num("1e999"), bad: true},
		{name: "number inf", p: param{Type: "number"}, v: num("Inf"), bad: true},
		{name: "number nan", p: param{Type: "number"}, v: num("NaN"), bad: true},
		{name: "number negative", p: param{Type: "number"}, v: num("-0.5"), bad: true},
		{name: "number negative zero", p: param{Type: "number"}, v: num("-0"), bad: true},
		{name: "number negative with flag=", p: param{Type: "number", Flag: "--r="}, v: num("-0.5"), want: []string{"--r=-0.5"}},
		{name: "number below min", p: param{Type: "number", Min: new(0.5)}, v: num("0.4"), bad: true},
		{name: "number above max", p: param{Type: "number", Max: new(0.5)}, v: num("0.6"), bad: true},
		{name: "number in range", p: param{Type: "number", Min: new(0.5), Max: new(0.5)}, v: num("0.5"), want: []string{"0.5"}},

		{name: "boolean true", p: param{Type: "boolean", Flag: "--all"}, v: true, want: []string{"--all"}},
		{name: "boolean false", p: param{Type: "boolean", Flag: "--all"}, v: false},
		{name: "boolean from string", p: param{Type: "boolean", Flag: "--all"}, v: "true", bad: true},
		{name: "boolean from number", p: param{Type: "boolean", Flag: "--all"}, v: num("1"), bad: true},
		{name: "boolean null", p: param{Type: "boolean", Flag: "--all"}, v: nil, bad: true},

		{name: "array", p: param{Type: "array"}, v: []any{"a", "b c"}, want: []string{"a", "b c"}},
		{name: "array empty", p: param{Type: "array", Flag: "--x"}, v: []any{}},
		{name: "array flag", p: param{Type: "array", Flag: "--x"}, v: []any{"a", "b"}, want: []string{"--x", "a", "--x", "b"}},
		{name: "array flag=", p: param{Type: "array", Flag: "--x="}, v: []any{"a", "-b"}, want: []string{"--x=a", "--x=-b"}},
		{name: "array from string", p: param{Type: "array"}, v: "a", bad: true},
		{name: "array null", p: param{Type: "array"}, v: nil, bad: true},
		{name: "array item number", p: param{Type: "array"}, v: []any{"a", num("1")}, bad: true},
		{name: "array item control", p: param{Type: "array"}, v: []any{"a", "b\r"}, bad: true},
		{name: "array item dash", p: param{Type: "array"}, v: []any{"a", "-b"}, bad: true},
		{name: "array item enum", p: param{Type: "array", Enum: []string{"a"}}, v: []any{"a", "b"}, bad: true},
		{name: "array item pattern", p: param{Type: "array", Pattern: "[a-z]"}, v: []any{"a", "bb"}, bad: true},
		{name: "array item max_length", p: param{Type: "array", MaxLength: new(1)}, v: []any{"a", "bb"}, bad: true},
		{name: "array max_items ok", p: param{Type: "array", MaxItems: new(2)}, v: []any{"a", "b"}, want: []string{"a", "b"}},
		{name: "array max_items reject", p: param{Type: "array", MaxItems: new(2)}, v: []any{"a", "b", "c"}, bad: true},

		{name: "unknown type", p: param{Type: "object"}, v: "a", bad: true},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			tt.p.Name = "p"
			got, err := tt.p.render(tt.v, tt.stdin)
			if tt.bad {
				if err == nil {
					t.Fatalf("got %q, want an error", got)
				}
				return
			}
			if err != nil {
				t.Fatal(err)
			}
			if !slices.Equal(got, tt.want) {
				t.Errorf("got %q, want %q", got, tt.want)
			}
		})
	}
}

func TestBuildArgv(t *testing.T) {
	log := &tool{
		Args: []arg{{literal: "log"}, {param: "all"}, {param: "count"}, {param: "author"}, {literal: "--"}, {param: "paths"}},
		Params: []*param{
			{Name: "count", Type: "integer", Flag: "--max-count=", Min: new(1.0), Default: json.Number("20")},
			{Name: "paths", Type: "array", MaxItems: new(2)},
			{Name: "all", Type: "boolean", Flag: "--all"},
			{Name: "author", Type: "string", Flag: "--author"},
		},
	}
	jq := &tool{
		Args: []arg{{param: "filter"}, {param: "indent"}},
		Params: []*param{
			{Name: "filter", Type: "string", Required: true},
			{Name: "document", Type: "string", Required: true},
			{Name: "indent", Type: "array", Required: true, Default: []any{"--tab"}, Flag: "--opt="},
		},
		Stdin: &paramRef{Param: "document"},
	}
	tests := []struct {
		name  string
		tool  *tool
		raw   string
		want  []string
		stdin string
		bad   string
	}{
		{name: "no arguments", tool: log, raw: ``, want: []string{"log", "--max-count=20", "--"}},
		{name: "null", tool: log, raw: `null`, want: []string{"log", "--max-count=20", "--"}},
		{name: "empty object", tool: log, raw: ` {} `, want: []string{"log", "--max-count=20", "--"}},
		{name: "all given", tool: log, raw: `{"paths":["a","b c"],"author":"$(id)","all":true,"count":5}`,
			want: []string{"log", "--all", "--max-count=5", "--author", "$(id)", "--", "a", "b c"}},
		{name: "false flag", tool: log, raw: `{"all":false}`, want: []string{"log", "--max-count=20", "--"}},
		{name: "exact integer", tool: log, raw: `{"count":9007199254740993}`, want: []string{"log", "--max-count=9007199254740993", "--"}},
		{name: "unknown argument", tool: log, raw: `{"count":5,"bogus":1}`, bad: "bogus"},
		{name: "wrong type", tool: log, raw: `{"count":"5"}`, bad: "count"},
		{name: "fraction", tool: log, raw: `{"count":5.5}`, bad: "count"},
		{name: "explicit null", tool: log, raw: `{"count":null}`, bad: "count"},
		{name: "below min", tool: log, raw: `{"count":0}`, bad: "count"},
		{name: "too many items", tool: log, raw: `{"paths":["a","b","c"]}`, bad: "paths"},
		{name: "option injection", tool: log, raw: `{"paths":["--output=/etc/passwd"]}`, bad: "paths"},
		{name: "not an object", tool: log, raw: `["a"]`, bad: "object"},
		{name: "not json", tool: log, raw: `{`, bad: "object"},
		{name: "stdin", tool: jq, raw: `{"filter":".a","document":"-{\n\"a\":1}"}`,
			want: []string{".a", "--opt=--tab"}, stdin: "-{\n\"a\":1}"},
		{name: "required default overridden", tool: jq, raw: `{"filter":".","document":"","indent":["a","b"]}`,
			want: []string{".", "--opt=a", "--opt=b"}},
		{name: "missing required", tool: jq, raw: `{"document":"{}"}`, bad: "filter"},
		{name: "missing required stdin", tool: jq, raw: `{"filter":"."}`, bad: "document"},
		{name: "stdin wrong type", tool: jq, raw: `{"filter":".","document":1}`, bad: "document"},
		{name: "argument still checked", tool: jq, raw: `{"filter":"-n","document":"{}"}`, bad: "filter"},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			argv, stdin, err := tt.tool.buildArgv(json.RawMessage(tt.raw))
			if tt.bad != "" {
				if err == nil || !strings.Contains(err.Error(), tt.bad) {
					t.Fatalf("got argv %q, error %v; want an error mentioning %q", argv, err, tt.bad)
				}
				return
			}
			if err != nil {
				t.Fatal(err)
			}
			if !slices.Equal(argv, tt.want) || stdin != tt.stdin {
				t.Errorf("got argv %q stdin %q, want argv %q stdin %q", argv, stdin, tt.want, tt.stdin)
			}
		})
	}
}

const helperEnv = "CLI_TO_MCP_RUN_HELPER"

func TestRunHelper(t *testing.T) {
	mode := os.Getenv(helperEnv)
	if mode == "" {
		return
	}
	args := os.Args[slices.Index(os.Args, "--")+1:]
	switch mode {
	case "argv":
		if err := json.NewEncoder(os.Stdout).Encode(args); err != nil {
			t.Fatal(err)
		}
	case "env":
		if err := json.NewEncoder(os.Stdout).Encode(os.Environ()); err != nil {
			t.Fatal(err)
		}
	case "stdin":
		_, _ = io.Copy(os.Stdout, os.Stdin)
	case "exit":
		_, _ = fmt.Fprint(os.Stdout, "out")
		fmt.Fprint(os.Stderr, "err")
		os.Exit(3)
	case "flood":
		n, _ := strconv.Atoi(args[0])
		_, _ = os.Stdout.WriteString(strings.Repeat("o", n))
		_, _ = os.Stderr.WriteString(strings.Repeat("e", n))
	case "spawn":
		child := exec.CommandContext(t.Context(), os.Args[0], "-test.run=^TestRunHelper$")
		child.Env = []string{helperEnv + "=sleep"}
		child.Stdout, child.Stderr = os.Stdout, os.Stderr
		if err := child.Start(); err != nil {
			os.Exit(1)
		}
		fmt.Println(child.Process.Pid)
		time.Sleep(time.Minute)
	case "sleep":
		time.Sleep(time.Minute)
	}
	os.Exit(0)
}

func helperTool(t *testing.T, mode string, args ...arg) *tool {
	t.Helper()
	exe, err := os.Executable()
	if err != nil {
		t.Fatal(err)
	}
	return &tool{
		Command:   exe,
		Args:      append([]arg{{literal: "-test.run=^TestRunHelper$"}, {literal: "--"}}, args...),
		Timeout:   30 * time.Second,
		MaxOutput: 1 << 20,

		Env: env{Values: map[string]string{helperEnv: mode, "GORACE": "atexit_sleep_ms=0"}},
	}
}

func runHelper(t *testing.T, tl *tool, raw string) *result {
	t.Helper()
	argv, stdin, err := tl.buildArgv(json.RawMessage(raw))
	if err != nil {
		t.Fatal(err)
	}
	res, err := tl.run(t.Context(), argv, stdin)
	if err != nil {
		t.Fatal(err)
	}
	return res
}

func TestRunArgvVerbatim(t *testing.T) {
	tl := helperTool(t, "argv", arg{param: "one"}, arg{literal: "a literal; echo"}, arg{param: "many"})
	tl.Params = []*param{{Name: "one", Type: "string"}, {Name: "many", Type: "array", Flag: "--m="}}
	res := runHelper(t, tl, `{"one":"$(id); rm -rf / && echo $HOME","many":["x y","`+"`whoami`"+`","a\"b'c","*","","-z"]}`)
	want := []string{"$(id); rm -rf / && echo $HOME", "a literal; echo", "--m=x y", "--m=`whoami`", `--m=a"b'c`, "--m=*", "--m=", "--m=-z"}
	var got []string
	if err := json.Unmarshal([]byte(res.stdout), &got); err != nil {
		t.Fatalf("%v: %+v", err, res)
	}
	if !slices.Equal(got, want) || res.exitCode != 0 {
		t.Errorf("got %q (exit %d), want %q", got, res.exitCode, want)
	}
}

func TestRunEnvironment(t *testing.T) {
	t.Setenv("LANG", "C.UTF-8")
	t.Setenv("CLI_TO_MCP_LEAK", "secret")
	t.Setenv("CLI_TO_MCP_INHERITED", "yes")
	t.Setenv("CLI_TO_MCP_OVERRIDDEN", "parent")
	tl := helperTool(t, "env")
	tl.Env.Inherit = []string{"CLI_TO_MCP_INHERITED", "CLI_TO_MCP_OVERRIDDEN", "CLI_TO_MCP_UNSET"}
	tl.Env.Values["CLI_TO_MCP_OVERRIDDEN"] = "declared"
	tl.Env.Values["CLI_TO_MCP_DECLARED"] = "a=b c"
	res := runHelper(t, tl, ``)
	var got []string
	if err := json.Unmarshal([]byte(res.stdout), &got); err != nil {
		t.Fatalf("%v: %+v", err, res)
	}
	want := []string{
		"CLI_TO_MCP_DECLARED=a=b c", "CLI_TO_MCP_INHERITED=yes", "CLI_TO_MCP_OVERRIDDEN=declared",
		helperEnv + "=env", "GORACE=atexit_sleep_ms=0", "LANG=C.UTF-8",
	}
	for _, k := range []string{"PATH", "HOME"} {
		if v, ok := os.LookupEnv(k); ok {
			want = append(want, k+"="+v)
		}
	}
	slices.Sort(got)
	slices.Sort(want)
	if !slices.Equal(got, want) {
		t.Errorf("child environment:\n got %q\nwant %q", got, want)
	}
}

func TestRunStdin(t *testing.T) {
	tl := helperTool(t, "stdin")
	if res := runHelper(t, tl, ``); res.stdout != "" || res.exitCode != 0 {
		t.Errorf("without stdin: %+v", res)
	}
	tl.Params = []*param{{Name: "doc", Type: "string"}}
	tl.Stdin = &paramRef{Param: "doc"}
	if res := runHelper(t, tl, `{"doc":"-line one\n\tline two\n"}`); res.stdout != "-line one\n\tline two\n" || res.exitCode != 0 {
		t.Errorf("with stdin: %+v", res)
	}
	if res := runHelper(t, tl, ``); res.stdout != "" || res.exitCode != 0 {
		t.Errorf("stdin param omitted: %+v", res)
	}
}

func TestRunExitCode(t *testing.T) {
	res := runHelper(t, helperTool(t, "exit"), ``)
	want := result{stdout: "out", stderr: "err", exitCode: 3}
	if *res != want {
		t.Errorf("got %+v, want %+v", *res, want)
	}
}

func TestRunTruncation(t *testing.T) {
	tl := helperTool(t, "flood", arg{param: "n"})
	tl.Params = []*param{{Name: "n", Type: "integer"}}
	tl.MaxOutput = 1000

	res := runHelper(t, tl, `{"n":1000}`)
	want := result{stdout: strings.Repeat("o", 1000), stderr: strings.Repeat("e", 1000)}
	if *res != want {
		t.Errorf("at the limit: got %d/%d bytes, %+v", len(res.stdout), len(res.stderr), res)
	}

	res = runHelper(t, tl, `{"n":1048576}`)
	want.stdoutTruncated, want.stderrTruncated = true, true
	if *res != want {
		t.Errorf("over the limit: got %d/%d bytes, exit %d, timed out %v, truncated %v/%v",
			len(res.stdout), len(res.stderr), res.exitCode, res.timedOut, res.stdoutTruncated, res.stderrTruncated)
	}
}

func gone(pid int) bool {
	stat, err := os.ReadFile(fmt.Sprintf("/proc/%d/stat", pid))
	if err != nil {
		return true
	}
	state := string(stat[bytes.LastIndexByte(stat, ')')+1:])
	return strings.HasPrefix(strings.TrimSpace(state), "Z")
}

func TestRunTimeoutKillsProcessGroup(t *testing.T) {
	tl := helperTool(t, "spawn")
	tl.Timeout = time.Second
	start := time.Now()
	res := runHelper(t, tl, ``)
	if elapsed := time.Since(start); elapsed > 20*time.Second {
		t.Errorf("took %v", elapsed)
	}
	if !res.timedOut || res.exitCode == 0 {
		t.Errorf("got %+v, want a timeout", res)
	}
	grandchild, err := strconv.Atoi(strings.TrimSpace(res.stdout))
	if err != nil {
		t.Fatalf("no grandchild pid in %+v", res)
	}
	for deadline := time.Now().Add(5 * time.Second); !gone(grandchild); time.Sleep(10 * time.Millisecond) {
		if time.Now().After(deadline) {
			t.Fatalf("grandchild %d survived the timeout", grandchild)
		}
	}
}

func TestRunCallerCancelled(t *testing.T) {
	ctx, cancel := context.WithTimeout(t.Context(), 300*time.Millisecond)
	defer cancel()
	tl := helperTool(t, "sleep")
	argv, _, _ := tl.buildArgv(nil)
	start := time.Now()
	res, err := tl.run(ctx, argv, "")
	if !errors.Is(err, context.DeadlineExceeded) || res != nil {
		t.Errorf("got %+v, %v; want the caller's context error", res, err)
	}
	if elapsed := time.Since(start); elapsed > 20*time.Second {
		t.Errorf("took %v", elapsed)
	}
}

func TestRunCommandLookup(t *testing.T) {
	tl := &tool{Command: "echo", Timeout: 30 * time.Second, MaxOutput: 1 << 20}
	res, err := tl.run(t.Context(), []string{"a  b", "$HOME"}, "")
	if err != nil || res.stdout != "a  b $HOME\n" || res.exitCode != 0 {
		t.Errorf("echo: %+v, %v", res, err)
	}
	tl.Command = "cli-to-mcp-no-such-command"
	if res, err := tl.run(t.Context(), nil, ""); err == nil || res != nil {
		t.Errorf("missing command: got %+v, %v; want an error", res, err)
	}
}

func TestRunTimeoutOff(t *testing.T) {
	tl := &tool{Command: "sleep", Timeout: timeoutOff, MaxOutput: 1 << 20}
	res, err := tl.run(t.Context(), []string{"0.3"}, "")
	if err != nil || res.timedOut || res.exitCode != 0 {
		t.Fatalf("res = %+v, err = %v", res, err)
	}
}

func TestHashSecretRoundTrip(t *testing.T) {
	var h argon2Hasher
	encoded, err := h.hash("correct horse")
	if err != nil {
		t.Fatal(err)
	}
	const prefix = "$argon2id$v=19$m=65536,t=2,p=1$"
	if !strings.HasPrefix(encoded, prefix) {
		t.Fatalf("encoded = %q, want prefix %q", encoded, prefix)
	}

	if !regexp.MustCompile(`^[A-Za-z0-9+/]{22}\$[A-Za-z0-9+/]{43}$`).MatchString(strings.TrimPrefix(encoded, prefix)) {
		t.Fatalf("encoded = %q, want a 22-char salt and a 43-char hash", encoded)
	}
	if !h.verify(encoded, "correct horse") {
		t.Error("the right secret did not verify")
	}
	for _, wrong := range []string{"", "correct horse ", "Correct horse"} {
		if h.verify(encoded, wrong) {
			t.Errorf("wrong secret %q verified", wrong)
		}
	}
	other, err := h.hash("correct horse")
	if err != nil {
		t.Fatal(err)
	}
	if other == encoded {
		t.Error("two hashes of the same secret are equal: the salt is not random")
	}
}

func TestVerifySecretKnownAnswer(t *testing.T) {
	var h argon2Hasher
	const encoded = "$argon2id$v=19$m=65536,t=2,p=1$c29tZXNhbHQ$CTFhFdXPJO1aFaMaO6Mm5c8y7cJHAph8ArZWb2GRPPc"
	if !h.verify(encoded, "password") {
		t.Error("the known answer did not verify")
	}
	if h.verify(encoded, "Password") {
		t.Error("a wrong secret verified against the known answer")
	}
}

func TestVerifySecretMalformed(t *testing.T) {
	var h argon2Hasher
	const secret = "s3cret"
	encoded, err := h.hash(secret)
	if err != nil {
		t.Fatal(err)
	}
	parts := strings.Split(encoded, "$")
	salt, hash := parts[4], parts[5]
	with := func(i int, s string) string {
		p := append([]string(nil), parts...)
		p[i] = s
		return strings.Join(p, "$")
	}
	flip := func(s string) string {
		c := byte('A')
		if s[0] == 'A' {
			c = 'B'
		}
		return string(c) + s[1:]
	}
	for name, bad := range map[string]string{
		"empty":             "",
		"plain text":        secret,
		"no leading dollar": encoded[1:],
		"extra field":       encoded + "$",
		"missing hash":      strings.Join(parts[:5], "$"),
		"argon2i":           with(1, "argon2i"),
		"argon2d":           with(1, "argon2d"),
		"version 16":        with(2, "v=16"),
		"no version":        strings.Join(append(parts[:2:2], parts[3:]...), "$"),
		"other memory":      with(3, "m=65535,t=2,p=1"),
		"other time":        with(3, "m=65536,t=3,p=1"),
		"other threads":     with(3, "m=65536,t=2,p=2"),
		"memory over 1GiB":  with(3, "m=1048577,t=2,p=1"),
		"huge memory":       with(3, "m=4294967295,t=2,p=1"),
		"memory overflow":   with(3, "m=4294967296,t=2,p=1"),
		"zero memory":       with(3, "m=0,t=2,p=1"),
		"zero time":         with(3, "m=65536,t=0,p=1"),
		"huge time":         with(3, "m=65536,t=4294967295,p=1"),
		"zero threads":      with(3, "m=65536,t=2,p=0"),
		"huge threads":      with(3, "m=65536,t=2,p=255"),
		"negative":          with(3, "m=-65536,t=2,p=1"),
		"params order":      with(3, "t=2,m=65536,p=1"),
		"params missing":    with(3, "m=65536,t=2"),
		"params trailing":   with(3, "m=65536,t=2,p=1,x=1"),
		"params leading 0":  with(3, "m=065536,t=2,p=1"),
		"params empty":      with(3, ""),
		"salt tampered":     with(4, flip(salt)),
		"salt empty":        with(4, ""),
		"salt not base64":   with(4, "!!!!"),
		"salt padded":       with(4, salt+"=="),
		"hash tampered":     with(5, flip(hash)),
		"hash truncated":    with(5, hash[:len(hash)-4]),
		"hash empty":        with(5, ""),
		"hash not base64":   with(5, "!!!!"),
		"hash padded":       with(5, hash+"="),
	} {
		if h.verify(bad, secret) {
			t.Errorf("%s: %q verified", name, bad)
		}
	}
	if !h.verify(encoded, secret) {
		t.Error("the untouched encoding no longer verifies")
	}
}

func TestCmdSecret(t *testing.T) {
	var h argon2Hasher
	var out bytes.Buffer
	if err := cmdSecret([]string{"lap.top@home-1_a"}, &out); err != nil {
		t.Fatal(err)
	}
	secrets := regexp.MustCompile(`\b[0-9a-f]{64}\b`).FindAllString(out.String(), -1)
	if len(secrets) != 1 {
		t.Fatalf("want the secret printed once, got %d in:\n%s", len(secrets), out.String())
	}
	_, entry, ok := strings.Cut(out.String(), "api_keys:\n")
	if !ok {
		t.Fatalf("no api_keys entry in:\n%s", out.String())
	}
	if !strings.HasPrefix(entry, "      - lap.top@home-1_a: ") {
		t.Errorf("entry is not indented to paste under api_keys:\n%s", entry)
	}
	var keys []apiKey
	if err := yaml.Unmarshal([]byte(entry), &keys); err != nil {
		t.Fatalf("entry is not YAML: %v\n%s", err, entry)
	}
	if len(keys) != 1 || keys[0].name != "lap.top@home-1_a" {
		t.Fatalf("keys = %+v", keys)
	}
	if !h.verify(keys[0].argon2id, secrets[0]) {
		t.Error("the printed secret does not verify against the printed hash")
	}
}

func TestCmdSecretBadArgs(t *testing.T) {
	for _, args := range [][]string{nil, {}, {"a", "b"}, {""}, {"has space"}, {"new\nline"}, {"quo\"te"}, {"a:b"}, {"a$b"}, {"é"}, {"@a"}, {"-a"}, {".a"}} {
		var out bytes.Buffer
		if err := cmdSecret(args, &out); err == nil {
			t.Errorf("cmdSecret(%q) = nil, want an error", args)
		}
		if out.Len() != 0 {
			t.Errorf("cmdSecret(%q) printed %q", args, out.String())
		}
	}
}

const localConfig = `
servers:
  text:
    tools:
      - name: echo
        description: Print words.
        command: echo
        args: [{param: words}]
        params:
          - {name: words, type: array, required: true, max_items: 3}
      - name: cat
        command: cat
        stdin: {param: input}
        params:
          - {name: input, type: string, required: true}
      - name: fail
        command: "false"
`

func writeConfig(t *testing.T, path, content string) {
	t.Helper()
	if err := os.WriteFile(path, []byte(content), 0o600); err != nil {
		t.Fatal(err)
	}
}

func startService(t *testing.T, content string) *service {
	t.Helper()
	path := filepath.Join(t.TempDir(), "cli-to-mcp.yaml")
	writeConfig(t, path, content)
	s, _, err := newService(path)
	if err != nil {
		t.Fatal(err)
	}
	return s
}

func newClient() *mcp.Client {
	return mcp.NewClient(&mcp.Implementation{Name: "test", Version: "1"}, nil)
}

func connectLocal(t *testing.T, s *service) *mcp.ClientSession {
	t.Helper()
	serverSide, clientSide := mcp.NewInMemoryTransports()
	if _, err := s.local.Connect(t.Context(), serverSide, nil); err != nil {
		t.Fatal(err)
	}
	cs, err := newClient().Connect(t.Context(), clientSide, nil)
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { _ = cs.Close() })
	return cs
}

type bearer string

func (b bearer) RoundTrip(r *http.Request) (*http.Response, error) {
	r = r.Clone(r.Context())
	if b != "" {
		r.Header.Set("Authorization", "Bearer "+string(b))
	}
	return http.DefaultTransport.RoundTrip(r)
}

func connectHTTP(t *testing.T, url, secret string) (*mcp.ClientSession, error) {
	t.Helper()
	cs, err := newClient().Connect(t.Context(), &mcp.StreamableClientTransport{
		Endpoint:   url,
		HTTPClient: &http.Client{Transport: bearer(secret)},
		MaxRetries: -1,
	}, nil)
	if err == nil {
		t.Cleanup(func() { _ = cs.Close() })
	}
	return cs, err
}

func mustConnectHTTP(t *testing.T, url, secret string) *mcp.ClientSession {
	t.Helper()
	cs, err := connectHTTP(t, url, secret)
	if err != nil {
		t.Fatal(err)
	}
	return cs
}

func listTools(t *testing.T, cs *mcp.ClientSession) []*mcp.Tool {
	t.Helper()
	res, err := cs.ListTools(t.Context(), nil)
	if err != nil {
		t.Fatal(err)
	}
	return res.Tools
}

func toolNames(t *testing.T, cs *mcp.ClientSession) string {
	t.Helper()
	tools := listTools(t, cs)
	names := make([]string, 0, len(tools))
	for _, tool := range tools {
		names = append(names, tool.Name)
	}
	return strings.Join(names, " ")
}

func wantTools(t *testing.T, cs *mcp.ClientSession, want string) {
	t.Helper()
	if got := toolNames(t, cs); got != want {
		t.Errorf("tools = %q, want %q", got, want)
	}
}

func call(t *testing.T, cs *mcp.ClientSession, name string, args any) (string, bool) {
	t.Helper()
	res, err := cs.CallTool(t.Context(), &mcp.CallToolParams{Name: name, Arguments: args})
	if err != nil {
		t.Fatalf("%s: %v", name, err)
	}
	if len(res.Content) != 1 {
		t.Fatalf("%s: %d content items, want 1", name, len(res.Content))
	}
	return res.Content[0].(*mcp.TextContent).Text, res.IsError
}

func wantUncallable(t *testing.T, cs *mcp.ClientSession, name string) {
	t.Helper()
	if res, err := cs.CallTool(t.Context(), &mcp.CallToolParams{Name: name}); err == nil {
		t.Errorf("%s: call succeeded, want an error: %+v", name, res)
	}
}

func status(t *testing.T, url, authorization string) int {
	t.Helper()
	body := `{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2025-06-18","capabilities":{},"clientInfo":{"name":"test","version":"1"}}}`
	req, err := http.NewRequestWithContext(t.Context(), http.MethodPost, url, strings.NewReader(body))
	if err != nil {
		t.Fatal(err)
	}
	req.Header.Set("Content-Type", "application/json")
	req.Header.Set("Accept", "application/json, text/event-stream")
	if authorization != "" {
		req.Header.Set("Authorization", authorization)
	}
	resp, err := http.DefaultClient.Do(req)
	if err != nil {
		t.Fatal(err)
	}
	_ = resp.Body.Close()
	return resp.StatusCode
}

func TestLocal(t *testing.T) {
	cs := connectLocal(t, startService(t, localConfig))

	tools := listTools(t, cs)
	if len(tools) != 3 || tools[0].Name != "text_cat" || tools[1].Name != "text_echo" || tools[2].Name != "text_fail" {
		t.Fatalf("tools = %q, want text_cat text_echo text_fail", toolNames(t, cs))
	}
	if tools[1].Description != "Print words." {
		t.Errorf("description = %q", tools[1].Description)
	}
	want := map[string]any{
		"type":                 "object",
		"additionalProperties": false,
		"required":             []any{"words"},
		"properties": map[string]any{
			"words": map[string]any{"type": "array", "maxItems": float64(3), "items": map[string]any{"type": "string"}},
		},
	}
	if !reflect.DeepEqual(tools[1].InputSchema, want) {
		t.Errorf("schema = %v, want %v", tools[1].InputSchema, want)
	}

	if text, isErr := call(t, cs, "text_echo", map[string]any{"words": []string{"hello", "world"}}); text != "hello world\n" || isErr {
		t.Errorf("echo = %q, %v", text, isErr)
	}
	if text, isErr := call(t, cs, "text_cat", map[string]any{"input": "-from\tstdin\n"}); text != "-from\tstdin\n" || isErr {
		t.Errorf("cat = %q, %v", text, isErr)
	}
	for _, args := range []map[string]any{
		{},
		{"words": "hello"},
		{"words": []string{"--version"}},
		{"words": []string{"a", "b", "c", "d"}},
		{"words": []string{"a"}, "extra": true},
	} {
		if text, isErr := call(t, cs, "text_echo", args); !isErr || text == "" {
			t.Errorf("echo %v = %q, %v; want an error result", args, text, isErr)
		}
	}
	if text, isErr := call(t, cs, "text_fail", nil); !isErr || text != "[exit code 1]" {
		t.Errorf("fail = %q, %v", text, isErr)
	}
}

func TestLocalReload(t *testing.T) {
	s := startService(t, localConfig)
	cs := connectLocal(t, s)
	wantTools(t, cs, "text_cat text_echo text_fail")

	s.reload([]byte(`
servers:
  text:
    tools:
      - name: echo
        command: echo
        args: [again, {param: word}]
        params:
          - {name: word, type: string}
  more:
    tools:
      - {name: fail, command: "false"}
`))
	wantTools(t, cs, "more_fail text_echo")
	if text, isErr := call(t, cs, "text_echo", map[string]any{"word": "x"}); text != "again x\n" || isErr {
		t.Errorf("echo = %q, %v", text, isErr)
	}
	wantUncallable(t, cs, "text_cat")

	s.reload([]byte("servers: ["))
	s.reload([]byte("servers: {text: {tools: [{name: echo, command: echo, args: [{param: nope}]}]}}"))
	wantTools(t, cs, "more_fail text_echo")
}

func TestHTTP(t *testing.T) {
	var h argon2Hasher
	secretA, secretB := "secret-a", "secret-b"
	keyA, err := h.hash(secretA)
	if err != nil {
		t.Fatal(err)
	}
	keyB, err := h.hash(secretB)
	if err != nil {
		t.Fatal(err)
	}
	config := func(openTools, keyOfA string) string {
		return fmt.Sprintf(`
mode: http
port: 8080
servers:
  open:
    tools: [%s]
  a:
    tools: [{name: say, command: echo, args: [a]}]
    api_keys: [{one: %q}]
  b:
    tools: [{name: say, command: echo, args: [b]}]
    api_keys: [{two: %q}]
`, openTools, keyOfA, keyB)
	}
	const say, bye = `{name: say, command: echo, args: [open]}`, `{name: bye, command: echo, args: [bye]}`
	s := startService(t, config(say+", "+bye, keyA))
	if s.local != nil {
		t.Fatal("http mode built a local server")
	}
	srv := httptest.NewServer(s.handler())
	t.Cleanup(srv.Close)
	url := srv.URL + "/mcp"

	anon := mustConnectHTTP(t, url, "")
	wantTools(t, anon, "open_bye open_say")
	if text, isErr := call(t, anon, "open_say", nil); text != "open\n" || isErr {
		t.Errorf("open_say = %q, %v", text, isErr)
	}
	wantUncallable(t, anon, "a_say")

	withA := mustConnectHTTP(t, url, secretA)
	wantTools(t, withA, "a_say open_bye open_say")
	if text, isErr := call(t, withA, "a_say", nil); text != "a\n" || isErr {
		t.Errorf("a_say = %q, %v", text, isErr)
	}
	wantUncallable(t, withA, "b_say")
	if got := s.cur.Load().verified; !reflect.DeepEqual(got, map[string][]string{secretA: {"a"}}) {
		t.Errorf("verified secrets = %v", got)
	}

	if _, err := connectHTTP(t, url, "wrong"); err == nil {
		t.Error("connected with a wrong secret")
	}
	for _, authorization := range []string{"Bearer wrong", "Bearer ", "Basic " + secretA} {
		if got := status(t, url, authorization); got != http.StatusUnauthorized {
			t.Errorf("Authorization %q: status %d, want 401", authorization, got)
		}
	}
	if got := status(t, url, ""); got != http.StatusOK {
		t.Errorf("no Authorization: status %d, want 200", got)
	}

	s.reload([]byte(config(say, keyB)))
	wantTools(t, anon, "open_say")
	wantUncallable(t, anon, "open_bye")
	if got := status(t, url, "Bearer "+secretA); got != http.StatusUnauthorized {
		t.Errorf("removed secret: status %d, want 401", got)
	}
	if _, err := withA.ListTools(t.Context(), nil); err == nil {
		t.Error("a session with a removed secret still lists tools")
	}
	wantTools(t, mustConnectHTTP(t, url, secretB), "a_say b_say open_say")

	s.reload([]byte("mode: http"))
	wantTools(t, anon, "open_say")
}

func TestWatch(t *testing.T) {
	s := startService(t, localConfig)
	cs := connectLocal(t, s)
	data, err := os.ReadFile(s.path)
	if err != nil {
		t.Fatal(err)
	}

	s.reloadInterval = 10 * time.Millisecond
	ctx, cancel := context.WithCancel(t.Context())
	done := make(chan struct{})
	go func() { defer close(done); s.watch(ctx, nil, data) }()
	t.Cleanup(func() { cancel(); <-done })

	waitTools := func(want string) {
		t.Helper()
		deadline := time.Now().Add(10 * time.Second)
		for toolNames(t, cs) != want {
			if time.Now().After(deadline) {
				t.Fatalf("tools = %q, want %q", toolNames(t, cs), want)
			}
			time.Sleep(10 * time.Millisecond)
		}
	}
	writeConfig(t, s.path, `servers: {one: {tools: [{name: say, command: echo}]}}`)
	waitTools("one_say")
	before := s.cur.Load()
	writeConfig(t, s.path, "servers: [")
	time.Sleep(5 * s.reloadInterval)
	if s.cur.Load() != before {
		t.Error("an invalid or unchanged file replaced the configuration")
	}
	writeConfig(t, s.path, `servers: {two: {tools: [{name: say, command: echo}]}}`)
	waitTools("two_say")
}

func TestCmdServeHTTP(t *testing.T) {
	l, err := (&net.ListenConfig{}).Listen(t.Context(), "tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	port := l.Addr().(*net.TCPAddr).Port
	_ = l.Close()
	config := func(tool string) string {
		return fmt.Sprintf("mode: http\nport: %d\nservers: {s: {tools: [{name: %s, command: echo}]}}\n", port, tool)
	}
	path := filepath.Join(t.TempDir(), "cli-to-mcp.yaml")
	writeConfig(t, path, config("one"))

	ctx, cancel := context.WithCancel(t.Context())
	done := make(chan error, 1)
	go func() { done <- cmdServe(ctx, path) }()
	t.Cleanup(cancel)

	url := fmt.Sprintf("http://127.0.0.1:%d/mcp", port)
	var cs *mcp.ClientSession
	for deadline := time.Now().Add(10 * time.Second); ; time.Sleep(10 * time.Millisecond) {
		if cs, err = connectHTTP(t, url, ""); err == nil {
			break
		}
		select {
		case serveErr := <-done:
			t.Fatalf("cmdServe returned early: %v", serveErr)
		default:
		}
		if time.Now().After(deadline) {
			t.Fatal(err)
		}
	}
	wantTools(t, cs, "s_one")

	writeConfig(t, path, config("two"))
	if err := syscall.Kill(os.Getpid(), syscall.SIGUSR1); err != nil {
		t.Fatal(err)
	}
	for deadline := time.Now().Add(10 * time.Second); toolNames(t, cs) != "s_two"; time.Sleep(10 * time.Millisecond) {
		if time.Now().After(deadline) {
			t.Fatalf("tools = %q, want s_two", toolNames(t, cs))
		}
	}

	cancel()
	select {
	case err := <-done:
		if err != nil {
			t.Errorf("cmdServe = %v, want nil", err)
		}
	case <-time.After(defaultShutdownGrace + 5*time.Second):
		t.Fatal("cmdServe did not return")
	}
}

func TestInputSchema(t *testing.T) {
	n := func(v int) *int { return &v }
	f := func(v float64) *float64 { return &v }
	got, err := json.Marshal((&tool{Params: []*param{
		{Name: "s", Type: "string", Description: "A string.", Required: true, Enum: []string{"a", "b"}, Pattern: "[ab]", MaxLength: n(5), Default: "a"},
		{Name: "i", Type: "integer", Min: f(1), Max: f(100), Default: 20},
		{Name: "x", Type: "number", Max: f(1.5)},
		{Name: "b", Type: "boolean", Default: false},
		{Name: "l", Type: "array", Pattern: "x+", MaxLength: n(9), MaxItems: n(2), Enum: []string{"x"}},
	}}).inputSchema())
	if err != nil {
		t.Fatal(err)
	}
	const want = `{"additionalProperties":false,"properties":{` +
		`"b":{"default":false,"type":"boolean"},` +
		`"i":{"default":20,"maximum":100,"minimum":1,"type":"integer"},` +
		`"l":{"items":{"enum":["x"],"maxLength":9,"pattern":"^(?:x+)$","type":"string"},"maxItems":2,"type":"array"},` +
		`"s":{"default":"a","description":"A string.","enum":["a","b"],"maxLength":5,"pattern":"^(?:[ab])$","type":"string"},` +
		`"x":{"maximum":1.5,"type":"number"}},` +
		`"required":["s"],"type":"object"}`
	if string(got) != want {
		t.Errorf("schema:\n got %s\nwant %s", got, want)
	}
	got, err = json.Marshal((&tool{}).inputSchema())
	if err != nil {
		t.Fatal(err)
	}
	if string(got) != `{"additionalProperties":false,"properties":{},"required":[],"type":"object"}` {
		t.Errorf("empty schema = %s", got)
	}
}

func TestResultText(t *testing.T) {
	for _, tc := range []struct {
		res  result
		want string
	}{
		{result{}, ""},
		{result{stdout: "out\n"}, "out\n"},
		{result{stdout: "out", stderr: "err\n"}, "out\n[stderr]\nerr\n"},
		{result{stderr: "err", exitCode: 2}, "[stderr]\nerr\n[exit code 2]"},
		{result{stdout: "out\n", stdoutTruncated: true, stderrTruncated: true, timedOut: true, exitCode: -1}, "out\n[stdout truncated]\n[stderr truncated]\n[timed out]"},
	} {
		if got := tc.res.String(); got != tc.want {
			t.Errorf("(%+v).String() = %q, want %q", tc.res, got, tc.want)
		}
	}
}

func fakeOpencode(t *testing.T) (*generator, string) {
	t.Helper()
	const script = `#!/bin/sh
out="${0%/*}"
n=$(ls "$out" | grep -c '^cwd-')
pwd -P > "$out/cwd-$n"
printf '%s' "$OPENCODE_CONFIG_CONTENT" > "$out/env-$n"
i=0
for a in "$@"; do
	printf '%s' "$a" > "$out/arg-$n-$i"
	i=$((i+1))
done
[ "$n" != "$FAKE_FAIL_AT" ]
`
	out := t.TempDir()
	bin := filepath.Join(out, "opencode")
	if err := os.WriteFile(bin, []byte(script), 0o755); err != nil {
		t.Fatal(err)
	}
	return &generator{opencodeBin: bin}, out
}

func recorded(t *testing.T, path string) string {
	t.Helper()
	data, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	return string(data)
}

func TestGenerate(t *testing.T) {
	gen, out := fakeOpencode(t)
	root, err := filepath.EvalSymlinks(t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	if err := os.Mkdir(filepath.Join(root, "sub"), 0o750); err != nil {
		t.Fatal(err)
	}
	t.Chdir(root)
	t.Setenv("OPENCODE_CONFIG_CONTENT", "stale")

	cases := []struct {
		arg, cli, server string
	}{
		{"git", "git", "git"},
		{"my-tool_2", "my-tool_2", "my-tool_2"},
		{"g++", "g++", "g__"},
		{"python3.9", "python3.9", "python3_9"},
		{"/usr/local/bin/gh", "/usr/local/bin/gh", "gh"},
		{"/home/u/bin/tool-2", "/home/u/bin/tool-2", "tool-2"},
		{"./bin/tool", filepath.Join(root, "bin/tool"), "tool"},
		{"bin/../other", filepath.Join(root, "other"), "other"},
	}
	args := make([]string, len(cases))
	for i, c := range cases {
		args[i] = c.arg
	}
	if err := gen.run(t.Context(), "sub/my.yaml", args); err != nil {
		t.Fatal(err)
	}
	const gitSpec = `{"agents": {"cli-to-mcp": {
	  "description": "Explores a CLI's help and writes the cli-to-mcp config",
	  "mode": "primary",
	  "permissions": [
	    {"action": "*",     "resource": "*",            "effect": "deny"},
	    {"action": "shell", "resource": "git --help",   "effect": "allow"},
	    {"action": "shell", "resource": "git * --help", "effect": "allow"},
	    {"action": "shell", "resource": "git help *",   "effect": "allow"},
	    {"action": "read",  "resource": "my.yaml",      "effect": "allow"},
	    {"action": "edit",  "resource": "my.yaml",      "effect": "allow"}
	  ]}}}`
	for n, tc := range cases {
		for i, want := range []string{"run", "--standalone", "--agent", "cli-to-mcp"} {
			if got := recorded(t, filepath.Join(out, fmt.Sprintf("arg-%d-%d", n, i))); got != want {
				t.Errorf("run %d arg %d = %q, want %q", n, i, got, want)
			}
		}
		prompt := recorded(t, filepath.Join(out, fmt.Sprintf("arg-%d-4", n)))
		for _, want := range []string{
			fmt.Sprintf("%q", tc.cli+" --help"),
			fmt.Sprintf("%q", tc.cli+" <subcommand> --help"),
			fmt.Sprintf("server named %q", tc.server),
			`file "my.yaml"`,
			"mode: local",
			"command: " + tc.cli,
			"api_keys",
			reference,
		} {
			if !strings.Contains(prompt, want) {
				t.Errorf("run %d (%s): prompt lacks %q", n, tc.cli, want)
			}
		}
		if strings.Contains(strings.TrimSuffix(prompt, reference), "{") {
			t.Errorf("run %d (%s): prompt has an unreplaced placeholder", n, tc.cli)
		}
		if _, err := os.Stat(filepath.Join(out, fmt.Sprintf("arg-%d-5", n))); err == nil {
			t.Errorf("run %d has more than 5 arguments", n)
		}
		if got, want := strings.TrimSpace(recorded(t, filepath.Join(out, fmt.Sprintf("cwd-%d", n)))), filepath.Join(root, "sub"); got != want {
			t.Errorf("run %d ran in %q, want %q", n, got, want)
		}
		envRaw := recorded(t, filepath.Join(out, fmt.Sprintf("env-%d", n)))
		if n == 0 {
			var got, want any
			if err := json.Unmarshal([]byte(envRaw), &got); err != nil {
				t.Fatal(err)
			}
			if err := json.Unmarshal([]byte(gitSpec), &want); err != nil {
				t.Fatal(err)
			}
			if !reflect.DeepEqual(got, want) {
				t.Errorf("git config = %s\nwant %s", envRaw, gitSpec)
			}
		}
		var cfg map[string]map[string]agentDef
		if err := json.Unmarshal([]byte(envRaw), &cfg); err != nil {
			t.Fatal(err)
		}
		wantRules := []agentRule{
			{"*", "*", "deny"},
			{"shell", tc.cli + " --help", "allow"},
			{"shell", tc.cli + " * --help", "allow"},
			{"shell", tc.cli + " help *", "allow"},
			{"read", "my.yaml", "allow"},
			{"edit", "my.yaml", "allow"},
		}
		if rules := cfg["agents"]["cli-to-mcp"].Permissions; !reflect.DeepEqual(rules, wantRules) {
			t.Errorf("run %d rules = %+v\nwant %+v", n, rules, wantRules)
		}
	}
	if _, err := os.Stat(filepath.Join(out, fmt.Sprintf("cwd-%d", len(cases)))); err == nil {
		t.Error("opencode ran more than once per CLI")
	}
	if args[6] != "./bin/tool" {
		t.Error("cmdGenerate changed its arguments")
	}
}

func TestGenerateStopsAtFailure(t *testing.T) {
	gen, out := fakeOpencode(t)
	t.Setenv("FAKE_FAIL_AT", "1")
	err := gen.run(t.Context(), filepath.Join(t.TempDir(), "my.yaml"), []string{"git", "gh", "jq"})
	if err == nil || !strings.Contains(err.Error(), "gh") {
		t.Fatalf("err = %v, want one naming gh", err)
	}
	if _, err := os.Stat(filepath.Join(out, "cwd-1")); err != nil {
		t.Error("the second run did not happen")
	}
	if _, err := os.Stat(filepath.Join(out, "cwd-2")); err == nil {
		t.Error("a run happened after the failing one")
	}
}

func TestGenerateBadCLIName(t *testing.T) {
	gen, out := fakeOpencode(t)
	for _, cli := range []string{"git log", "a*", "a?", "/usr/bin/g*", "./my tool", "a\tb", "a\nb"} {
		if err := gen.run(t.Context(), filepath.Join(t.TempDir(), "my.yaml"), []string{"git", cli}); err == nil {
			t.Errorf("CLI name %q accepted", cli)
		}
	}
	if _, err := os.Stat(filepath.Join(out, "cwd-0")); err == nil {
		t.Error("opencode ran despite a bad CLI name")
	}
}

func TestGenerateMissingOpencode(t *testing.T) {
	gen := &generator{opencodeBin: filepath.Join(t.TempDir(), "opencode")}
	err := gen.run(t.Context(), filepath.Join(t.TempDir(), "my.yaml"), []string{"git"})
	if err == nil || !strings.Contains(err.Error(), "opencode not found") {
		t.Fatalf("err = %v, want opencode not found", err)
	}
}

func TestConcurrencyConfig(t *testing.T) {
	const servers = "servers: {s: {tools: [{name: nap, command: sleep}]}}\n"
	if c, err := parseConfig([]byte(servers)); err != nil || c.Concurrency != 0 || c.inFlight != nil {
		t.Errorf("default: concurrency %d, limiter %v, err %v", c.Concurrency, c.inFlight, err)
	}
	if c, err := parseConfig([]byte("concurrency: 2\n" + servers)); err != nil || c.Concurrency != 2 || c.inFlight == nil {
		t.Errorf("concurrency 2: %+v, err %v", c, err)
	}
	if _, err := parseConfig([]byte("concurrency: -1\n" + servers)); err == nil || !strings.Contains(err.Error(), "concurrency must be 0 (no limit) or more") {
		t.Errorf("negative concurrency: err = %v", err)
	}
}

func TestConcurrencyLimitsInFlightCalls(t *testing.T) {
	for _, tc := range []struct {
		name, limit string
		serial      bool
	}{
		{"limit of one", "concurrency: 1\n", true},
		{"no limit", "", false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			s := startService(t, tc.limit+`servers: {s: {tools: [{name: nap, command: sleep, args: ["0.4"]}]}}`)
			cs := connectLocal(t, s)
			start := time.Now()
			errs := make(chan error, 3)
			var wg sync.WaitGroup
			for range 3 {
				wg.Go(func() {
					res, err := cs.CallTool(t.Context(), &mcp.CallToolParams{Name: "s_nap"})
					if err == nil && res.IsError {
						err = errors.New("the tool call failed")
					}
					errs <- err
				})
			}
			wg.Wait()
			close(errs)
			for err := range errs {
				if err != nil {
					t.Fatal(err)
				}
			}
			elapsed := time.Since(start)
			if tc.serial && elapsed < 1100*time.Millisecond {
				t.Errorf("three 0.4s calls took %v: they overlapped despite concurrency: 1", elapsed)
			}
			if !tc.serial && elapsed > 1000*time.Millisecond {
				t.Errorf("three 0.4s calls took %v: they did not run at the same time", elapsed)
			}
		})
	}
}

func TestConcurrencyHoldsAcrossReload(t *testing.T) {
	const servers = `servers: {s: {tools: [{name: nap, command: sleep, args: ["0.5"]}]}}`
	s := startService(t, "concurrency: 1\n"+servers)
	cs := connectLocal(t, s)
	limiter := s.cur.Load().cfg.inFlight

	start := time.Now()
	first := make(chan error, 1)
	go func() {
		_, err := cs.CallTool(t.Context(), &mcp.CallToolParams{Name: "s_nap"})
		first <- err
	}()
	time.Sleep(150 * time.Millisecond)
	s.reload([]byte("concurrency: 1\n" + servers))
	if s.cur.Load().cfg.inFlight != limiter {
		t.Fatal("a reload with the same concurrency replaced the limiter")
	}
	if _, err := cs.CallTool(t.Context(), &mcp.CallToolParams{Name: "s_nap"}); err != nil {
		t.Fatal(err)
	}
	if err := <-first; err != nil {
		t.Fatal(err)
	}
	if elapsed := time.Since(start); elapsed < 950*time.Millisecond {
		t.Errorf("two 0.5s calls around a reload took %v: the second did not wait for the first", elapsed)
	}

	s.reload([]byte("concurrency: 2\n" + servers))
	if s.cur.Load().cfg.inFlight == limiter {
		t.Error("a reload with a different concurrency kept the old limiter")
	}
}

func TestGenerateModel(t *testing.T) {
	gen, out := fakeOpencode(t)
	gen.model = "anthropic/claude-fable-5-2#high"
	if err := gen.run(t.Context(), filepath.Join(t.TempDir(), "my.yaml"), []string{"git"}); err != nil {
		t.Fatal(err)
	}
	for i, want := range []string{"run", "--standalone", "--agent", "cli-to-mcp", "--model", "anthropic/claude-fable-5-2#high"} {
		if got := recorded(t, filepath.Join(out, fmt.Sprintf("arg-0-%d", i))); got != want {
			t.Errorf("arg %d = %q, want %q", i, got, want)
		}
	}
	if prompt := recorded(t, filepath.Join(out, "arg-0-6")); !strings.Contains(prompt, `server named "git"`) {
		t.Errorf("the prompt is not the last argument: %q", prompt)
	}
}

func TestDefaultsAreNormalized(t *testing.T) {
	load := func(typ, def string) (*param, error) {
		c, err := parseConfig([]byte("servers: {s: {tools: [{name: t, command: echo, args: [{param: p}], params: [{name: p, type: " + typ + ", default: " + def + "}]}]}}"))
		if err != nil {
			return nil, err
		}
		return c.Servers["s"].Tools[0].Params[0], nil
	}
	for _, tc := range []struct{ typ, def, want string }{
		{"integer", "20", "20"},
		{"integer", "1.0", "1"},
		{"number", "0.5", "0.5"},
		{"number", "3", "3"},
	} {
		p, err := load(tc.typ, tc.def)
		if err != nil {
			t.Errorf("%s default %s: %v", tc.typ, tc.def, err)
			continue
		}
		if p.Default != json.Number(tc.want) {
			t.Errorf("%s default %s = %#v, want json.Number(%q)", tc.typ, tc.def, p.Default, tc.want)
		}
		if got, err := p.render(p.Default, false); err != nil || len(got) != 1 || got[0] != tc.want {
			t.Errorf("%s default %s renders %q, %v", tc.typ, tc.def, got, err)
		}
	}
	for _, tc := range []struct{ typ, def string }{{"integer", "1.5"}, {"integer", `"5"`}, {"number", ".nan"}, {"number", ".inf"}, {"integer", "-1"}} {
		if _, err := load(tc.typ, tc.def); err == nil {
			t.Errorf("%s default %s was accepted", tc.typ, tc.def)
		}
	}
}
