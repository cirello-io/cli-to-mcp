package main

import (
	"bytes"
	"context"
	"crypto/rand"
	"crypto/subtle"
	_ "embed"
	"encoding/base64"
	"encoding/hex"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"log"
	"maps"
	"math"
	"net/http"
	"os"
	"os/exec"
	"os/signal"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"syscall"
	"text/template"
	"time"
	"unicode"
	"unicode/utf8"

	"github.com/modelcontextprotocol/go-sdk/mcp"
	"go.yaml.in/yaml/v4"
	"golang.org/x/crypto/argon2"
	"golang.org/x/sync/semaphore"
)

const usage = `Usage:
  cli-to-mcp [-config FILE] serve
  cli-to-mcp [-config FILE] [-model MODEL] generate CLI [CLI...]
  cli-to-mcp secret NAME
`

func main() {
	os.Exit(run())
}

func run() int {
	log.SetPrefix("cli-to-mcp: ")
	log.SetFlags(0)
	configPath := flag.String("config", "cli-to-mcp.yaml", "configuration file")
	model := flag.String("model", "", "model for generate, as provider/model#variant (default: opencode's own default)")
	flag.Usage = func() {
		_, _ = fmt.Fprint(flag.CommandLine.Output(), usage)
		flag.PrintDefaults()
	}
	flag.Parse()

	ctx, stop := signal.NotifyContext(context.Background(), os.Interrupt, syscall.SIGTERM)
	defer stop()

	var err error
	switch args := flag.Args(); {
	case len(args) == 1 && args[0] == "serve":
		err = cmdServe(ctx, *configPath)
	case len(args) >= 2 && args[0] == "generate":
		err = (&generator{opencodeBin: "opencode", model: *model}).run(ctx, *configPath, args[1:])
	case len(args) >= 1 && args[0] == "secret":
		err = cmdSecret(args[1:], os.Stdout)
	default:
		flag.Usage()
		return 2
	}
	if err != nil {
		log.Print(err)
		return 1
	}
	return 0
}

type config struct {
	Mode        string             `yaml:"mode"`
	Port        int                `yaml:"port"`
	Concurrency int                `yaml:"concurrency"`
	Servers     map[string]*server `yaml:"servers"`

	inFlight *semaphore.Weighted
}

type server struct {
	Tools   []*tool   `yaml:"tools"`
	APIKeys []*apiKey `yaml:"api_keys"`
}

type apiKey struct {
	name     string
	argon2id string
}

func (k *apiKey) UnmarshalYAML(node *yaml.Node) error {
	if node.Kind != yaml.MappingNode || len(node.Content) != 2 {
		return fmt.Errorf("line %d: an api_keys entry must be a single NAME: HASH pair", node.Line)
	}
	k.name, k.argon2id = node.Content[0].Value, node.Content[1].Value
	return nil
}

type tool struct {
	Name        string        `yaml:"name"`
	Description string        `yaml:"description"`
	Command     string        `yaml:"command"`
	Args        []arg         `yaml:"args"`
	Params      []*param      `yaml:"params"`
	Timeout     time.Duration `yaml:"-"`
	MaxOutput   size          `yaml:"max_output"`
	Stdin       *paramRef     `yaml:"stdin"`
	Env         env           `yaml:"env"`
}

type arg struct {
	literal string
	param   string
}

type paramRef struct {
	Param string `yaml:"param"`
}

type env struct {
	Values  map[string]string `yaml:"values"`
	Inherit []string          `yaml:"inherit"`
}

type param struct {
	Name        string   `yaml:"name"`
	Type        string   `yaml:"type"`
	Description string   `yaml:"description"`
	Flag        string   `yaml:"flag"`
	Required    bool     `yaml:"required"`
	Default     any      `yaml:"default"`
	Enum        []string `yaml:"enum"`
	Pattern     string   `yaml:"pattern"`
	MaxLength   *int     `yaml:"max_length"`
	Min         *float64 `yaml:"min"`
	Max         *float64 `yaml:"max"`
	MaxItems    *int     `yaml:"max_items"`

	re *regexp.Regexp
}

const timeoutOff time.Duration = -1

type size int64

var (
	nameRE    = regexp.MustCompile(`^[a-zA-Z0-9_-]+$`)
	sizeUnits = map[string]int64{
		"": 1, "B": 1,
		"KB": 1e3, "MB": 1e6, "GB": 1e9,
		"KiB": 1 << 10, "MiB": 1 << 20, "GiB": 1 << 30,
	}
)

func (t *tool) UnmarshalYAML(node *yaml.Node) error {
	type plain tool
	p := plain{Timeout: 30 * time.Second, MaxOutput: 256 << 10}
	if err := node.Decode(&p); err != nil {
		return err
	}
	*t = tool(p)
	for i := 0; i+1 < len(node.Content); i += 2 {
		key, value := node.Content[i], node.Content[i+1]
		if key.Value != "timeout" || value.ShortTag() == "!!null" {
			continue
		}
		if value.Value == "off" {
			t.Timeout = timeoutOff
			continue
		}
		d, err := time.ParseDuration(value.Value)
		if err != nil {
			return fmt.Errorf("line %d: %w", value.Line, err)
		}
		t.Timeout = d
	}
	return nil
}

func (a *arg) UnmarshalYAML(node *yaml.Node) error {
	var ref paramRef
	switch node.Kind {
	case yaml.ScalarNode:
		a.literal = node.Value
		return nil
	case yaml.MappingNode:
		if err := node.Decode(&ref); err != nil {
			return err
		}
	case yaml.DocumentNode, yaml.SequenceNode, yaml.AliasNode, yaml.StreamNode:
	}
	if ref.Param == "" {
		return fmt.Errorf("line %d: an arg must be a string or {param: NAME}", node.Line)
	}
	a.param = ref.Param
	return nil
}

func (s *size) UnmarshalYAML(node *yaml.Node) error {
	v, err := parseSize(node.Value)
	if err != nil {
		return fmt.Errorf("line %d: %w", node.Line, err)
	}
	*s = v
	return nil
}

func (s size) String() string {
	for _, u := range []string{"GiB", "GB", "MiB", "MB", "KiB", "KB"} {
		if m := sizeUnits[u]; s != 0 && int64(s)%m == 0 {
			return strconv.FormatInt(int64(s)/m, 10) + u
		}
	}
	return strconv.FormatInt(int64(s), 10) + "B"
}

func parseSize(s string) (size, error) {
	i := strings.IndexFunc(s, func(r rune) bool { return r < '0' || r > '9' })
	if i < 0 {
		i = len(s)
	}
	n, err := strconv.ParseInt(s[:i], 10, 64)
	mult, ok := sizeUnits[s[i:]]
	if err != nil || !ok || n > math.MaxInt64/mult {
		return 0, fmt.Errorf("invalid size %q (want a whole number with B, KB, MB, GB, KiB, MiB or GiB)", s)
	}
	return size(n * mult), nil
}

func loadConfig(path string) (*config, []byte, error) {
	data, err := os.ReadFile(path)
	if err != nil {
		return nil, nil, err
	}
	c, err := parseConfig(data)
	if err != nil {
		return nil, nil, fmt.Errorf("%s: %w", path, err)
	}
	return c, data, nil
}

func parseConfig(data []byte) (*config, error) {
	c := &config{}
	if err := yaml.Unmarshal(data, c); err != nil {
		return nil, err
	}
	switch c.Mode {
	case "":
		c.Mode = "local"
	case "local":
	case "http":
		if c.Port < 1 || c.Port > 65535 {
			return nil, fmt.Errorf("mode http needs port 1-65535, got %d", c.Port)
		}
	default:
		return nil, fmt.Errorf("mode %q: must be local or http", c.Mode)
	}
	if c.Concurrency < 0 {
		return nil, fmt.Errorf("concurrency must be 0 (no limit) or more, got %d", c.Concurrency)
	}
	if c.Concurrency > 0 {
		c.inFlight = semaphore.NewWeighted(int64(c.Concurrency))
	}
	seen := map[string]string{}
	for _, name := range slices.Sorted(maps.Keys(c.Servers)) {
		if !nameRE.MatchString(name) {
			return nil, fmt.Errorf("server %q: name must match %s", name, nameRE)
		}
		s := c.Servers[name]
		if s == nil {
			s = &server{}
			c.Servers[name] = s
		}
		for i, k := range s.APIKeys {
			if k == nil || k.name == "" || k.argon2id == "" {
				return nil, fmt.Errorf("server %q: api_keys entry %d needs a name and a hash", name, i+1)
			}
		}
		for i, t := range s.Tools {
			if t == nil || !nameRE.MatchString(t.Name) {
				return nil, fmt.Errorf("server %q: tool %d: name must match %s", name, i+1, nameRE)
			}
			full, where := name+"_"+t.Name, fmt.Sprintf("server %q tool %q", name, t.Name)
			if prev, ok := seen[full]; ok {
				return nil, fmt.Errorf("%s: full name %q is already used by %s", where, full, prev)
			}
			seen[full] = where
			if err := t.validate(); err != nil {
				return nil, fmt.Errorf("server %q: tool %q: %w", name, t.Name, err)
			}
		}
	}
	return c, nil
}

func (t *tool) validate() error {
	if t.Command == "" {
		return errors.New("needs a command")
	}
	if t.Timeout <= 0 && t.Timeout != timeoutOff {
		return fmt.Errorf("timeout must be > 0 or off, got %s", t.Timeout)
	}
	params, refs := map[string]*param{}, map[string]int{}
	for i, p := range t.Params {
		if p == nil || p.Name == "" {
			return fmt.Errorf("param %d: needs a name", i+1)
		}
		if params[p.Name] != nil {
			return fmt.Errorf("param %q: defined more than once", p.Name)
		}
		params[p.Name] = p
	}
	for _, a := range t.Args {
		if a.param == "" {
			continue
		}
		if params[a.param] == nil {
			return fmt.Errorf("args reference unknown param %q", a.param)
		}
		refs[a.param]++
	}
	var stdin *param
	if t.Stdin != nil {
		if stdin = params[t.Stdin.Param]; stdin == nil {
			return fmt.Errorf("stdin references unknown param %q", t.Stdin.Param)
		}
		if stdin.Type != "string" {
			return fmt.Errorf("param %q: used for stdin, so it must be type string, not %q", stdin.Name, stdin.Type)
		}
		refs[stdin.Name]++
	}
	for _, p := range t.Params {
		if n := refs[p.Name]; n != 1 {
			return fmt.Errorf("param %q: must be referenced exactly once in args or stdin, found %d references", p.Name, n)
		}
		if err := p.validate(p == stdin); err != nil {
			return fmt.Errorf("param %q: %w", p.Name, err)
		}
	}
	return nil
}

func (p *param) validate(forStdin bool) error {
	text := p.Type == "string" || p.Type == "array"
	num := p.Type == "integer" || p.Type == "number"
	switch {
	case !text && !num && p.Type != "boolean":
		return fmt.Errorf("type %q: must be string, integer, number, boolean or array", p.Type)
	case !text && (p.Enum != nil || p.Pattern != "" || p.MaxLength != nil):
		return fmt.Errorf("enum, pattern and max_length apply only to string and array, not %s", p.Type)
	case !num && (p.Min != nil || p.Max != nil):
		return fmt.Errorf("min and max apply only to integer and number, not %s", p.Type)
	case p.Type != "array" && p.MaxItems != nil:
		return fmt.Errorf("max_items applies only to array, not %s", p.Type)
	case p.Type == "boolean" && (p.Flag == "" || strings.HasSuffix(p.Flag, "=")):
		return fmt.Errorf(`boolean needs a flag that does not end in "=", got %q`, p.Flag)
	}
	if p.Pattern != "" {

		_, err := regexp.Compile(p.Pattern)
		if err == nil {
			p.re, err = regexp.Compile("^(?:" + p.Pattern + ")$")
		}
		if err != nil {
			return fmt.Errorf("pattern: %w", err)
		}
	}
	if p.Default != nil {
		data, err := json.Marshal(p.Default)
		if err != nil {
			return fmt.Errorf("default: %w", err)
		}
		dec := json.NewDecoder(bytes.NewReader(data))
		dec.UseNumber()
		var normalized any
		if err := dec.Decode(&normalized); err != nil {
			return fmt.Errorf("default: %w", err)
		}
		p.Default = normalized
		if _, err := p.render(p.Default, forStdin); err != nil {
			return fmt.Errorf("default: %w", err)
		}
	}
	return nil
}

type result struct {
	stdout, stderr                   string
	exitCode                         int
	timedOut                         bool
	stdoutTruncated, stderrTruncated bool
}

func (p *param) render(v any, forStdin bool) ([]string, error) {
	if forStdin && p.Type != "string" {
		return nil, fmt.Errorf("%s: a stdin param must be a string", p.Name)
	}
	if p.Type == "boolean" {
		b, ok := v.(bool)
		if !ok {
			return nil, fmt.Errorf("%s: must be a boolean", p.Name)
		}
		if !b {
			return nil, nil
		}
		return []string{p.Flag}, nil
	}
	vals, err := p.values(v, forStdin)
	if err != nil {
		return nil, fmt.Errorf("%s: %w", p.Name, err)
	}
	if forStdin || p.Flag == "" {
		return vals, nil
	}
	var out []string
	for _, s := range vals {
		if strings.HasSuffix(p.Flag, "=") {
			out = append(out, p.Flag+s)
		} else {
			out = append(out, p.Flag, s)
		}
	}
	return out, nil
}

func (p *param) values(v any, forStdin bool) ([]string, error) {
	switch p.Type {
	case "string":
		s, ok := v.(string)
		if !ok {
			return nil, errors.New("must be a string")
		}
		if err := p.checkString(s, forStdin); err != nil {
			return nil, err
		}
		return []string{s}, nil
	case "integer":
		num, _ := v.(json.Number)
		n, err := num.Int64()
		if err != nil {
			return nil, errors.New("must be an integer")
		}
		if err := p.checkRange(float64(n), n < 0); err != nil {
			return nil, err
		}
		return []string{strconv.FormatInt(n, 10)}, nil
	case "number":
		num, _ := v.(json.Number)
		f, err := num.Float64()
		if err != nil || math.IsInf(f, 0) || math.IsNaN(f) {
			return nil, errors.New("must be a finite number")
		}
		if err := p.checkRange(f, math.Signbit(f)); err != nil {
			return nil, err
		}
		return []string{strconv.FormatFloat(f, 'f', -1, 64)}, nil
	case "array":
		items, ok := v.([]any)
		if !ok {
			return nil, errors.New("must be an array of strings")
		}
		if p.MaxItems != nil && len(items) > *p.MaxItems {
			return nil, fmt.Errorf("must have at most %d items", *p.MaxItems)
		}
		out := make([]string, 0, len(items))
		for i, item := range items {
			s, ok := item.(string)
			if !ok {
				return nil, fmt.Errorf("item %d: must be a string", i)
			}
			if err := p.checkString(s, false); err != nil {
				return nil, fmt.Errorf("item %d: %w", i, err)
			}
			out = append(out, s)
		}
		return out, nil
	}
	return nil, fmt.Errorf("unknown type %q", p.Type)
}

func (p *param) checkString(s string, forStdin bool) error {
	if !forStdin {
		if strings.ContainsFunc(s, unicode.IsControl) {
			return errors.New("must not contain control characters")
		}
		if strings.HasPrefix(s, "-") && !strings.HasSuffix(p.Flag, "=") {
			return errors.New(`must not start with "-"`)
		}
	}
	if p.MaxLength != nil && utf8.RuneCountInString(s) > *p.MaxLength {
		return fmt.Errorf("must be at most %d characters", *p.MaxLength)
	}
	if len(p.Enum) > 0 && !slices.Contains(p.Enum, s) {
		return fmt.Errorf("must be one of: %s", strings.Join(p.Enum, ", "))
	}
	re := p.re
	if re == nil && p.Pattern != "" {
		var err error
		if re, err = regexp.Compile("^(?:" + p.Pattern + ")$"); err != nil {
			return fmt.Errorf("bad pattern: %w", err)
		}
	}
	if re != nil && !re.MatchString(s) {
		return fmt.Errorf("must match %s", p.Pattern)
	}
	return nil
}

func (p *param) checkRange(f float64, negative bool) error {
	if negative && !strings.HasSuffix(p.Flag, "=") {
		return errors.New("must not be negative")
	}
	if p.Min != nil && f < *p.Min {
		return fmt.Errorf("must be at least %v", *p.Min)
	}
	if p.Max != nil && f > *p.Max {
		return fmt.Errorf("must be at most %v", *p.Max)
	}
	return nil
}

func (t *tool) buildArgv(raw json.RawMessage) (argv []string, stdin string, err error) {
	var args map[string]any
	if len(bytes.TrimSpace(raw)) > 0 {
		dec := json.NewDecoder(bytes.NewReader(raw))
		dec.UseNumber()
		if err := dec.Decode(&args); err != nil {
			return nil, "", fmt.Errorf("arguments must be a JSON object: %w", err)
		}
	}
	rendered := map[string][]string{}
	for _, p := range t.Params {
		v, ok := args[p.Name]
		delete(args, p.Name)
		if !ok {
			if p.Default == nil {
				if p.Required {
					return nil, "", fmt.Errorf("%s: required argument is missing", p.Name)
				}
				continue
			}
			v = p.Default
		}
		isStdin := t.Stdin != nil && t.Stdin.Param == p.Name
		out, err := p.render(v, isStdin)
		if err != nil {
			return nil, "", err
		}
		if isStdin {
			stdin = out[0]
		} else {
			rendered[p.Name] = out
		}
	}
	if len(args) > 0 {
		return nil, "", fmt.Errorf("unknown arguments: %s", strings.Join(slices.Sorted(maps.Keys(args)), ", "))
	}
	for _, a := range t.Args {
		if a.param == "" {
			argv = append(argv, a.literal)
		} else {
			argv = append(argv, rendered[a.param]...)
		}
	}
	return argv, stdin, nil
}

type limitedBuffer struct {
	buf       bytes.Buffer
	max       int
	truncated bool
}

func (l *limitedBuffer) Write(b []byte) (int, error) {
	if room := max(l.max-l.buf.Len(), 0); len(b) > room {
		l.truncated = true
		l.buf.Write(b[:room])
	} else {
		l.buf.Write(b)
	}
	return len(b), nil
}

func (t *tool) run(ctx context.Context, argv []string, stdin string) (*result, error) {
	tctx, cancel := context.WithCancel(ctx)
	if t.Timeout != timeoutOff {
		tctx, cancel = context.WithTimeout(ctx, t.Timeout)
	}
	defer cancel()

	stdout, stderr := &limitedBuffer{max: int(t.MaxOutput)}, &limitedBuffer{max: int(t.MaxOutput)}
	cmd := exec.CommandContext(tctx, t.Command, argv...)
	cmdEnv := []string{}
	for _, k := range append([]string{"PATH", "HOME", "LANG"}, t.Env.Inherit...) {
		if v, ok := os.LookupEnv(k); ok {
			cmdEnv = append(cmdEnv, k+"="+v)
		}
	}
	for k, v := range t.Env.Values {
		cmdEnv = append(cmdEnv, k+"="+v)
	}
	cmd.Env = cmdEnv
	if stdin != "" {
		cmd.Stdin = strings.NewReader(stdin)
	}
	cmd.Stdout, cmd.Stderr = stdout, stderr
	cmd.SysProcAttr = &syscall.SysProcAttr{Setpgid: true}
	cmd.Cancel = func() error {
		err := syscall.Kill(-cmd.Process.Pid, syscall.SIGKILL)
		if errors.Is(err, syscall.ESRCH) {
			return os.ErrProcessDone
		}
		return err
	}
	cmd.WaitDelay = time.Second

	err := cmd.Run()
	if ctx.Err() != nil {
		return nil, ctx.Err()
	}
	if cmd.ProcessState == nil {
		return nil, err
	}
	return &result{
		stdout:          stdout.buf.String(),
		stderr:          stderr.buf.String(),
		exitCode:        cmd.ProcessState.ExitCode(),
		timedOut:        err != nil && tctx.Err() != nil,
		stdoutTruncated: stdout.truncated,
		stderrTruncated: stderr.truncated,
	}, nil
}

const (
	argon2Memory = 64 * 1024
	argon2Time   = 2
	argon2Par    = 1
	argon2MaxMem = 1024 * 1024
	argon2MaxT   = 16
	argon2MaxPar = 16
)

var (
	secretNameRE = regexp.MustCompile(`^[a-zA-Z0-9][a-zA-Z0-9_.@-]*$`)
	b64          = base64.RawStdEncoding.Strict()
)

type secretVerifier interface {
	verify(encoded, secret string) bool
}

type argon2Hasher struct{}

func (argon2Hasher) hash(secret string) (string, error) {
	salt := make([]byte, 16)
	if _, err := rand.Read(salt); err != nil {
		return "", err
	}
	key := argon2.IDKey([]byte(secret), salt, argon2Time, argon2Memory, argon2Par, 32)
	return fmt.Sprintf("$argon2id$v=%d$m=%d,t=%d,p=%d$%s$%s", argon2.Version,
		argon2Memory, argon2Time, argon2Par, b64.EncodeToString(salt), b64.EncodeToString(key)), nil
}

func (argon2Hasher) verify(encoded, secret string) bool {
	parts := strings.Split(encoded, "$")
	if len(parts) != 6 || parts[0] != "" || parts[1] != "argon2id" || parts[2] != fmt.Sprintf("v=%d", argon2.Version) {
		return false
	}
	var m, t uint32
	var p uint8
	if _, err := fmt.Sscanf(parts[3], "m=%d,t=%d,p=%d", &m, &t, &p); err != nil {
		return false
	}

	if fmt.Sprintf("m=%d,t=%d,p=%d", m, t, p) != parts[3] {
		return false
	}
	if t < 1 || t > argon2MaxT || p < 1 || p > argon2MaxPar || m < 8*uint32(p) || m > argon2MaxMem {
		return false
	}
	salt, err := b64.DecodeString(parts[4])
	if err != nil || len(salt) == 0 {
		return false
	}
	want, err := b64.DecodeString(parts[5])
	keyLen := int64(len(want))
	if err != nil || keyLen <= 0 || keyLen > math.MaxUint32 {
		return false
	}
	got := argon2.IDKey([]byte(secret), salt, t, m, p, uint32(keyLen))
	return subtle.ConstantTimeCompare(got, want) == 1
}

func cmdSecret(args []string, stdout io.Writer) error {
	if len(args) != 1 {
		return errors.New("usage: cli-to-mcp secret NAME")
	}
	name := args[0]
	if !secretNameRE.MatchString(name) {
		return fmt.Errorf("invalid name %q: must match %s", name, secretNameRE)
	}
	raw := make([]byte, 32)
	if _, err := rand.Read(raw); err != nil {
		return err
	}
	secret := hex.EncodeToString(raw)
	encoded, err := argon2Hasher{}.hash(secret)
	if err != nil {
		return err
	}
	_, err = fmt.Fprintf(stdout, "secret (shown only once): %s\n\nadd under the server's api_keys:\n      - %s: %q\n", secret, name, encoded)
	return err
}

const (
	defaultReloadInterval = time.Minute
	defaultShutdownGrace  = 5 * time.Second
)

type snapshot struct {
	cfg      *config
	verifier secretVerifier

	mu       sync.Mutex
	verified map[string][]string
}

func (s *snapshot) authorize(header string) ([]string, bool) {
	var servers []string
	for name, srv := range s.cfg.Servers {
		if len(srv.APIKeys) == 0 {
			servers = append(servers, name)
		}
	}
	if header == "" {
		return servers, true
	}
	secret, ok := strings.CutPrefix(header, "Bearer ")
	if !ok || secret == "" {
		return nil, false
	}
	s.mu.Lock()
	opened, ok := s.verified[secret]
	s.mu.Unlock()
	if !ok {
		for name, srv := range s.cfg.Servers {
			if slices.ContainsFunc(srv.APIKeys, func(k *apiKey) bool { return s.verifier.verify(k.argon2id, secret) }) {
				opened = append(opened, name)
			}
		}
		if len(opened) == 0 {
			return nil, false
		}
		s.mu.Lock()
		s.verified[secret] = opened
		s.mu.Unlock()
	}
	return append(servers, opened...), true
}

type service struct {
	path           string
	http           bool
	port           int
	reloadInterval time.Duration
	verifier       secretVerifier
	cur            atomic.Pointer[snapshot]

	local      *mcp.Server
	localTools map[string]bool
}

func newService(path string) (*service, []byte, error) {
	cfg, data, err := loadConfig(path)
	if err != nil {
		return nil, nil, err
	}
	s := &service{
		path:           path,
		http:           cfg.Mode == "http",
		port:           cfg.Port,
		reloadInterval: defaultReloadInterval,
		verifier:       argon2Hasher{},
	}
	if !s.http {
		s.local = newServer(true)
	}
	s.apply(cfg)
	return s, data, nil
}

func (s *service) apply(cfg *config) {
	if prev := s.cur.Load(); prev != nil && prev.cfg.Concurrency == cfg.Concurrency {
		cfg.inFlight = prev.cfg.inFlight
	}
	s.cur.Store(&snapshot{cfg: cfg, verifier: s.verifier, verified: map[string][]string{}})
	if s.local == nil {
		return
	}
	tools := cfg.addTools(s.local, slices.Collect(maps.Keys(cfg.Servers)))
	var gone []string
	for name := range s.localTools {
		if !tools[name] {
			gone = append(gone, name)
		}
	}
	s.local.RemoveTools(gone...)
	s.localTools = tools
}

func (s *service) reload(data []byte) {
	cfg, err := parseConfig(data)
	if err != nil {
		log.Printf("reload %s: %v (keeping the previous configuration)", s.path, err)
		return
	}
	if isHTTP := cfg.Mode == "http"; isHTTP != s.http || isHTTP && cfg.Port != s.port {
		log.Printf("reload %s: mode or port changed; restart to apply that", s.path)
	}
	s.apply(cfg)
	log.Printf("reloaded %s", s.path)
}

func (s *service) watch(ctx context.Context, sig <-chan os.Signal, last []byte) {
	tick := time.NewTicker(s.reloadInterval)
	defer tick.Stop()
	for {
		force := false
		select {
		case <-ctx.Done():
			return
		case <-sig:
			force = true
		case <-tick.C:
		}
		data, err := os.ReadFile(s.path)
		if err != nil {
			log.Printf("reload: %v (keeping the previous configuration)", err)
			continue
		}
		if !force && bytes.Equal(data, last) {
			continue
		}
		last = data
		s.reload(data)
	}
}

type grant struct {
	snap    *snapshot
	servers []string
}

type grantKey struct{}

func (s *service) handler() http.Handler {
	streamable := mcp.NewStreamableHTTPHandler(func(r *http.Request) *mcp.Server {
		g, ok := r.Context().Value(grantKey{}).(*grant)
		if !ok {
			return nil
		}
		srv := newServer(false)
		g.snap.cfg.addTools(srv, g.servers)
		return srv
	}, &mcp.StreamableHTTPOptions{Stateless: true})
	mux := http.NewServeMux()
	mux.HandleFunc("/mcp", func(w http.ResponseWriter, r *http.Request) {
		snap := s.cur.Load()
		servers, ok := snap.authorize(r.Header.Get("Authorization"))
		if !ok {
			w.Header().Set("WWW-Authenticate", "Bearer")
			http.Error(w, "unauthorized", http.StatusUnauthorized)
			return
		}
		streamable.ServeHTTP(w, r.WithContext(context.WithValue(r.Context(), grantKey{}, &grant{snap, servers})))
	})
	return mux
}

func cmdServe(ctx context.Context, configPath string) error {
	s, data, err := newService(configPath)
	if err != nil {
		return err
	}
	ctx, cancel := context.WithCancel(ctx)
	defer cancel()
	sig := make(chan os.Signal, 1)
	signal.Notify(sig, syscall.SIGUSR1)
	defer signal.Stop(sig)
	go s.watch(ctx, sig, data)

	if !s.http {
		if err := s.local.Run(ctx, &mcp.StdioTransport{}); err != nil && ctx.Err() == nil {
			return err
		}
		return nil
	}
	srv := &http.Server{Addr: fmt.Sprintf(":%d", s.port), Handler: s.handler(), ReadHeaderTimeout: 10 * time.Second}
	errc := make(chan error, 1)
	go func() { errc <- srv.ListenAndServe() }()
	log.Printf("serving http://localhost:%d/mcp", s.port)
	select {
	case err := <-errc:
		return err
	case <-ctx.Done():
	}
	sctx, stop := context.WithTimeout(context.WithoutCancel(ctx), defaultShutdownGrace)
	defer stop()
	if srv.Shutdown(sctx) != nil {
		return srv.Close()
	}
	return nil
}

func newServer(listChanged bool) *mcp.Server {
	return mcp.NewServer(&mcp.Implementation{Name: "cli-to-mcp", Version: "1"}, &mcp.ServerOptions{
		Capabilities: &mcp.ServerCapabilities{Tools: &mcp.ToolCapabilities{ListChanged: listChanged}},
	})
}

func (c *config) addTools(srv *mcp.Server, servers []string) map[string]bool {
	slices.Sort(servers)
	names := map[string]bool{}
	for _, name := range servers {
		for _, t := range c.Servers[name].Tools {
			full := name + "_" + t.Name
			names[full] = true
			srv.AddTool(&mcp.Tool{Name: full, Description: t.Description, InputSchema: t.inputSchema()},
				func(ctx context.Context, req *mcp.CallToolRequest) (*mcp.CallToolResult, error) {
					var text string
					isErr := true
					if res, err := c.call(ctx, t, req.Params.Arguments); err != nil {
						text = err.Error()
					} else {
						text, isErr = res.String(), res.exitCode != 0 || res.timedOut
					}
					return &mcp.CallToolResult{Content: []mcp.Content{&mcp.TextContent{Text: text}}, IsError: isErr}, nil
				})
		}
	}
	return names
}

func (c *config) call(ctx context.Context, t *tool, raw json.RawMessage) (*result, error) {
	argv, stdin, err := t.buildArgv(raw)
	if err != nil {
		return nil, err
	}
	if c.inFlight != nil {
		if err := c.inFlight.Acquire(ctx, 1); err != nil {
			return nil, err
		}
		defer c.inFlight.Release(1)
	}
	return t.run(ctx, argv, stdin)
}

func (t *tool) inputSchema() map[string]any {
	props := map[string]any{}
	required := []string{}
	for _, p := range t.Params {
		s := map[string]any{"type": p.Type}
		text := s
		if p.Type == "array" {
			text = map[string]any{"type": "string"}
			s["items"] = text
		}
		if p.Description != "" {
			s["description"] = p.Description
		}
		if p.Default != nil {
			s["default"] = p.Default
		}
		if len(p.Enum) > 0 {
			text["enum"] = p.Enum
		}
		if p.Pattern != "" {
			text["pattern"] = "^(?:" + p.Pattern + ")$"
		}
		if p.MaxLength != nil {
			text["maxLength"] = *p.MaxLength
		}
		if p.Min != nil {
			s["minimum"] = *p.Min
		}
		if p.Max != nil {
			s["maximum"] = *p.Max
		}
		if p.MaxItems != nil {
			s["maxItems"] = *p.MaxItems
		}
		props[p.Name] = s
		if p.Required {
			required = append(required, p.Name)
		}
	}
	return map[string]any{"type": "object", "properties": props, "required": required, "additionalProperties": false}
}

func (r *result) String() string {
	var b strings.Builder
	line := func(s string) {
		if b.Len() > 0 && !strings.HasSuffix(b.String(), "\n") {
			b.WriteByte('\n')
		}
		b.WriteString(s)
	}
	b.WriteString(r.stdout)
	if r.stderr != "" {
		line("[stderr]\n" + r.stderr)
	}
	if r.stdoutTruncated {
		line("[stdout truncated]")
	}
	if r.stderrTruncated {
		line("[stderr truncated]")
	}
	switch {
	case r.timedOut:
		line("[timed out]")
	case r.exitCode != 0:
		line(fmt.Sprintf("[exit code %d]", r.exitCode))
	}
	return b.String()
}

//go:embed reference.md
var reference string

var serverNameBadRE = regexp.MustCompile(`[^a-zA-Z0-9_-]`)

type agentRule struct {
	Action   string `json:"action"`
	Resource string `json:"resource"`
	Effect   string `json:"effect"`
}

type agentDef struct {
	Description string      `json:"description"`
	Mode        string      `json:"mode"`
	Permissions []agentRule `json:"permissions"`
}

type generator struct {
	opencodeBin string
	model       string
}

func (g *generator) run(ctx context.Context, configPath string, args []string) error {
	clis := make([]string, len(args))
	for i, cli := range args {
		if cli == "" || strings.ContainsAny(cli, "*?") || strings.ContainsFunc(cli, unicode.IsSpace) {
			return fmt.Errorf("generate: CLI %q is empty or contains '*', '?' or whitespace", cli)
		}
		if strings.ContainsRune(cli, filepath.Separator) {
			absCLI, err := filepath.Abs(cli)
			if err != nil {
				return fmt.Errorf("generate: %w", err)
			}
			cli = absCLI
		}
		clis[i] = cli
	}
	bin, err := exec.LookPath(g.opencodeBin)
	if err != nil {
		return fmt.Errorf("generate: opencode not found: %w", err)
	}
	abs, err := filepath.Abs(configPath)
	if err != nil {
		return fmt.Errorf("generate: %w", err)
	}
	dir, file := filepath.Dir(abs), filepath.Base(abs)
	tmpl, err := template.New("instructions").Parse(instructionsText)
	if err != nil {
		return fmt.Errorf("generate: %w", err)
	}
	for _, cli := range clis {
		conf, err := json.Marshal(map[string]map[string]agentDef{"agents": {"cli-to-mcp": {
			Description: "Explores a CLI's help and writes the cli-to-mcp config",
			Mode:        "primary",
			Permissions: []agentRule{
				{"*", "*", "deny"},
				{"shell", cli + " --help", "allow"},
				{"shell", cli + " * --help", "allow"},
				{"shell", cli + " help *", "allow"},
				{"read", file, "allow"},
				{"edit", file, "allow"},
			},
		}}})
		if err != nil {
			return fmt.Errorf("generate %s: %w", cli, err)
		}
		server := serverNameBadRE.ReplaceAllString(filepath.Base(cli), "_")
		var prompt strings.Builder
		if err := tmpl.Execute(&prompt, struct{ CLI, Server, File, Reference string }{cli, server, file, reference}); err != nil {
			return fmt.Errorf("generate %s: %w", cli, err)
		}
		opencodeArgs := []string{"run", "--standalone", "--agent", "cli-to-mcp"}
		if g.model != "" {
			opencodeArgs = append(opencodeArgs, "--model", g.model)
		}
		cmd := exec.CommandContext(ctx, bin, append(opencodeArgs, prompt.String())...)
		cmd.Dir = dir
		cmd.Stdin, cmd.Stdout, cmd.Stderr = os.Stdin, os.Stdout, os.Stderr

		cmd.Env = append(os.Environ(), "OPENCODE_CONFIG_CONTENT="+string(conf))
		if err := cmd.Run(); err != nil {
			return fmt.Errorf("generate %s: opencode: %w", cli, err)
		}
	}
	return nil
}

const instructionsText = `Expose the command-line program "{{.CLI}}" as MCP tools in a cli-to-mcp config file.

Explore {{.CLI}} yourself by running its help commands: start with "{{.CLI}} --help", then run
"{{.CLI}} <subcommand> --help" for every subcommand, and keep going all the way down the tree of
subcommands. Only help commands are permitted ("{{.CLI}} --help", "{{.CLI}} <subcommand...> --help",
"{{.CLI}} help <subcommand...>"); do not run anything else.

Add ONE server named "{{.Server}}" to the file "{{.File}}" in the current directory:
- If {{.File}} does not exist, create it with "mode: local" and that server.
- If it exists, keep every other server and every top-level key untouched.
- Write the file as you go: add the tools of a subcommand as soon as you have read its help,
  rather than writing everything at the end.
- Each tool runs one subcommand: "command: {{.CLI}}", with the subcommand words as literal args,
  followed by its params.
- Use typed, constrained params (integer or number with min and max, boolean flags, string with
  enum, pattern or max_length, array with max_items) rather than free-form strings.
- Do not add "api_keys".

The format of {{.File}} is described below.

{{.Reference}}`
