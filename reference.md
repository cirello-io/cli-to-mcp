# cli-to-mcp config format

A YAML file. Unknown keys are ignored.

```yaml
mode: local   # local (default): MCP over stdio. http: MCP over streamable HTTP.
port: 8080    # http mode only, 1-65535
concurrency: 0   # most tool calls running at once; 0 (default) means no limit
servers:
  SERVER:     # name matches ^[a-zA-Z0-9_-]+$
    tools:
      - ...   # list of tools, see below
```

Every tool is exposed as `<server>_<tool>`; those full names must be unique across the file.

## Tool fields

| field | meaning | default |
| --- | --- | --- |
| `name` | tool name, matches `^[a-zA-Z0-9_-]+$` | |
| `description` | what the tool does | |
| `command` | the program to run: a name looked up on PATH, or an absolute path; never through a shell | |
| `args` | list; each entry is a literal string or `{param: NAME}` | |
| `params` | list of params, see below | |
| `timeout` | Go duration string (`30s`, `2m`), must be > 0, or `off` for no timeout; the CLI is killed when it expires | `30s` |
| `max_output` | cap applied to stdout and to stderr separately: a number with unit `B`, `KB`, `MB`, `GB` (powers of 1000) or `KiB`, `MiB`, `GiB` (powers of 1024); a bare integer is bytes | `256KiB` |
| `stdin` | `{param: NAME}`: that param's value is the CLI's input | no input (the CLI sees EOF at once) |
| `env` | `values: {NAME: value}` sets variables; `inherit: [NAME]` copies them from the server's environment | only `PATH`, `HOME`, `LANG` |

Every param must be referenced exactly once: either in `args` or by `stdin`. A reference to an
unknown param is an error.

## Params

| type | accepts | optional limits |
| --- | --- | --- |
| `string` | text | `enum` (list), `pattern` (Go regexp, must match the WHOLE value), `max_length` |
| `integer` | whole numbers only | `min`, `max` |
| `number` | any finite number | `min`, `max` |
| `boolean` | true/false only | none; needs a `flag` (not ending in `=`) |
| `array` | list of strings | each item gets the string limits (`enum`, `pattern`, `max_length`); `max_items` |

All types also take `name`, `description`, `required`, `default` (used when the caller omits the
param; must itself be valid) and `flag`. There are no default limits for `max_length` / `max_items`:
set them.

## How a param becomes arguments

The param's arguments appear where `{param: NAME}` sits in `args`. Each value is exactly one argument.

- no `flag`: the value itself (positional). Arrays: one argument per item.
- `flag: "--x"`: two arguments, `--x` and the value. Arrays: repeated per item.
- `flag: "--x="`: one argument, `--x=value`. Arrays: repeated per item.
- boolean: the flag alone when true, nothing when false.
- an omitted param with no default renders nothing.

## Checks made on every call

- arguments the tool does not define are rejected; wrong JSON types are rejected;
- string values (and array items) containing control characters are rejected;
- string values/items starting with `-`, and negative integers/numbers, are rejected unless the
  param's `flag` ends in `=`.

The param used for `stdin` is exempt from the control-character and leading-`-` checks (it is not
an argument) and must be `type: string`.

## Example

```yaml
mode: local
servers:
  git:
    tools:
      - name: log
        description: Show recent commits.
        command: git
        args: [log, {param: oneline}, {param: count}, {param: author}, "--", {param: paths}]
        params:
          - {name: oneline, type: boolean, flag: "--oneline", description: One line per commit.}
          - {name: count, type: integer, flag: "--max-count=", min: 1, max: 100, default: 20}
          - {name: author, type: string, flag: "--author", max_length: 100}
          - {name: paths, type: array, max_items: 10, description: Limit to these paths.}
        timeout: 30s
        max_output: 1MiB
        env:
          values: {NO_COLOR: "1"}
      - name: hash-object
        description: Compute the object ID of the given content.
        command: git
        args: [hash-object, --stdin]
        params:
          - {name: content, type: string, required: true}
        stdin: {param: content}
```

`git_log` with `{"oneline": true, "author": "ana", "paths": ["a.go", "b.go"]}` runs
`git log --oneline --max-count=20 --author ana -- a.go b.go`.
