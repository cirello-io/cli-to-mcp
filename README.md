# cli-to-mcp

Serves command-line programs as MCP tools declared in a YAML file.

## Usage

    go run cirello.io/cli-to-mcp@latest [-config FILE] serve
    go run cirello.io/cli-to-mcp@latest [-config FILE] [-model MODEL] generate CLI [CLI...]
    go run cirello.io/cli-to-mcp@latest secret NAME

`-config` defaults to `cli-to-mcp.yaml`. `generate` runs opencode to write the
config from each CLI's help, with opencode's default model unless `-model`
names one as `provider/model#variant`. `secret` prints a new secret and its
`api_keys` entry.
