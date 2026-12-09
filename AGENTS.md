# AGENTS.md

Do not write comments in code. This applies to every source file in this
repository: Go files, the Makefile, `.golangci.yml` and the TLA+ model.

The only exceptions are lines the tools require: Go compiler directives that
start with `//go:` (such as `//go:embed`), and in `verification/Server.tla` the
delimiters of the PlusCal algorithm block and the `\* BEGIN TRANSLATION` /
`\* END TRANSLATION` markers. Do not use `//nolint` comments; exclude a lint
rule in `.golangci.yml` instead.
