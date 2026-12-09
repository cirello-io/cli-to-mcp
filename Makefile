GOLANGCI_LINT ?= go run github.com/golangci/golangci-lint/v2/cmd/golangci-lint@latest
TLA_JAR ?= $(HOME)/.cache/tla/tla2tools.jar
TLA_URL := https://github.com/tlaplus/tlaplus/releases/latest/download/tla2tools.jar
TLC_DIR := $(shell mktemp -d -u)

.PHONY: all test lint verification

all: test lint verification

test:
	go vet ./...
	go test -race -count=1 ./...

lint:
	$(GOLANGCI_LINT) run

verification: $(TLA_JAR)
	java -cp $(TLA_JAR) tlc2.TLC -workers auto -noGenerateSpecTE \
		-config verification/Server.cfg -metadir $(TLC_DIR) verification/Server.tla
	rm -rf $(TLC_DIR)

$(TLA_JAR):
	mkdir -p $(dir $@)
	curl -fsSL -o $@ $(TLA_URL)
