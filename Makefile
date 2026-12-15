PURUST_BIN ?= $(shell if [ -x ../purust/purust/bin/purust ]; then echo ../purust/purust/bin/purust; else command -v purust 2>/dev/null || echo purust; fi)
GOPURS_BIN ?= $(shell if [ -x ../gopurs/gopurs/bin/gopurs ]; then echo ../gopurs/gopurs/bin/gopurs; else command -v gopurs 2>/dev/null || echo gopurs; fi)

.PHONY: all build dev build-go dev-go test bootstrap clean

all: build

build:
	mkdir -p bin
	PURUST_BIN="$(PURUST_BIN)" bash scripts/build-rust.sh --output bin/mu

dev:
	mkdir -p bin
	PURUST_BIN="$(PURUST_BIN)" bash scripts/build-rust.sh --dev --output bin/mu

build-go:
	mkdir -p bin
	$(GOPURS_BIN) --spago --main Mu.Cli -o bin/mu

dev-go:
	mkdir -p bin
	$(GOPURS_BIN) --dev --spago --main Mu.Cli -o bin/mu

test: build
	GOPURS_BIN="$(GOPURS_BIN)" bash scripts/test.sh

bootstrap: dev
	GOPURS_BIN="$(GOPURS_BIN)" bash scripts/bootstrap.sh

clean:
	rm -rf output bin .bootstrap examples/hello/output examples/hello/hello examples/adt/output examples/adt/adt examples/classes/output examples/classes/classes
