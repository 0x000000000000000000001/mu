GOPURS_DIR := ../gopurs/gopurs
GOPURS_BIN := $(GOPURS_DIR)/bin/gopurs

.PHONY: all build dev test bootstrap clean

all: build

build:
	$(GOPURS_BIN) --spago --main Mu.Cli
	mkdir -p bin
	cd output && GOWORK=off GOPROXY=off GOTOOLCHAIN=local go build -mod=readonly -trimpath -o ../bin/mu ./main

dev:
	$(GOPURS_BIN) --dev --spago --main Mu.Cli
	mkdir -p bin
	cd output && GOWORK=off GOPROXY=off GOTOOLCHAIN=local go build -mod=readonly -trimpath -o ../bin/mu ./main

test: build
	bash scripts/test.sh

bootstrap: dev
	bash scripts/bootstrap.sh

clean:
	rm -rf output bin .bootstrap examples/hello/output examples/hello/hello examples/adt/output examples/adt/adt examples/classes/output examples/classes/classes
