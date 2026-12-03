GOPURS_DIR := ../gopurs/gopurs
GOPURS_BIN := $(GOPURS_DIR)/bin/gopurs
GOPURS_STRINGS := ../gopurs/gopurs-strings
TYPED_PURS_PATH := $(HOME)/.local/bin

.PHONY: all build dev test clean

all: build

build:
	PATH="$(TYPED_PURS_PATH):$(PATH)" spago build
	node $(GOPURS_DIR)/tools/library-go-dependencies.mjs output $(GOPURS_STRINGS)
	$(GOPURS_BIN) --main Main
	mkdir -p bin
	cd output && GOWORK=off GOPROXY=off GOTOOLCHAIN=local go build -mod=readonly -trimpath -o ../bin/mu ./main

dev:
	PATH="$(TYPED_PURS_PATH):$(PATH)" spago build
	node $(GOPURS_DIR)/tools/library-go-dependencies.mjs output $(GOPURS_STRINGS)
	$(GOPURS_BIN) --dev --main Main
	mkdir -p bin
	cd output && GOWORK=off GOPROXY=off GOTOOLCHAIN=local go build -mod=readonly -trimpath -o ../bin/mu ./main

test: build
	bash scripts/test.sh

clean:
	rm -rf output bin examples/hello/output examples/hello/hello examples/adt/output examples/adt/adt
