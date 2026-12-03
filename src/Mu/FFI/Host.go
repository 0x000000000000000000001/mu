package muhost

import (
	"fmt"
	"os"
)

type ReadResult struct {
	Error string
	Ok    bool
	Value string
}

type WriteResult struct {
	Error string
	Ok    bool
}

func Argv() []string {
	if len(os.Args) <= 1 {
		return []string{}
	}
	return append([]string(nil), os.Args[1:]...)
}

func ReadTextFile(path string) ReadResult {
	data, err := os.ReadFile(path)
	if err != nil {
		return ReadResult{Ok: false, Value: "", Error: err.Error()}
	}
	return ReadResult{Ok: true, Value: string(data), Error: ""}
}

func WriteTextFile(path string, content string) WriteResult {
	if err := os.WriteFile(path, []byte(content), 0o644); err != nil {
		return WriteResult{Ok: false, Error: err.Error()}
	}
	return WriteResult{Ok: true, Error: ""}
}

func MkdirAll(path string) WriteResult {
	if err := os.MkdirAll(path, 0o755); err != nil {
		return WriteResult{Ok: false, Error: err.Error()}
	}
	return WriteResult{Ok: true, Error: ""}
}

func PrintLine(message string) {
	fmt.Println(message)
}

func PrintErrLine(message string) {
	fmt.Fprintln(os.Stderr, message)
}

func ExitCode(code int64) {
	os.Exit(int(code))
}
