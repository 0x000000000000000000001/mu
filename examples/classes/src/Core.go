package coreffi

import (
	"fmt"
	"gopurs/output/gopurs_runtime"
	"strconv"
)

func AddInt(a int64, b int64) int64 {
	return a + b
}

func SubInt(a int64, b int64) int64 {
	return a - b
}

func MulInt(a int64, b int64) int64 {
	return a * b
}

func EqIntImpl(a int64, b int64) bool {
	return a == b
}

func ShowIntImpl(n int64) string {
	return strconv.FormatInt(n, 10)
}

func ShowBoolImpl(b bool) string {
	if b {
		return "true"
	}
	return "false"
}

func AppendStrImpl(a string, b string) string {
	return a + b
}

func PrintLine(msg string) {
	fmt.Println(msg)
}

func BindEffectImpl(a gopurs_runtime.Value, f gopurs_runtime.Value, _ gopurs_runtime.Value) gopurs_runtime.Value {
	resA := gopurs_runtime.Apply(a, gopurs_runtime.Value{})
	return gopurs_runtime.Apply2(f, resA, gopurs_runtime.Value{})
}
