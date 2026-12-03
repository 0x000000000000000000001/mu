package mainffi

import (
	"fmt"
	"strconv"
)

func PrintLine(msg string) {
	fmt.Println(msg)
}

func AddInt(a int64, b int64) int64 {
	return a + b
}

func SubInt(a int64, b int64) int64 {
	return a - b
}

func MulInt(a int64, b int64) int64 {
	return a * b
}

func EqInt(a int64, b int64) bool {
	return a == b
}

func ShowInt(n int64) string {
	return strconv.FormatInt(n, 10)
}

func ShowBool(b bool) string {
	if b {
		return "true"
	}
	return "false"
}

func Concat(a string, b string) string {
	return a + b
}
