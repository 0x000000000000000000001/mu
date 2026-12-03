package mainffi

import "fmt"

func PrintLine(msg string) {
	fmt.Println(msg)
}

func Concat(a string, b string) string {
	return a + b
}
