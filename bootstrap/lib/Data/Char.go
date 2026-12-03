package Data_Char

import "unicode/utf8"

func ToCharCode(c string) int64 {
	r, _ := utf8.DecodeRuneInString(c)
	return int64(r)
}
