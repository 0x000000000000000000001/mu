package Data_String_CodeUnits

import (
	"strings"
	"unicode/utf8"
)

func ToCharArray(s string) []string {
	out := make([]string, 0, utf8.RuneCountInString(s))
	for _, r := range s {
		out = append(out, string(r))
	}
	return out
}

func FromCharArray(cs []string) string {
	return strings.Join(cs, "")
}

func Singleton(c string) string {
	return c
}

func Length(s string) int64 {
	return int64(utf8.RuneCountInString(s))
}

func UnsafeCharAt(i int64, s string) string {
	idx := int(i)
	if idx < 0 {
		return ""
	}
	if utf8.RuneCountInString(s) == len(s) {
		if idx >= len(s) {
			return ""
		}
		return s[idx : idx+1]
	}
	cur := 0
	for _, r := range s {
		if cur == idx {
			return string(r)
		}
		cur++
	}
	return ""
}

func Slice(start int64, end int64, s string) string {
	rs := []rune(s)
	st := int(start)
	en := int(end)
	if st < 0 {
		st = 0
	}
	if en > len(rs) {
		en = len(rs)
	}
	if st >= en {
		return ""
	}
	return string(rs[st:en])
}
