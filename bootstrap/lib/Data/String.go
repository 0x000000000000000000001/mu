package Data_String

import "strings"

func JoinWith(sep string, xs []string) string {
	return strings.Join(xs, sep)
}
