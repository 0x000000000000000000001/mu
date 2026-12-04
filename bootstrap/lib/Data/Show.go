package Data_Show

import (
	"math"
	"strconv"
	"strings"
)

func ShowIntImpl(n int64) string {
	return strconv.FormatInt(n, 10)
}

func ShowNumberImpl(n float64) string {
	if n == 0 {
		return "0.0"
	} else if math.IsNaN(n) {
		return "NaN"
	} else if math.IsInf(n, 1) {
		return "Infinity"
	} else if math.IsInf(n, -1) {
		return "-Infinity"
	}

	absN := math.Abs(n)
	if absN >= 1e21 || absN < 1e-6 {
		var buf [32]byte
		b := strconv.AppendFloat(buf[:0], n, 'e', -1, 64)
		str := string(b)
		exponent := strings.IndexByte(str, 'e')
		return str[:exponent+2] + strings.TrimLeft(str[exponent+2:], "0")
	}

	var buf [32]byte
	b := strconv.AppendFloat(buf[:0], n, 'f', -1, 64)
	hasDot := false
	for _, c := range b {
		if c == '.' {
			hasDot = true
			break
		}
	}
	if !hasDot {
		b = append(b, '.', '0')
	}
	return string(b)
}
