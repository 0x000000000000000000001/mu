package Data_Int

import "strconv"

type ParseIntResult struct {
	Ok    bool
	Value int64
}

func ToStringAsImpl(radix int64, n int64) string {
	return strconv.FormatInt(n, int(radix))
}

func FromStringImpl(s string) ParseIntResult {
	v, err := strconv.ParseInt(s, 10, 64)
	if err != nil {
		return ParseIntResult{Ok: false, Value: 0}
	}
	return ParseIntResult{Ok: true, Value: v}
}

func ToNumber(n int64) float64 {
	return float64(n)
}
