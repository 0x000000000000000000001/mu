package Data_Show

import "strconv"

func ShowIntImpl(n int64) string {
	return strconv.FormatInt(n, 10)
}

func ShowNumberImpl(n float64) string {
	return strconv.FormatFloat(n, 'g', -1, 64)
}
