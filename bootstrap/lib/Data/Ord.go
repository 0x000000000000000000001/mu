package Data_Ord

func CmpIntImpl(a int64, b int64) int64 {
	if a < b {
		return -1
	}
	if a > b {
		return 1
	}
	return 0
}

func CmpNumberImpl(a float64, b float64) int64 {
	if a < b {
		return -1
	}
	if a > b {
		return 1
	}
	return 0
}

func CmpStringImpl(a string, b string) int64 {
	if a < b {
		return -1
	}
	if a > b {
		return 1
	}
	return 0
}

func CmpCharImpl(a string, b string) int64 {
	if a < b {
		return -1
	}
	if a > b {
		return 1
	}
	return 0
}
