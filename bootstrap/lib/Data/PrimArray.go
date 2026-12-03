package Data_PrimArray

func Length[A any](xs []A) int64 {
	return int64(len(xs))
}

func UnsafeIndex[A any](xs []A, i int64) A {
	return xs[i]
}

func Snoc[A any](xs []A, x A) []A {
	out := make([]A, len(xs)+1)
	copy(out, xs)
	out[len(xs)] = x
	return out
}

func Cons[A any](x A, xs []A) []A {
	out := make([]A, len(xs)+1)
	out[0] = x
	copy(out[1:], xs)
	return out
}

func Slice[A any](start int64, end int64, xs []A) []A {
	s := int(start)
	e := int(end)
	if s < 0 {
		s = 0
	}
	if e > len(xs) {
		e = len(xs)
	}
	if s >= e {
		return []A{}
	}
	out := make([]A, e-s)
	copy(out, xs[s:e])
	return out
}

func AppendArray[A any](xs []A, ys []A) []A {
	out := make([]A, len(xs)+len(ys))
	copy(out, xs)
	copy(out[len(xs):], ys)
	return out
}
