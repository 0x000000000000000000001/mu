package Effect

import "gopurs/output/gopurs_runtime"

var effectUnit = gopurs_runtime.Value{}

func PureE(a gopurs_runtime.Value, _ gopurs_runtime.Value) gopurs_runtime.Value {
	return a
}

func BindE(a gopurs_runtime.Value, f gopurs_runtime.Value, _ gopurs_runtime.Value) gopurs_runtime.Value {
	resA := gopurs_runtime.Apply(a, effectUnit)
	return gopurs_runtime.Apply2(f, resA, effectUnit)
}
