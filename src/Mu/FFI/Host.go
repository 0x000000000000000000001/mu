package muhost

import (
	"bufio"
	"crypto/sha256"
	"encoding/binary"
	"encoding/hex"
	"fmt"
	"gopurs/output/gopurs_runtime"
	"io/fs"
	"math"
	"os"
	"path/filepath"
	"runtime"
	"runtime/debug"
	"runtime/pprof"
	"sort"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"time"
	"unicode"
	"unsafe"
)

var cpuProfFile *os.File
var muTiming = os.Getenv("MU_TIMING") == "1"
var muT0 = time.Now()

func muLogTiming(label string, d time.Duration) {
	if muTiming {
		fmt.Fprintf(os.Stderr, "[mu-timing +%6dms] %-45s %6dms\n", time.Since(muT0).Milliseconds(), label, d.Milliseconds())
	}
}

func init() {
	if os.Getenv("GOGC") == "" && os.Getenv("GOMEMLIMIT") == "" {
		debug.SetGCPercent(-1)
		debug.SetMemoryLimit(4 << 30)
	}
	if p := os.Getenv("MU_CPUPROF"); p != "" {
		if f, err := os.Create(p); err == nil {
			if err := pprof.StartCPUProfile(f); err == nil {
				cpuProfFile = f
			} else {
				_ = f.Close()
			}
		}
	}
}

func FinishProfile() {
	if cpuProfFile != nil {
		pprof.StopCPUProfile()
		_ = cpuProfFile.Close()
		cpuProfFile = nil
	}
	if p := os.Getenv("MU_MEMPROF"); p != "" {
		if f, err := os.Create(p); err == nil {
			_ = pprof.WriteHeapProfile(f)
			_ = f.Close()
		}
	}
}

type ReadResult struct {
	Error string
	Ok    bool
	Value string
}

type ReadFileItem struct {
	Error string
	Ok    bool
	Path  string
	Value string
}

type WriteResult struct {
	Error string
	Ok    bool
}

type WriteOutputItem struct {
	Json    string
	ModName string
}

type WriteFileItem struct {
	Content string
	Path    string
}

type StatItem struct {
	Exists  bool
	MtimeNs string
	Path    string
	Size    int64
}

type NumberResult struct {
	Ok    bool
	Value float64
}

type IntResult struct {
	Ok    bool
	Value int64
}

type DagPlan struct {
	DepFlat    []int64
	DepOffsets []int64
	Order      []int64
}

func Argv() []string {
	if len(os.Args) <= 1 {
		return []string{}
	}
	return append([]string(nil), os.Args[1:]...)
}

func ReadTextFile(path string) ReadResult {
	data, err := os.ReadFile(path)
	if err != nil {
		return ReadResult{Ok: false, Value: "", Error: err.Error()}
	}
	return ReadResult{Ok: true, Value: string(data), Error: ""}
}

func ReadTextFilesPar(paths []string) []ReadFileItem {
	n := len(paths)
	if n == 0 {
		return []ReadFileItem{}
	}
	out := make([]ReadFileItem, n)
	if n <= 4 {
		for i, p := range paths {
			data, err := os.ReadFile(p)
			if err != nil {
				out[i] = ReadFileItem{Path: p, Ok: false, Error: err.Error()}
			} else {
				out[i] = ReadFileItem{Path: p, Ok: true, Value: string(data)}
			}
		}
		return out
	}
	workers := runtime.GOMAXPROCS(0) * 2
	if workers > 32 {
		workers = 32
	}
	if workers > n {
		workers = n
	}
	var next atomic.Int64
	var wg sync.WaitGroup
	wg.Add(workers)
	for w := 0; w < workers; w++ {
		go func() {
			defer wg.Done()
			for {
				i := int(next.Add(1) - 1)
				if i >= n {
					return
				}
				p := paths[i]
				data, err := os.ReadFile(p)
				if err != nil {
					out[i] = ReadFileItem{Path: p, Ok: false, Error: err.Error()}
				} else {
					out[i] = ReadFileItem{Path: p, Ok: true, Value: string(data)}
				}
			}
		}()
	}
	wg.Wait()
	return out
}

func WriteTextFile(path string, content string) WriteResult {
	if err := os.WriteFile(path, []byte(content), 0o644); err != nil {
		return WriteResult{Ok: false, Error: err.Error()}
	}
	return WriteResult{Ok: true, Error: ""}
}

func StatFilesPar(paths []string) []StatItem {
	n := len(paths)
	if n == 0 {
		return []StatItem{}
	}
	out := make([]StatItem, n)
	statOne := func(i int) {
		p := paths[i]
		info, err := os.Stat(p)
		if err != nil {
			out[i] = StatItem{Path: p, Exists: false, MtimeNs: "", Size: 0}
			return
		}
		out[i] = StatItem{
			Path:    p,
			Exists:  true,
			MtimeNs: strconv.FormatInt(info.ModTime().UnixNano(), 10),
			Size:    info.Size(),
		}
	}
	if n <= 8 {
		for i := 0; i < n; i++ {
			statOne(i)
		}
		return out
	}
	workers := runtime.GOMAXPROCS(0) * 2
	if workers > 32 {
		workers = 32
	}
	if workers > n {
		workers = n
	}
	var next atomic.Int64
	var wg sync.WaitGroup
	wg.Add(workers)
	for w := 0; w < workers; w++ {
		go func() {
			defer wg.Done()
			for {
				i := int(next.Add(1) - 1)
				if i >= n {
					return
				}
				statOne(i)
			}
		}()
	}
	wg.Wait()
	return out
}

func WriteFilesPar(items []WriteFileItem) WriteResult {
	t0 := time.Now()
	defer func() { muLogTiming(fmt.Sprintf("WriteFilesPar(%d)", len(items)), time.Since(t0)) }()
	n := len(items)
	if n == 0 {
		return WriteResult{Ok: true, Error: ""}
	}
	// Pre-create unique parent directories sequentially (fast, avoids mkdir races)
	dirs := make(map[string]struct{}, 8)
	for _, it := range items {
		d := filepath.Dir(it.Path)
		if _, ok := dirs[d]; !ok {
			dirs[d] = struct{}{}
			if err := os.MkdirAll(d, 0o755); err != nil {
				return WriteResult{Ok: false, Error: "mu: failed to create " + d + ": " + err.Error()}
			}
		}
	}
	if n <= 4 {
		for _, it := range items {
			if err := os.WriteFile(it.Path, []byte(it.Content), 0o644); err != nil {
				return WriteResult{Ok: false, Error: "mu: failed to write " + it.Path + ": " + err.Error()}
			}
		}
		return WriteResult{Ok: true, Error: ""}
	}
	errs := make([]string, n)
	workers := runtime.GOMAXPROCS(0) * 2
	if workers > 32 {
		workers = 32
	}
	if workers > n {
		workers = n
	}
	var next atomic.Int64
	var wg sync.WaitGroup
	wg.Add(workers)
	for w := 0; w < workers; w++ {
		go func() {
			defer wg.Done()
			for {
				i := int(next.Add(1) - 1)
				if i >= n {
					return
				}
				it := items[i]
				if err := os.WriteFile(it.Path, []byte(it.Content), 0o644); err != nil {
					errs[i] = "mu: failed to write " + it.Path + ": " + err.Error()
				}
			}
		}()
	}
	wg.Wait()
	for i := 0; i < n; i++ {
		if errs[i] != "" {
			return WriteResult{Ok: false, Error: errs[i]}
		}
	}
	return WriteResult{Ok: true, Error: ""}
}

func WriteOutputsPar(outputDir string, quiet bool, items []WriteOutputItem) WriteResult {
	n := len(items)
	if n == 0 {
		return WriteResult{Ok: true, Error: ""}
	}
	if err := os.MkdirAll(outputDir, 0o755); err != nil {
		return WriteResult{Ok: false, Error: "mu: failed to create " + outputDir + ": " + err.Error()}
	}
	errs := make([]string, n)
	workers := runtime.GOMAXPROCS(0) * 2
	if workers > 32 {
		workers = 32
	}
	if workers > n {
		workers = n
	}
	var next atomic.Int64
	var wg sync.WaitGroup
	wg.Add(workers)
	for w := 0; w < workers; w++ {
		go func() {
			defer wg.Done()
			for {
				i := int(next.Add(1) - 1)
				if i >= n {
					return
				}
				it := items[i]
				modDir := outputDir + "/" + it.ModName
				if err := os.MkdirAll(modDir, 0o755); err != nil {
					errs[i] = "mu: failed to create " + modDir + ": " + err.Error()
					continue
				}
				outPath := modDir + "/corefn.json"
				if err := os.WriteFile(outPath, []byte(it.Json), 0o644); err != nil {
					errs[i] = "mu: failed to write " + outPath + ": " + err.Error()
				}
			}
		}()
	}
	wg.Wait()
	for i := 0; i < n; i++ {
		if errs[i] != "" {
			return WriteResult{Ok: false, Error: errs[i]}
		}
	}
	if quiet {
		bw := bufio.NewWriter(os.Stderr)
		for i, it := range items {
			fmt.Fprintf(bw, "[%d of %d] Compiling %s\n", i+1, n, it.ModName)
		}
		_ = bw.Flush()
	} else {
		bw := bufio.NewWriter(os.Stdout)
		for _, it := range items {
			fmt.Fprintf(bw, "mu: compiled %s -> %s/%s/corefn.json\n", it.ModName, outputDir, it.ModName)
		}
		_ = bw.Flush()
	}
	return WriteResult{Ok: true, Error: ""}
}

func MkdirAll(path string) WriteResult {
	if err := os.MkdirAll(path, 0o755); err != nil {
		return WriteResult{Ok: false, Error: err.Error()}
	}
	return WriteResult{Ok: true, Error: ""}
}

func FileExists(path string) bool {
	_, err := os.Stat(path)
	return err == nil
}

func PrintLine(message string) {
	fmt.Println(message)
}

func PrintErrLine(message string) {
	fmt.Fprintln(os.Stderr, message)
}

func PrintErrText(message string) {
	if len(message) > 0 {
		_, _ = os.Stderr.WriteString(message)
	}
}

func ExitCode(code int64) {
	FinishProfile()
	os.Exit(int(code))
}

func ParseNumberImpl(s string) NumberResult {
	v, err := strconv.ParseFloat(s, 64)
	if err != nil || math.IsNaN(v) || math.IsInf(v, 0) {
		return NumberResult{Ok: false, Value: 0}
	}
	return NumberResult{Ok: true, Value: v}
}

func ParseHexIntImpl(s string) IntResult {
	v, err := strconv.ParseInt(s, 16, 64)
	if err != nil {
		return IntResult{Ok: false, Value: 0}
	}
	return IntResult{Ok: true, Value: v}
}

func CharFromCode(code int64) string {
	return string(rune(code))
}

func EscapeJsonString(s string) string {
	needsEscape := false
	for i := 0; i < len(s); i++ {
		c := s[i]
		if c < 0x20 || c == '"' || c == '\\' {
			needsEscape = true
			break
		}
	}
	if !needsEscape {
		return s
	}
	var b strings.Builder
	b.Grow(len(s) + 8)
	const hexChars = "0123456789abcdef"
	for i := 0; i < len(s); i++ {
		c := s[i]
		switch c {
		case '"':
			b.WriteString(`\"`)
		case '\\':
			b.WriteString(`\\`)
		case '\n':
			b.WriteString(`\n`)
		case '\r':
			b.WriteString(`\r`)
		case '\t':
			b.WriteString(`\t`)
		default:
			if c < 0x20 {
				b.WriteString(`\u00`)
				b.WriteByte(hexChars[c>>4])
				b.WriteByte(hexChars[c&0x0f])
			} else {
				b.WriteByte(c)
			}
		}
	}
	return b.String()
}

func JoinStrings(sep string, xs []string) string {
	return strings.Join(xs, sep)
}

type LineBuf struct {
	lines []string
}

func MkLineBuf(s string) *LineBuf {
	return &LineBuf{lines: strings.Split(s, "\n")}
}

func LineBufLen(b *LineBuf) int64 {
	if b == nil {
		return 0
	}
	return int64(len(b.lines))
}

func LineBufAt(idx int64, b *LineBuf) string {
	if b == nil || idx < 0 || int(idx) >= len(b.lines) {
		return ""
	}
	return b.lines[idx]
}

func SplitLines(s string) []string {
	return strings.Split(s, "\n")
}

func EscapeLine(s string) string {
	needs := false
	for i := 0; i < len(s); i++ {
		c := s[i]
		if c == '\\' || c == '\n' || c == '\r' {
			needs = true
			break
		}
	}
	if !needs {
		return s
	}
	var b strings.Builder
	b.Grow(len(s) + 8)
	for i := 0; i < len(s); i++ {
		switch s[i] {
		case '\\':
			b.WriteString(`\\`)
		case '\n':
			b.WriteString(`\n`)
		case '\r':
			b.WriteString(`\r`)
		default:
			b.WriteByte(s[i])
		}
	}
	return b.String()
}

func UnescapeLine(s string) string {
	if strings.IndexByte(s, '\\') < 0 {
		return s
	}
	var b strings.Builder
	b.Grow(len(s))
	for i := 0; i < len(s); i++ {
		if s[i] == '\\' && i+1 < len(s) {
			i++
			switch s[i] {
			case 'n':
				b.WriteByte('\n')
			case 'r':
				b.WriteByte('\r')
			case '\\':
				b.WriteByte('\\')
			default:
				b.WriteByte('\\')
				b.WriteByte(s[i])
			}
		} else {
			b.WriteByte(s[i])
		}
	}
	return b.String()
}

var (
	packCacheMu    sync.Mutex
	packCachePath  string
	packCacheBytes []byte
	packCacheIndex map[string][2]int
)

func loadPackLocked(packPath string) {
	if packCachePath == packPath && packCacheIndex != nil {
		return
	}
	data, err := os.ReadFile(packPath)
	if err != nil {
		packCachePath = packPath
		packCacheBytes = nil
		packCacheIndex = map[string][2]int{}
		return
	}
	idx := make(map[string][2]int, 512)
	pos := 0
	n := len(data)
	for pos+8 <= n {
		kLen := int(binary.BigEndian.Uint32(data[pos : pos+4]))
		vLen := int(binary.BigEndian.Uint32(data[pos+4 : pos+8]))
		pos += 8
		if kLen < 0 || vLen < 0 || pos+kLen+vLen > n {
			break
		}
		k := string(data[pos : pos+kLen])
		vStart := pos + kLen
		vEnd := vStart + vLen
		idx[k] = [2]int{vStart, vEnd}
		pos = vEnd
	}
	packCachePath = packPath
	packCacheBytes = data
	packCacheIndex = idx
}

func PackExistingKeys(packPath string) []string {
	packCacheMu.Lock()
	defer packCacheMu.Unlock()
	loadPackLocked(packPath)
	out := make([]string, 0, len(packCacheIndex))
	for k := range packCacheIndex {
		out = append(out, k)
	}
	return out
}

func ReadPackEntries(packPath string, keys []string) []ReadFileItem {
	packCacheMu.Lock()
	defer packCacheMu.Unlock()
	loadPackLocked(packPath)
	out := make([]ReadFileItem, len(keys))
	for i, k := range keys {
		span, ok := packCacheIndex[k]
		if !ok {
			out[i] = ReadFileItem{Path: k, Ok: false, Error: "missing pack entry: " + k}
		} else {
			out[i] = ReadFileItem{Path: k, Ok: true, Value: string(packCacheBytes[span[0]:span[1]])}
		}
	}
	return out
}

func WritePackEntries(packPath string, reset bool, items []WriteFileItem) WriteResult {
	t0 := time.Now()
	defer func() { muLogTiming(fmt.Sprintf("WritePackEntries(%d)", len(items)), time.Since(t0)) }()
	packCacheMu.Lock()
	defer packCacheMu.Unlock()
	packCachePath = ""
	packCacheBytes = nil
	packCacheIndex = nil
	if len(items) == 0 && !reset {
		return WriteResult{Ok: true, Error: ""}
	}
	dir := filepath.Dir(packPath)
	if err := os.MkdirAll(dir, 0o755); err != nil {
		return WriteResult{Ok: false, Error: "mu: failed to create " + dir + ": " + err.Error()}
	}
	total := 0
	for _, it := range items {
		total += 8 + len(it.Path) + len(it.Content)
	}
	buf := make([]byte, total)
	pos := 0
	for _, it := range items {
		binary.BigEndian.PutUint32(buf[pos:pos+4], uint32(len(it.Path)))
		binary.BigEndian.PutUint32(buf[pos+4:pos+8], uint32(len(it.Content)))
		pos += 8
		copy(buf[pos:], it.Path)
		pos += len(it.Path)
		copy(buf[pos:], it.Content)
		pos += len(it.Content)
	}
	if reset {
		if err := os.WriteFile(packPath, buf, 0o644); err != nil {
			return WriteResult{Ok: false, Error: "mu: failed to write " + packPath + ": " + err.Error()}
		}
		return WriteResult{Ok: true, Error: ""}
	}
	f, err := os.OpenFile(packPath, os.O_CREATE|os.O_WRONLY|os.O_APPEND, 0o644)
	if err != nil {
		return WriteResult{Ok: false, Error: "mu: failed to open " + packPath + ": " + err.Error()}
	}
	_, werr := f.Write(buf)
	cerr := f.Close()
	if werr != nil {
		return WriteResult{Ok: false, Error: "mu: failed to append " + packPath + ": " + werr.Error()}
	}
	if cerr != nil {
		return WriteResult{Ok: false, Error: "mu: failed to close " + packPath + ": " + cerr.Error()}
	}
	return WriteResult{Ok: true, Error: ""}
}

func Sha256Hex(s string) string {
	sum := sha256.Sum256([]byte(s))
	return hex.EncodeToString(sum[:])
}

func StringToCodePoints(s string) []int64 {
	isASCII := true
	for i := 0; i < len(s); i++ {
		if s[i] >= 0x80 {
			isASCII = false
			break
		}
	}
	if isASCII {
		out := make([]int64, len(s))
		for i := 0; i < len(s); i++ {
			out[i] = int64(s[i])
		}
		return out
	}
	out := make([]int64, 0, len(s))
	for _, r := range s {
		out = append(out, int64(r))
	}
	return out
}

func CodePointAt(idx int64, cps []int64) int64 {
	if idx < 0 || int(idx) >= len(cps) {
		return -1
	}
	return cps[idx]
}

func SliceCodePoints(start int64, end int64, cps []int64) string {
	n := int64(len(cps))
	if start < 0 {
		start = 0
	}
	if end > n {
		end = n
	}
	if start >= end {
		return ""
	}
	sub := cps[start:end]
	isASCII := true
	for _, cp := range sub {
		if cp >= 0x80 || cp < 0 {
			isASCII = false
			break
		}
	}
	if isASCII {
		buf := make([]byte, len(sub))
		for i, cp := range sub {
			buf[i] = byte(cp)
		}
		return string(buf)
	}
	var b strings.Builder
	b.Grow(len(sub) * 2)
	for _, cp := range sub {
		b.WriteRune(rune(cp))
	}
	return b.String()
}

func CodePointsToString(cps []int64) string {
	return SliceCodePoints(0, int64(len(cps)), cps)
}

type NativeCodePoints struct {
	src     string
	isASCII bool
	runes   []rune
}

func NewNativeCodePoints(s string) *NativeCodePoints {
	isASCII := true
	for i := 0; i < len(s); i++ {
		if s[i] >= 0x80 {
			isASCII = false
			break
		}
	}
	if isASCII {
		return &NativeCodePoints{src: s, isASCII: true}
	}
	return &NativeCodePoints{src: s, isASCII: false, runes: []rune(s)}
}

func NativeCodePointsArray(ncp *NativeCodePoints) []int64 {
	if ncp.isASCII {
		s := ncp.src
		out := make([]int64, len(s))
		for i := 0; i < len(s); i++ {
			out[i] = int64(s[i])
		}
		return out
	}
	rs := ncp.runes
	out := make([]int64, len(rs))
	for i, r := range rs {
		out[i] = int64(r)
	}
	return out
}

func NativeCodePointsSlice(ncp *NativeCodePoints, start int64, end int64) string {
	if ncp.isASCII {
		n := int64(len(ncp.src))
		if start < 0 {
			start = 0
		}
		if end > n {
			end = n
		}
		if start >= end {
			return ""
		}
		return strings.Clone(ncp.src[start:end])
	}
	n := int64(len(ncp.runes))
	if start < 0 {
		start = 0
	}
	if end > n {
		end = n
	}
	if start >= end {
		return ""
	}
	return string(ncp.runes[start:end])
}

func IsUnicodeLower(cp int64) bool {
	r := rune(cp)
	return unicode.IsLower(r) || unicode.Is(unicode.Lm, r) || unicode.Is(unicode.Lo, r)
}

func IsUnicodeUpper(cp int64) bool {
	r := rune(cp)
	return unicode.IsUpper(r) || unicode.IsTitle(r)
}

func IsUnicodeOp(cp int64) bool {
	r := rune(cp)
	return unicode.IsSymbol(r) || unicode.IsPunct(r)
}

func ParMap(f gopurs_runtime.Value, xsVal gopurs_runtime.Value) gopurs_runtime.Value {
	t0 := time.Now()
	defer func() { muLogTiming(fmt.Sprintf("ParMap(%d)", gopurs_runtime.ArrayLength(xsVal)), time.Since(t0)) }()
	n := gopurs_runtime.ArrayLength(xsVal)
	if n == 0 {
		return gopurs_runtime.Array(nil)
	}
	if n == 1 {
		return gopurs_runtime.Array([]gopurs_runtime.Value{
			gopurs_runtime.Apply(f, gopurs_runtime.ArrayAccess(xsVal, 0)),
		})
	}
	workers := runtime.GOMAXPROCS(0)
	if workers > n {
		workers = n
	}
	out := make([]gopurs_runtime.Value, n)
	var next atomic.Int64
	var wg sync.WaitGroup
	wg.Add(workers)
	for w := 0; w < workers; w++ {
		go func() {
			defer wg.Done()
			for {
				i := int(next.Add(1) - 1)
				if i >= n {
					return
				}
				out[i] = gopurs_runtime.Apply(f, gopurs_runtime.ArrayAccess(xsVal, i))
			}
		}()
	}
	wg.Wait()
	return gopurs_runtime.Array(out)
}

// TopoSort performs O(V + E) deterministic Kahn topological sort over module names and CSR dependency names.
// Returns an array of length N containing node indices in topological order, or []int64{-1} if a cycle exists.
func TopoSort(names []string, depOffsets []int64, depFlat []string) []int64 {
	t0 := time.Now()
	n := len(names)
	if n == 0 {
		return []int64{}
	}
	nameToIdx := make(map[string]int, n)
	for i, name := range names {
		nameToIdx[name] = i
	}
	indegree := make([]int32, n)
	revCount := make([]int32, n)
	// First pass: count unique local edges per node (using a stamp array for O(1) dedup)
	seen := make([]int32, n)
	localEdgeCap := len(depFlat)
	localDeps := make([]int32, 0, localEdgeCap)
	localOffs := make([]int32, n+1)
	for i := 0; i < n; i++ {
		stamp := int32(i + 1)
		seen[i] = stamp // ignore self-edge if any
		start := int(depOffsets[i])
		end := int(depOffsets[i+1])
		for k := start; k < end; k++ {
			if dIdx, ok := nameToIdx[depFlat[k]]; ok && seen[dIdx] != stamp {
				seen[dIdx] = stamp
				localDeps = append(localDeps, int32(dIdx))
				indegree[i]++
				revCount[dIdx]++
			}
		}
		localOffs[i+1] = int32(len(localDeps))
	}
	revOffs := make([]int32, n+1)
	for i := 0; i < n; i++ {
		revOffs[i+1] = revOffs[i] + revCount[i]
	}
	revFlat := make([]int32, revOffs[n])
	cursor := make([]int32, n)
	copy(cursor, revOffs[:n])
	for i := 0; i < n; i++ {
		for k := localOffs[i]; k < localOffs[i+1]; k++ {
			d := localDeps[k]
			revFlat[cursor[d]] = int32(i)
			cursor[d]++
		}
	}
	// Deterministic min-heap ordered by node name so output order is independent of input order.
	ready := make([]int, 0, n)
	heapPush := func(idx int) {
		ready = append(ready, idx)
		i := len(ready) - 1
		for i > 0 {
			p := (i - 1) >> 1
			if names[ready[p]] <= names[ready[i]] {
				break
			}
			ready[p], ready[i] = ready[i], ready[p]
			i = p
		}
	}
	heapPop := func() int {
		top := ready[0]
		last := ready[len(ready)-1]
		ready = ready[:len(ready)-1]
		if len(ready) > 0 {
			ready[0] = last
			i := 0
			sz := len(ready)
			for {
				l := 2*i + 1
				if l >= sz {
					break
				}
				best := l
				r := l + 1
				if r < sz && names[ready[r]] < names[ready[l]] {
					best = r
				}
				if names[ready[i]] <= names[ready[best]] {
					break
				}
				ready[i], ready[best] = ready[best], ready[i]
				i = best
			}
		}
		return top
	}
	for i := 0; i < n; i++ {
		if indegree[i] == 0 {
			heapPush(i)
		}
	}
	order := make([]int64, 0, n)
	for len(ready) > 0 {
		u := heapPop()
		order = append(order, int64(u))
		for k := revOffs[u]; k < revOffs[u+1]; k++ {
			v := int(revFlat[k])
			indegree[v]--
			if indegree[v] == 0 {
				heapPush(v)
			}
		}
	}
	muLogTiming(fmt.Sprintf("TopoSort(%d)", n), time.Since(t0))
	if len(order) < n {
		return []int64{-1}
	}
	return order
}

func expandOneGlob(pat string) []string {
	if !strings.ContainsAny(pat, "*?[") {
		return []string{pat}
	}
	if idx := strings.Index(pat, "**"); idx >= 0 {
		prefix := strings.TrimSuffix(pat[:idx], "/")
		if prefix == "" {
			prefix = "."
		}
		suffix := strings.TrimPrefix(pat[idx+2:], "/")
		walkRoot := prefix
		if fi, lerr := os.Lstat(prefix); lerr == nil && (fi.Mode()&os.ModeSymlink) != 0 {
			if resolved, rerr := filepath.EvalSymlinks(prefix); rerr == nil {
				walkRoot = resolved
			}
		}
		hasSlash := strings.Contains(suffix, "/")
		extSuffix := ""
		if !hasSlash && strings.HasPrefix(suffix, "*.") && !strings.ContainsAny(suffix[2:], "*?[") {
			extSuffix = suffix[1:]
		}
		var matched []string
		_ = filepath.WalkDir(walkRoot, func(path string, d fs.DirEntry, err error) error {
			if err != nil || d.IsDir() {
				return nil
			}
			relPath := path
			if walkRoot != prefix {
				if rel, rerr := filepath.Rel(walkRoot, path); rerr == nil {
					relPath = filepath.Join(prefix, rel)
				}
			}
			if suffix == "" {
				matched = append(matched, relPath)
				return nil
			}
			if extSuffix != "" {
				if strings.HasSuffix(d.Name(), extSuffix) {
					matched = append(matched, relPath)
				}
				return nil
			}
			target := d.Name()
			if hasSlash {
				if rel, rerr := filepath.Rel(prefix, relPath); rerr == nil {
					target = filepath.ToSlash(rel)
				}
			}
			if ok, _ := filepath.Match(suffix, target); ok {
				matched = append(matched, relPath)
			}
			return nil
		})
		sort.Strings(matched)
		return matched
	}
	if matches, err := filepath.Glob(pat); err == nil {
		sort.Strings(matches)
		return matches
	}
	return nil
}

func ExpandGlobs(patterns []string) []string {
	n := len(patterns)
	if n == 0 {
		return []string{}
	}
	perPat := make([][]string, n)
	if n <= 2 {
		for i, pat := range patterns {
			perPat[i] = expandOneGlob(pat)
		}
	} else {
		workers := runtime.GOMAXPROCS(0) * 2
		if workers > 16 {
			workers = 16
		}
		if workers > n {
			workers = n
		}
		var next atomic.Int64
		var wg sync.WaitGroup
		wg.Add(workers)
		for w := 0; w < workers; w++ {
			go func() {
				defer wg.Done()
				for {
					i := int(next.Add(1) - 1)
					if i >= n {
						return
					}
					perPat[i] = expandOneGlob(patterns[i])
				}
			}()
		}
		wg.Wait()
	}
	total := 0
	for _, ms := range perPat {
		total += len(ms)
	}
	seen := make(map[string]struct{}, total)
	out := make([]string, 0, total)
	for _, ms := range perPat {
		for _, m := range ms {
			if _, ok := seen[m]; !ok {
				seen[m] = struct{}{}
				out = append(out, m)
			}
		}
	}
	return out
}

func JoinInts(sep string, xs []int64) string {
	n := len(xs)
	if n == 0 {
		return ""
	}
	var sb strings.Builder
	sb.Grow(n * 4)
	sb.WriteString(strconv.FormatInt(xs[0], 10))
	for i := 1; i < n; i++ {
		sb.WriteString(sep)
		sb.WriteString(strconv.FormatInt(xs[i], 10))
	}
	return sb.String()
}

type TypeTableBuf struct {
	byJson  map[string]int64
	byPtr   map[unsafe.Pointer]int64
	items   []string
	scratch []byte
}

func NewTypeTable(capHint int64) *TypeTableBuf {
	if capHint < 16 {
		capHint = 16
	}
	return &TypeTableBuf{
		byJson:  make(map[string]int64, capHint),
		byPtr:   make(map[unsafe.Pointer]int64, capHint),
		items:   make([]string, 0, capHint),
		scratch: make([]byte, 0, 256),
	}
}

func appendJsonStrBytes(dst []byte, s string) []byte {
	dst = append(dst, '"')
	needsEscape := false
	for i := 0; i < len(s); i++ {
		c := s[i]
		if c < 0x20 || c == '"' || c == '\\' {
			needsEscape = true
			break
		}
	}
	if !needsEscape {
		dst = append(dst, s...)
		return append(dst, '"')
	}
	const hexChars = "0123456789abcdef"
	for i := 0; i < len(s); i++ {
		c := s[i]
		switch c {
		case '"':
			dst = append(dst, '\\', '"')
		case '\\':
			dst = append(dst, '\\', '\\')
		case '\n':
			dst = append(dst, '\\', 'n')
		case '\r':
			dst = append(dst, '\\', 'r')
		case '\t':
			dst = append(dst, '\\', 't')
		default:
			if c < 0x20 {
				dst = append(dst, '\\', 'u', '0', '0', hexChars[c>>4], hexChars[c&0x0f])
			} else {
				dst = append(dst, c)
			}
		}
	}
	return append(dst, '"')
}

func appendJsonStrArrBytes(dst []byte, xs []string) []byte {
	dst = append(dst, '[')
	for i, s := range xs {
		if i > 0 {
			dst = append(dst, ',')
		}
		dst = appendJsonStrBytes(dst, s)
	}
	return append(dst, ']')
}

func appendJsonIntArrBytes(dst []byte, xs []int64) []byte {
	dst = append(dst, '[')
	for i, n := range xs {
		if i > 0 {
			dst = append(dst, ',')
		}
		dst = strconv.AppendInt(dst, n, 10)
	}
	return append(dst, ']')
}

func ttInternScratch(tb *TypeTableBuf, v gopurs_runtime.Value) int64 {
	// Go compiler optimizes map lookup by string([]byte) with zero heap allocation on hit!
	id, ok := tb.byJson[string(tb.scratch)]
	if !ok {
		s := string(tb.scratch)
		id = int64(len(tb.items))
		tb.byJson[s] = id
		tb.items = append(tb.items, s)
	}
	if v.UnsafePtr != nil {
		tb.byPtr[v.UnsafePtr] = id
	}
	return id
}

func TtLookupPtr(tb *TypeTableBuf, v gopurs_runtime.Value) int64 {
	if v.UnsafePtr == nil {
		return -1
	}
	if id, ok := tb.byPtr[v.UnsafePtr]; ok {
		return id
	}
	return -1
}

func TtIntern(tb *TypeTableBuf, v gopurs_runtime.Value, json string) int64 {
	id, ok := tb.byJson[json]
	if !ok {
		id = int64(len(tb.items))
		tb.byJson[json] = id
		tb.items = append(tb.items, json)
	}
	if v.UnsafePtr != nil {
		tb.byPtr[v.UnsafePtr] = id
	}
	return id
}

func TtInternNamed(tb *TypeTableBuf, v gopurs_runtime.Value, prefix string, s string) int64 {
	b := tb.scratch[:0]
	b = append(b, prefix...)
	b = appendJsonStrBytes(b, s)
	b = append(b, '}')
	tb.scratch = b
	return ttInternScratch(tb, v)
}

func TtInternUnary(tb *TypeTableBuf, v gopurs_runtime.Value, prefix string, id int64) int64 {
	b := tb.scratch[:0]
	b = append(b, prefix...)
	b = strconv.AppendInt(b, id, 10)
	b = append(b, '}')
	tb.scratch = b
	return ttInternScratch(tb, v)
}

func TtInternAdt(tb *TypeTableBuf, v gopurs_runtime.Value, fqn []string, args []int64) int64 {
	b := tb.scratch[:0]
	b = append(b, `{"type":"Adt","fqn":`...)
	b = appendJsonStrArrBytes(b, fqn)
	b = append(b, `,"args":`...)
	b = appendJsonIntArrBytes(b, args)
	b = append(b, '}')
	tb.scratch = b
	return ttInternScratch(tb, v)
}

func TtInternTypeApp(tb *TypeTableBuf, v gopurs_runtime.Value, cid int64, args []int64) int64 {
	b := tb.scratch[:0]
	b = append(b, `{"type":"TypeApp","constructor":`...)
	b = strconv.AppendInt(b, cid, 10)
	b = append(b, `,"args":`...)
	b = appendJsonIntArrBytes(b, args)
	b = append(b, '}')
	tb.scratch = b
	return ttInternScratch(tb, v)
}

func TtInternFunc(tb *TypeTableBuf, v gopurs_runtime.Value, args []int64, retId int64) int64 {
	b := tb.scratch[:0]
	b = append(b, `{"type":"Func","args":`...)
	b = appendJsonIntArrBytes(b, args)
	b = append(b, `,"ret":`...)
	b = strconv.AppendInt(b, retId, 10)
	b = append(b, '}')
	tb.scratch = b
	return ttInternScratch(tb, v)
}

func TtInternRow(tb *TypeTableBuf, v gopurs_runtime.Value, labels []string, typeIds []int64, tailId int64) int64 {
	b := tb.scratch[:0]
	b = append(b, `{"type":"Row","fields":[`...)
	n := len(labels)
	if len(typeIds) < n {
		n = len(typeIds)
	}
	for i := 0; i < n; i++ {
		if i > 0 {
			b = append(b, ',')
		}
		b = append(b, `{"label":`...)
		b = appendJsonStrBytes(b, labels[i])
		b = append(b, `,"type":`...)
		b = strconv.AppendInt(b, typeIds[i], 10)
		b = append(b, '}')
	}
	b = append(b, `],"tail":`...)
	if tailId < 0 {
		b = append(b, "null"...)
	} else {
		b = strconv.AppendInt(b, tailId, 10)
	}
	b = append(b, '}')
	tb.scratch = b
	return ttInternScratch(tb, v)
}

func TtInternForAll(tb *TypeTableBuf, v gopurs_runtime.Value, vars []string, bodyId int64) int64 {
	b := tb.scratch[:0]
	b = append(b, `{"type":"ForAll","vars":`...)
	b = appendJsonStrArrBytes(b, vars)
	b = append(b, `,"body":`...)
	b = strconv.AppendInt(b, bodyId, 10)
	b = append(b, '}')
	tb.scratch = b
	return ttInternScratch(tb, v)
}

func TtFormatConstraint(fqn []string, args []int64) string {
	b := make([]byte, 0, 64)
	b = append(b, `{"fqn":`...)
	b = appendJsonStrArrBytes(b, fqn)
	b = append(b, `,"args":`...)
	b = appendJsonIntArrBytes(b, args)
	b = append(b, '}')
	return string(b)
}

func TtInternConstrained(tb *TypeTableBuf, v gopurs_runtime.Value, cs []string, bodyId int64) int64 {
	b := tb.scratch[:0]
	b = append(b, `{"type":"ConstrainedType","constraints":[`...)
	for i, c := range cs {
		if i > 0 {
			b = append(b, ',')
		}
		b = append(b, c...)
	}
	b = append(b, `],"body":`...)
	b = strconv.AppendInt(b, bodyId, 10)
	b = append(b, '}')
	tb.scratch = b
	return ttInternScratch(tb, v)
}

func TtSeq(tb *TypeTableBuf, _ int64) *TypeTableBuf {
	return tb
}

func TtEntriesJson(tb *TypeTableBuf) string {
	if len(tb.items) == 0 {
		return "[]"
	}
	var sb strings.Builder
	total := 2 + len(tb.items) - 1
	for _, s := range tb.items {
		total += len(s)
	}
	sb.Grow(total)
	sb.WriteByte('[')
	for i, s := range tb.items {
		if i > 0 {
			sb.WriteByte(',')
		}
		sb.WriteString(s)
	}
	sb.WriteByte(']')
	return sb.String()
}

type ptrMemoEntry struct {
	k unsafe.Pointer
	v gopurs_runtime.Value
}

type PtrMemo struct {
	byPtr map[unsafe.Pointer]gopurs_runtime.Value
	n     int
	small [4]ptrMemoEntry
}

func NewPtrMemo(_ int64) *PtrMemo {
	return &PtrMemo{}
}

func PtrMemoApply(m *PtrMemo, f gopurs_runtime.Value, v gopurs_runtime.Value) gopurs_runtime.Value {
	if v.UnsafePtr == nil {
		return gopurs_runtime.Apply(f, v)
	}
	p := v.UnsafePtr
	if m.byPtr != nil {
		if cached, ok := m.byPtr[p]; ok {
			return cached
		}
		res := gopurs_runtime.Apply(f, v)
		m.byPtr[p] = res
		return res
	}
	for i := 0; i < m.n; i++ {
		if m.small[i].k == p {
			return m.small[i].v
		}
	}
	res := gopurs_runtime.Apply(f, v)
	if m.byPtr != nil {
		m.byPtr[p] = res
		return res
	}
	for i := 0; i < m.n; i++ {
		if m.small[i].k == p {
			m.small[i].v = res
			return res
		}
	}
	if m.n < len(m.small) {
		m.small[m.n] = ptrMemoEntry{k: p, v: res}
		m.n++
		return res
	}
	mp := make(map[unsafe.Pointer]gopurs_runtime.Value, 8)
	for i := 0; i < m.n; i++ {
		mp[m.small[i].k] = m.small[i].v
	}
	mp[p] = res
	m.byPtr = mp
	return res
}

type StrInterner struct {
	byStr map[string]string
}

func NewStrInterner(capHint int64) *StrInterner {
	c := int(capHint)
	if c < 16 {
		c = 16
	}
	return &StrInterner{byStr: make(map[string]string, c)}
}

func StrIntern(m *StrInterner, s string) string {
	if id, ok := m.byStr[s]; ok {
		return id
	}
	id := "#" + strconv.Itoa(len(m.byStr))
	m.byStr[s] = id
	return id
}

type StrBuf struct {
	sb    strings.Builder
	lines int
}

func NewStrBuf(capHint int64) *StrBuf {
	b := &StrBuf{}
	if capHint > 0 {
		b.sb.Grow(int(capHint))
	}
	return b
}

func SbWriteLine(b *StrBuf, s string) *StrBuf {
	if b.lines > 0 {
		b.sb.WriteByte('\n')
	}
	b.sb.WriteString(s)
	b.lines++
	return b
}

func SbWriteEscapedLine(b *StrBuf, s string) *StrBuf {
	if b.lines > 0 {
		b.sb.WriteByte('\n')
	}
	b.lines++
	needsEscape := false
	for i := 0; i < len(s); i++ {
		c := s[i]
		if c == '\\' || c == '\n' || c == '\r' || c == '\t' {
			needsEscape = true
			break
		}
	}
	if !needsEscape {
		b.sb.WriteString(s)
		return b
	}
	for i := 0; i < len(s); i++ {
		switch s[i] {
		case '\\':
			b.sb.WriteString(`\\`)
		case '\n':
			b.sb.WriteString(`\n`)
		case '\r':
			b.sb.WriteString(`\r`)
		case '\t':
			b.sb.WriteString(`\t`)
		default:
			b.sb.WriteByte(s[i])
		}
	}
	return b
}

func SbWriteIntLine(b *StrBuf, n int64) *StrBuf {
	if b.lines > 0 {
		b.sb.WriteByte('\n')
	}
	var tmp [24]byte
	b.sb.Write(strconv.AppendInt(tmp[:0], n, 10))
	b.lines++
	return b
}

func SbWrite(b *StrBuf, s string) *StrBuf {
	b.sb.WriteString(s)
	return b
}

func SbWriteInt(b *StrBuf, n int64) *StrBuf {
	var tmp [24]byte
	b.sb.Write(strconv.AppendInt(tmp[:0], n, 10))
	return b
}

func writeJsonStrToBuilder(sb *strings.Builder, s string) {
	sb.WriteByte('"')
	needsEscape := false
	for i := 0; i < len(s); i++ {
		c := s[i]
		if c < 0x20 || c == '"' || c == '\\' {
			needsEscape = true
			break
		}
	}
	if !needsEscape {
		sb.WriteString(s)
		sb.WriteByte('"')
		return
	}
	const hexChars = "0123456789abcdef"
	for i := 0; i < len(s); i++ {
		c := s[i]
		switch c {
		case '"':
			sb.WriteString(`\"`)
		case '\\':
			sb.WriteString(`\\`)
		case '\n':
			sb.WriteString(`\n`)
		case '\r':
			sb.WriteString(`\r`)
		case '\t':
			sb.WriteString(`\t`)
		default:
			if c < 0x20 {
				sb.WriteString(`\u00`)
				sb.WriteByte(hexChars[c>>4])
				sb.WriteByte(hexChars[c&0x0f])
			} else {
				sb.WriteByte(c)
			}
		}
	}
	sb.WriteByte('"')
}

func SbWriteJsonStr(b *StrBuf, s string) *StrBuf {
	writeJsonStrToBuilder(&b.sb, s)
	return b
}

func SbWriteJsonStrArray(b *StrBuf, xs []string) *StrBuf {
	b.sb.WriteByte('[')
	for i, s := range xs {
		if i > 0 {
			b.sb.WriteByte(',')
		}
		writeJsonStrToBuilder(&b.sb, s)
	}
	b.sb.WriteByte(']')
	return b
}

func SbWriteJsonIntArray(b *StrBuf, xs []int64) *StrBuf {
	b.sb.WriteByte('[')
	var tmp [24]byte
	for i, n := range xs {
		if i > 0 {
			b.sb.WriteByte(',')
		}
		b.sb.Write(strconv.AppendInt(tmp[:0], n, 10))
	}
	b.sb.WriteByte(']')
	return b
}

func SbWriteTypeTable(b *StrBuf, tb *TypeTableBuf) *StrBuf {
	b.sb.WriteByte('[')
	for i, s := range tb.items {
		if i > 0 {
			b.sb.WriteByte(',')
		}
		b.sb.WriteString(s)
	}
	b.sb.WriteByte(']')
	return b
}

func SbReset(b *StrBuf) *StrBuf {
	b.sb.Reset()
	b.lines = 0
	return b
}

func SbFinish(b *StrBuf) string {
	return b.sb.String()
}

type ArrBuf struct {
	items []gopurs_runtime.Value
}

func NewArrBuf(capHint int64) *ArrBuf {
	c := int(capHint)
	if c < 16 {
		c = 16
	}
	return &ArrBuf{items: make([]gopurs_runtime.Value, 0, c)}
}

func AbPush(b *ArrBuf, v gopurs_runtime.Value) *ArrBuf {
	b.items = append(b.items, v)
	return b
}

func AbToArray(b *ArrBuf) gopurs_runtime.Value {
	return gopurs_runtime.Array(b.items)
}

func ComputeAncestors(depOffsets []int64, depFlat []int64, seeds []int64) []bool {
	n := len(depOffsets) - 1
	if n <= 0 {
		return nil
	}
	visited := make([]bool, n)
	stack := make([]int, 0, len(seeds)*2+16)
	for _, s := range seeds {
		idx := int(s)
		if idx >= 0 && idx < n && !visited[idx] {
			visited[idx] = true
			stack = append(stack, idx)
		}
	}
	for len(stack) > 0 {
		u := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		start := int(depOffsets[u])
		end := int(depOffsets[u+1])
		for k := start; k < end; k++ {
			d := int(depFlat[k])
			if d >= 0 && d < n && !visited[d] {
				visited[d] = true
				stack = append(stack, d)
			}
		}
	}
	return visited
}

func WriteOutputFileSync(outputDir string, modName string, jsonStr string) string {
	modDir := outputDir + "/" + modName
	if err := os.Mkdir(modDir, 0o755); err != nil && !os.IsExist(err) {
		if err2 := os.MkdirAll(modDir, 0o755); err2 != nil {
			return "mu: failed to create " + modDir + ": " + err2.Error()
		}
	}
	outPath := modDir + "/corefn.json"
	f, err := os.OpenFile(outPath, os.O_WRONLY|os.O_CREATE|os.O_TRUNC, 0o644)
	if err != nil {
		return "mu: failed to write " + outPath + ": " + err.Error()
	}
	_, werr := f.WriteString(jsonStr)
	cerr := f.Close()
	if werr != nil {
		return "mu: failed to write " + outPath + ": " + werr.Error()
	}
	if cerr != nil {
		return "mu: failed to close " + outPath + ": " + cerr.Error()
	}
	return ""
}

type asyncWriteJob struct {
	modName string
	jsonStr string
}

var (
	asyncOutMu  sync.Mutex
	asyncOutDir string
	asyncOutCh  chan asyncWriteJob
	asyncOutWg  sync.WaitGroup
	asyncOutErr string
)

func StartAsyncOutputWriter(outputDir string) int64 {
	asyncOutMu.Lock()
	asyncOutDir = outputDir
	asyncOutErr = ""
	asyncOutCh = make(chan asyncWriteJob, 256)
	ch := asyncOutCh
	asyncOutMu.Unlock()
	_ = os.MkdirAll(outputDir, 0o755)
	writers := 8
	asyncOutWg.Add(writers)
	for w := 0; w < writers; w++ {
		go func() {
			defer asyncOutWg.Done()
			for job := range ch {
				if err := WriteOutputFileSync(outputDir, job.modName, job.jsonStr); err != "" {
					asyncOutMu.Lock()
					if asyncOutErr == "" {
						asyncOutErr = err
					}
					asyncOutMu.Unlock()
				}
			}
		}()
	}
	return 1
}

func EnqueueOutputFile(_ int64, modName string, jsonStr string) string {
	ch := asyncOutCh
	if ch == nil {
		return WriteOutputFileSync(asyncOutDir, modName, jsonStr)
	}
	ch <- asyncWriteJob{modName: modName, jsonStr: jsonStr}
	return ""
}

func FlushAsyncOutputWriter(_ gopurs_runtime.Value) WriteResult {
	t0 := time.Now()
	asyncOutMu.Lock()
	ch := asyncOutCh
	asyncOutCh = nil
	asyncOutMu.Unlock()
	if ch != nil {
		close(ch)
		asyncOutWg.Wait()
	}
	muLogTiming("FlushAsyncOutputs", time.Since(t0))
	asyncOutMu.Lock()
	err := asyncOutErr
	asyncOutErr = ""
	asyncOutMu.Unlock()
	if err != "" {
		return WriteResult{Ok: false, Error: err}
	}
	return WriteResult{Ok: true, Error: ""}
}

func WriteColdCache(packPath string, manifestPath string, modKeys []string, ifaceStrs []string, instsStrs []string, manifestEntries []string) WriteResult {
	t0 := time.Now()
	dir := filepath.Dir(packPath)
	if err := os.MkdirAll(dir, 0o755); err != nil {
		return WriteResult{Ok: false, Error: "mu: failed to create " + dir + ": " + err.Error()}
	}
	n := len(modKeys)
	var wg sync.WaitGroup
	var packErr, manErr string
	wg.Add(2)
	go func() {
		defer wg.Done()
		total := 0
		for i := 0; i < n; i++ {
			kLen := len(modKeys[i]) + 6 // ".iface"
			total += 8 + kLen + len(ifaceStrs[i])
			if len(instsStrs[i]) > 0 {
				total += 8 + kLen + len(instsStrs[i]) // ".insts" also len 6
			}
		}
		buf := make([]byte, total)
		pos := 0
		for i := 0; i < n; i++ {
			mk := modKeys[i]
			ifc := ifaceStrs[i]
			kLen := len(mk) + 6
			binary.BigEndian.PutUint32(buf[pos:pos+4], uint32(kLen))
			binary.BigEndian.PutUint32(buf[pos+4:pos+8], uint32(len(ifc)))
			pos += 8
			copy(buf[pos:], mk)
			pos += len(mk)
			copy(buf[pos:], ".iface")
			pos += 6
			copy(buf[pos:], ifc)
			pos += len(ifc)
			ins := instsStrs[i]
			if len(ins) > 0 {
				binary.BigEndian.PutUint32(buf[pos:pos+4], uint32(kLen))
				binary.BigEndian.PutUint32(buf[pos+4:pos+8], uint32(len(ins)))
				pos += 8
				copy(buf[pos:], mk)
				pos += len(mk)
				copy(buf[pos:], ".insts")
				pos += 6
				copy(buf[pos:], ins)
				pos += len(ins)
			}
		}
		packCacheMu.Lock()
		packCachePath = ""
		packCacheBytes = nil
		packCacheIndex = nil
		packCacheMu.Unlock()
		if err := os.WriteFile(packPath, buf, 0o644); err != nil {
			packErr = "mu: failed to write " + packPath + ": " + err.Error()
		}
	}()
	go func() {
		defer wg.Done()
		var sb strings.Builder
		est := 32 + len(manifestEntries)*256
		sb.Grow(est)
		sb.WriteString("mu-externs-v2\n")
		sb.WriteString(strconv.Itoa(len(manifestEntries)))
		for _, e := range manifestEntries {
			sb.WriteByte('\n')
			sb.WriteString(e)
		}
		f, err := os.OpenFile(manifestPath, os.O_WRONLY|os.O_CREATE|os.O_TRUNC, 0o644)
		if err != nil {
			manErr = "mu: failed to write " + manifestPath + ": " + err.Error()
			return
		}
		_, werr := f.WriteString(sb.String())
		cerr := f.Close()
		if werr != nil {
			manErr = "mu: failed to write " + manifestPath + ": " + werr.Error()
		} else if cerr != nil {
			manErr = "mu: failed to close " + manifestPath + ": " + cerr.Error()
		}
	}()
	wg.Wait()
	muLogTiming(fmt.Sprintf("WriteColdCache(%d)", n), time.Since(t0))
	if packErr != "" {
		return WriteResult{Ok: false, Error: packErr}
	}
	if manErr != "" {
		return WriteResult{Ok: false, Error: manErr}
	}
	return WriteResult{Ok: true, Error: ""}
}

func BuildDagPlan(names []string, depCsvs []string) DagPlan {
	t0 := time.Now()
	n := len(names)
	if n == 0 {
		return DagPlan{Order: []int64{}, DepOffsets: []int64{0}, DepFlat: []int64{}}
	}
	nameToIdx := make(map[string]int, n)
	for i, name := range names {
		nameToIdx[name] = i
	}
	indegree := make([]int32, n)
	revCount := make([]int32, n)
	seen := make([]int32, n)
	localDeps := make([]int32, 0, n*8)
	localOffs := make([]int32, n+1)
	for i := 0; i < n; i++ {
		stamp := int32(i + 1)
		seen[i] = stamp
		csv := depCsvs[i]
		start := 0
		for pos := 0; pos <= len(csv); pos++ {
			if pos == len(csv) || csv[pos] == ',' {
				if pos > start {
					depName := csv[start:pos]
					if dIdx, ok := nameToIdx[depName]; ok && seen[dIdx] != stamp {
						seen[dIdx] = stamp
						localDeps = append(localDeps, int32(dIdx))
						indegree[i]++
						revCount[dIdx]++
					}
				}
				start = pos + 1
			}
		}
		localOffs[i+1] = int32(len(localDeps))
	}
	revOffs := make([]int32, n+1)
	for i := 0; i < n; i++ {
		revOffs[i+1] = revOffs[i] + revCount[i]
	}
	revFlat := make([]int32, revOffs[n])
	cursor := make([]int32, n)
	copy(cursor, revOffs[:n])
	for i := 0; i < n; i++ {
		for k := localOffs[i]; k < localOffs[i+1]; k++ {
			d := localDeps[k]
			revFlat[cursor[d]] = int32(i)
			cursor[d]++
		}
	}
	ready := make([]int, 0, n)
	heapPush := func(idx int) {
		ready = append(ready, idx)
		i := len(ready) - 1
		for i > 0 {
			p := (i - 1) >> 1
			if names[ready[p]] <= names[ready[i]] {
				break
			}
			ready[p], ready[i] = ready[i], ready[p]
			i = p
		}
	}
	heapPop := func() int {
		top := ready[0]
		last := ready[len(ready)-1]
		ready = ready[:len(ready)-1]
		if len(ready) > 0 {
			ready[0] = last
			i := 0
			sz := len(ready)
			for {
				l := 2*i + 1
				if l >= sz {
					break
				}
				best := l
				r := l + 1
				if r < sz && names[ready[r]] < names[ready[l]] {
					best = r
				}
				if names[ready[i]] <= names[ready[best]] {
					break
				}
				ready[i], ready[best] = ready[best], ready[i]
				i = best
			}
		}
		return top
	}
	for i := 0; i < n; i++ {
		if indegree[i] == 0 {
			heapPush(i)
		}
	}
	order := make([]int64, 0, n)
	posInOrder := make([]int64, n)
	for len(ready) > 0 {
		u := heapPop()
		posInOrder[u] = int64(len(order))
		order = append(order, int64(u))
		for k := revOffs[u]; k < revOffs[u+1]; k++ {
			v := int(revFlat[k])
			indegree[v]--
			if indegree[v] == 0 {
				heapPush(v)
			}
		}
	}
	if len(order) < n {
		muLogTiming(fmt.Sprintf("BuildDagPlan(%d) CYCLE", n), time.Since(t0))
		return DagPlan{Order: []int64{-1}, DepOffsets: []int64{0}, DepFlat: []int64{}}
	}
	// Remap localDeps into topological-order CSR indices (0..n-1)
	dagOffs := make([]int64, n+1)
	dagFlat := make([]int64, 0, len(localDeps))
	for newIdx := 0; newIdx < n; newIdx++ {
		origIdx := int(order[newIdx])
		for k := localOffs[origIdx]; k < localOffs[origIdx+1]; k++ {
			dagFlat = append(dagFlat, posInOrder[localDeps[k]])
		}
		dagOffs[newIdx+1] = int64(len(dagFlat))
	}
	muLogTiming(fmt.Sprintf("BuildDagPlan(%d)", n), time.Since(t0))
	return DagPlan{Order: order, DepOffsets: dagOffs, DepFlat: dagFlat}
}

func PrintCompiledSummary(outputDir string, quiet bool, modNames []string) {
	n := len(modNames)
	if n == 0 {
		return
	}
	if quiet {
		bw := bufio.NewWriter(os.Stderr)
		for i, m := range modNames {
			fmt.Fprintf(bw, "[%d of %d] Compiling %s\n", i+1, n, m)
		}
		_ = bw.Flush()
	} else {
		bw := bufio.NewWriter(os.Stdout)
		for _, m := range modNames {
			fmt.Fprintf(bw, "mu: compiled %s -> %s/%s/corefn.json\n", m, outputDir, m)
		}
		_ = bw.Flush()
	}
}

func RunDag(
	_ int64,
	depOffsets []int64,
	depFlat []int64,
	priorities []int64,
	initEnv gopurs_runtime.Value,
	workerFn gopurs_runtime.Value,
	commitFn gopurs_runtime.Value,
	isErrFn gopurs_runtime.Value,
) gopurs_runtime.Value {
	n := len(priorities)
	if n == 0 {
		return gopurs_runtime.Array(nil)
	}
	// Build reverse adjacency list (dependents[dep] = list of nodes waiting on dep) and indegree[i].
	indegree := make([]int32, n)
	depCount := make([]int32, n)
	for i := 0; i < n; i++ {
		start := int(depOffsets[i])
		end := int(depOffsets[i+1])
		indegree[i] = int32(end - start)
		for k := start; k < end; k++ {
			depCount[depFlat[k]]++
		}
	}
	revOffsets := make([]int32, n+1)
	for i := 0; i < n; i++ {
		revOffsets[i+1] = revOffsets[i] + depCount[i]
	}
	revFlat := make([]int32, revOffsets[n])
	cursor := make([]int32, n)
	copy(cursor, revOffsets[:n])
	for i := 0; i < n; i++ {
		start := int(depOffsets[i])
		end := int(depOffsets[i+1])
		for k := start; k < end; k++ {
			d := depFlat[k]
			revFlat[cursor[d]] = int32(i)
			cursor[d]++
		}
	}

	// Compute critical-path height priority (longest hop chain to sink first, tie-break by source size).
	// Input nodes are topologically ordered (dep < node).
	cpHeight := make([]int64, n)
	cpWeight := make([]int64, n)
	for i := n - 1; i >= 0; i-- {
		maxH := int64(0)
		for k := revOffsets[i]; k < revOffsets[i+1]; k++ {
			if h := cpHeight[revFlat[k]]; h > maxH {
				maxH = h
			}
		}
		cpHeight[i] = maxH + 1
		cpWeight[i] = cpHeight[i]*10000000 + priorities[i]
	}

	// Max-heap ordered by cpWeight[node] so critical-path & heavy modules start first.
	ready := make([]int, 0, n)
	heapPush := func(node int) {
		ready = append(ready, node)
		i := len(ready) - 1
		for i > 0 {
			p := (i - 1) >> 1
			if cpWeight[ready[p]] >= cpWeight[ready[i]] {
				break
			}
			ready[p], ready[i] = ready[i], ready[p]
			i = p
		}
	}
	heapPop := func() int {
		top := ready[0]
		last := ready[len(ready)-1]
		ready = ready[:len(ready)-1]
		if len(ready) > 0 {
			ready[0] = last
			i := 0
			sz := len(ready)
			for {
				l := 2*i + 1
				if l >= sz {
					break
				}
				best := l
				r := l + 1
				if r < sz && cpWeight[ready[r]] > cpWeight[ready[l]] {
					best = r
				}
				if cpWeight[ready[i]] >= cpWeight[ready[best]] {
					break
				}
				ready[i], ready[best] = ready[best], ready[i]
				i = best
			}
		}
		return top
	}

	for i := 0; i < n; i++ {
		if indegree[i] == 0 {
			heapPush(i)
		}
	}

	results := make([]gopurs_runtime.Value, n)
	var mu sync.Mutex
	cond := sync.NewCond(&mu)
	sharedEnv := initEnv
	remaining := n
	hadErr := false
	var firstErr gopurs_runtime.Value

	workers := runtime.GOMAXPROCS(0)
	if workers > n {
		workers = n
	}

	dagT0 := time.Now()
	var nodeDur []int64
	var workNs, commitNs, lockNs, waitNs atomic.Int64
	if muTiming {
		nodeDur = make([]int64, n)
	}
	var wg sync.WaitGroup
	wg.Add(workers)
	for w := 0; w < workers; w++ {
		go func() {
			defer wg.Done()
			for {
				var tw time.Time
				if muTiming {
					tw = time.Now()
				}
				mu.Lock()
				for len(ready) == 0 && remaining > 0 && !hadErr {
					cond.Wait()
				}
				if hadErr || remaining == 0 {
					mu.Unlock()
					return
				}
				node := heapPop()
				snap := sharedEnv
				mu.Unlock()
				var twork time.Time
				if muTiming {
					waitNs.Add(time.Since(tw).Nanoseconds())
					twork = time.Now()
				}

				res := gopurs_runtime.Apply2(workerFn, snap, gopurs_runtime.Int(int64(node)))
				isErr := gopurs_runtime.Apply(isErrFn, res).IntVal != 0

				var tl, tc time.Time
				if muTiming {
					wd := time.Since(twork).Nanoseconds()
					workNs.Add(wd)
					nodeDur[node] = wd
					tl = time.Now()
				}
				mu.Lock()
				if muTiming {
					lockNs.Add(time.Since(tl).Nanoseconds())
					tc = time.Now()
				}
				if isErr {
					if !hadErr {
						hadErr = true
						firstErr = res
					}
					cond.Broadcast()
					mu.Unlock()
					return
				}
				results[node] = res
				sharedEnv = gopurs_runtime.Apply2(commitFn, res, sharedEnv)
				if muTiming {
					commitNs.Add(time.Since(tc).Nanoseconds())
				}
				remaining--
				rStart := revOffsets[node]
				rEnd := revOffsets[node+1]
				pushed := 0
				for k := rStart; k < rEnd; k++ {
					dep := int(revFlat[k])
					indegree[dep]--
					if indegree[dep] == 0 {
						heapPush(dep)
						pushed++
					}
				}
				if remaining == 0 || pushed > 1 {
					cond.Broadcast()
				} else if pushed == 1 {
					cond.Signal()
				}
				mu.Unlock()
			}
		}()
	}
	wg.Wait()
	if muTiming {
		muLogTiming(fmt.Sprintf("RunDag(%d) work=%dms commit=%dms lock=%dms wait=%dms", n, workNs.Load()/1e6, commitNs.Load()/1e6, lockNs.Load()/1e6, waitNs.Load()/1e6), time.Since(dagT0))
		idx := make([]int, n)
		for i := range idx {
			idx[i] = i
		}
		sort.Slice(idx, func(a, b int) bool { return nodeDur[idx[a]] > nodeDur[idx[b]] })
		fmt.Fprintf(os.Stderr, "[mu-timing] slowest 8 nodes (ms): ")
		for k := 0; k < 8 && k < n; k++ {
			fmt.Fprintf(os.Stderr, "#%d=%dms ", idx[k], nodeDur[idx[k]]/1e6)
		}
		fmt.Fprintf(os.Stderr, "\n")
	}

	if hadErr {
		return gopurs_runtime.Array([]gopurs_runtime.Value{firstErr})
	}
	return gopurs_runtime.Array(results)
}
