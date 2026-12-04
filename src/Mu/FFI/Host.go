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
	"unicode"
)

var cpuProfFile *os.File

func init() {
	if os.Getenv("GOGC") == "" && os.Getenv("GOMEMLIMIT") == "" {
		debug.SetGCPercent(400)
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

func ExpandGlobs(patterns []string) []string {
	seen := make(map[string]struct{}, len(patterns)*4)
	out := make([]string, 0, len(patterns)*4)
	add := func(p string) {
		if _, ok := seen[p]; !ok {
			seen[p] = struct{}{}
			out = append(out, p)
		}
	}
	for _, pat := range patterns {
		if !strings.ContainsAny(pat, "*?[") {
			if info, err := os.Stat(pat); err == nil && !info.IsDir() {
				add(pat)
			} else if !strings.HasSuffix(pat, ".purs") {
				add(pat)
			} else {
				add(pat)
			}
			continue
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
				target := d.Name()
				if strings.Contains(suffix, "/") {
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
			for _, m := range matched {
				add(m)
			}
			continue
		}
		if matches, err := filepath.Glob(pat); err == nil {
			sort.Strings(matches)
			for _, m := range matches {
				add(m)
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
	byJson map[string]int64
	byPtr  map[uintptr]int64
	items  []string
}

func NewTypeTable(capHint int64) *TypeTableBuf {
	if capHint < 16 {
		capHint = 16
	}
	return &TypeTableBuf{
		byJson: make(map[string]int64, capHint),
		byPtr:  make(map[uintptr]int64, capHint),
		items:  make([]string, 0, capHint),
	}
}

func TtLookupPtr(tb *TypeTableBuf, v gopurs_runtime.Value) int64 {
	if v.UnsafePtr == nil {
		return -1
	}
	if id, ok := tb.byPtr[uintptr(v.UnsafePtr)]; ok {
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
		tb.byPtr[uintptr(v.UnsafePtr)] = id
	}
	return id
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
