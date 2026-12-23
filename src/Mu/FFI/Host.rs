use purust_core::{Func1, Func2, RawString, Value};
use rustc_hash::FxHashMap;
use sha2::{Digest, Sha256};
use std::borrow::Cow;
use std::cell::UnsafeCell;
use std::collections::{HashSet, VecDeque};
use std::fmt::Write as _;
use std::io::{Read as _, Write as _};
use std::ops::{Deref, DerefMut};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{mpsc, Arc, Condvar, Mutex};
use std::time::{Instant, UNIX_EPOCH};
use unicode_general_category::{get_general_category, GeneralCategory};

// -----------------------------------------------------------------------------
// Fast uncontended spinlock for per-module handles (avoids macOS pthread calls)
// -----------------------------------------------------------------------------

struct SpinLock<T> {
    locked: AtomicBool,
    data: UnsafeCell<T>,
}

unsafe impl<T: Send> Send for SpinLock<T> {}
unsafe impl<T: Send> Sync for SpinLock<T> {}

struct SpinGuard<'a, T> {
    lock: &'a SpinLock<T>,
}

impl<T> SpinLock<T> {
    #[inline(always)]
    fn new(val: T) -> Self {
        Self {
            locked: AtomicBool::new(false),
            data: UnsafeCell::new(val),
        }
    }
    #[inline(always)]
    fn lock(&self) -> SpinGuard<'_, T> {
        while self
            .locked
            .compare_exchange_weak(false, true, Ordering::Acquire, Ordering::Relaxed)
            .is_err()
        {
            std::hint::spin_loop();
        }
        SpinGuard { lock: self }
    }
    #[inline(always)]
    fn get_mut(&mut self) -> &mut T {
        self.data.get_mut()
    }
}

impl<T> Deref for SpinGuard<'_, T> {
    type Target = T;
    #[inline(always)]
    fn deref(&self) -> &T {
        unsafe { &*self.lock.data.get() }
    }
}

impl<T> DerefMut for SpinGuard<'_, T> {
    #[inline(always)]
    fn deref_mut(&mut self) -> &mut T {
        unsafe { &mut *self.lock.data.get() }
    }
}

impl<T> Drop for SpinGuard<'_, T> {
    #[inline(always)]
    fn drop(&mut self) {
        self.lock.locked.store(false, Ordering::Release);
    }
}

#[inline(always)]
fn push_i64(dst: &mut String, n: i64) {
    let mut buf = [0u8; 24];
    let mut pos = buf.len();
    let neg = n < 0;
    let mut u = if neg { n.wrapping_neg() as u64 } else { n as u64 };
    if u == 0 {
        dst.push('0');
        return;
    }
    while u > 0 {
        pos -= 1;
        buf[pos] = b'0' + (u % 10) as u8;
        u /= 10;
    }
    if neg {
        pos -= 1;
        buf[pos] = b'-';
    }
    dst.push_str(unsafe { std::str::from_utf8_unchecked(&buf[pos..]) });
}

// -----------------------------------------------------------------------------
// Persistent global worker pool (32 MiB stacks, zero per-phase pthread churn)
// -----------------------------------------------------------------------------

struct PoolJob {
    func: *const (dyn Fn(usize) + Sync),
    workers: usize,
    done_lock: *const Mutex<usize>,
    done_cv: *const Condvar,
    panic: *const Mutex<Option<Box<dyn std::any::Any + Send>>>,
}

unsafe impl Send for PoolJob {}

struct PoolState {
    epoch: u64,
    job: Option<PoolJob>,
}

struct MuWorkerPool {
    num_workers: usize,
    dispatch_lock: Mutex<()>,
    state: Arc<(Mutex<PoolState>, Condvar)>,
}

std::thread_local! {
    static IN_MU_POOL: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    static IN_SUB_POOL: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

static MU_POOL: std::sync::OnceLock<MuWorkerPool> = std::sync::OnceLock::new();
static SUB_POOL: std::sync::OnceLock<SubWorkerPool> = std::sync::OnceLock::new();
static ACTIVE_DAG_WORKERS: AtomicUsize = AtomicUsize::new(0);

type SubTask = Box<dyn FnOnce() + Send + 'static>;

struct SubWorkerPool {
    num_workers: usize,
    queue: Arc<(Mutex<VecDeque<SubTask>>, Condvar)>,
}

impl SubWorkerPool {
    fn global() -> &'static Self {
        SUB_POOL.get_or_init(|| {
            let num_workers = perf_core_count().saturating_sub(1).max(1);
            let queue: Arc<(Mutex<VecDeque<SubTask>>, Condvar)> =
                Arc::new((Mutex::new(VecDeque::with_capacity(64)), Condvar::new()));
            for wid in 0..num_workers {
                let q = queue.clone();
                std::thread::Builder::new()
                    .name(format!("mu-sub-{wid}"))
                    .stack_size(16 * 1024 * 1024)
                    .spawn(move || {
                        IN_SUB_POOL.with(|c| c.set(true));
                        loop {
                            let task = {
                                let (lock, cvar) = &*q;
                                let mut g = lock.lock().unwrap();
                                while g.is_empty() {
                                    g = cvar.wait(g).unwrap();
                                }
                                g.pop_front().unwrap()
                            };
                            task();
                        }
                    })
                    .expect("spawn mu sub worker");
            }
            SubWorkerPool { num_workers, queue }
        })
    }

    fn push(&self, t: SubTask) {
        let (lock, cvar) = &*self.queue;
        lock.lock().unwrap().push_back(t);
        cvar.notify_one();
    }
}

fn perf_core_count() -> usize {
    #[cfg(target_os = "macos")]
    {
        unsafe extern "C" {
            fn sysctlbyname(
                name: *const i8,
                oldp: *mut std::ffi::c_void,
                oldlenp: *mut usize,
                newp: *const std::ffi::c_void,
                newlen: usize,
            ) -> i32;
        }
        let mut val: u32 = 0;
        let mut len = std::mem::size_of::<u32>();
        let rc = unsafe {
            sysctlbyname(
                b"hw.perflevel0.physicalcpu\0".as_ptr() as *const i8,
                (&mut val as *mut u32).cast(),
                &mut len,
                std::ptr::null(),
                0,
            )
        };
        if rc == 0 && val > 0 {
            return val as usize;
        }
    }
    std::thread::available_parallelism()
        .map(|p| p.get())
        .unwrap_or(1)
}

impl MuWorkerPool {
    fn global() -> &'static Self {
        MU_POOL.get_or_init(|| {
            let num_workers = std::env::var("MU_WORKERS")
                .ok()
                .and_then(|s| s.parse::<usize>().ok())
                .filter(|&n| n >= 1)
                .unwrap_or_else(perf_core_count);
            let state = Arc::new((
                Mutex::new(PoolState { epoch: 0, job: None }),
                Condvar::new(),
            ));
            for wid in 0..num_workers {
                let st = Arc::clone(&state);
                std::thread::Builder::new()
                    .name(format!("mu-worker-{wid}"))
                    .stack_size(32 * 1024 * 1024)
                    .spawn(move || {
                        IN_MU_POOL.with(|c| c.set(true));
                        let mut seen_epoch = 0u64;
                        let (lock, cv) = &*st;
                        loop {
                            let job = {
                                let mut g = lock.lock().unwrap();
                                while g.epoch == seen_epoch {
                                    g = cv.wait(g).unwrap();
                                }
                                seen_epoch = g.epoch;
                                match g.job.as_ref() {
                                    Some(j) if wid < j.workers => Some(PoolJob {
                                        func: j.func,
                                        workers: j.workers,
                                        done_lock: j.done_lock,
                                        done_cv: j.done_cv,
                                        panic: j.panic,
                                    }),
                                    _ => None,
                                }
                            };
                            if let Some(j) = job {
                                let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(
                                    || unsafe { (&*j.func)(wid) },
                                ));
                                if let Err(p) = res {
                                    let mut pg = unsafe { (&*j.panic).lock().unwrap() };
                                    if pg.is_none() {
                                        *pg = Some(p);
                                    }
                                }
                                let mut rem = unsafe { (&*j.done_lock).lock().unwrap() };
                                *rem -= 1;
                                if *rem == 0 {
                                    unsafe { (&*j.done_cv).notify_one() };
                                }
                            }
                        }
                    })
                    .expect("spawn mu pool worker");
            }
            MuWorkerPool {
                num_workers,
                dispatch_lock: Mutex::new(()),
                state,
            }
        })
    }

    fn run<F: Fn(usize) + Sync>(&self, workers: usize, f: F) {
        let w = workers.min(self.num_workers);
        if w <= 1 {
            f(0);
            return;
        }
        if IN_MU_POOL.with(|c| c.get()) {
            std::thread::scope(|s| {
                for wid in 0..w {
                    let f_ref = &f;
                    s.spawn(move || f_ref(wid));
                }
            });
            return;
        }
        let _dispatch = self.dispatch_lock.lock().unwrap();
        let f_dyn: &(dyn Fn(usize) + Sync) = &f;
        let f_ptr: *const (dyn Fn(usize) + Sync) = unsafe { std::mem::transmute(f_dyn) };
        let done_lock = Mutex::new(w);
        let done_cv = Condvar::new();
        let panic_slot: Mutex<Option<Box<dyn std::any::Any + Send>>> = Mutex::new(None);
        {
            let (lock, cv) = &*self.state;
            let mut g = lock.lock().unwrap();
            g.job = Some(PoolJob {
                func: f_ptr,
                workers: w,
                done_lock: &done_lock,
                done_cv: &done_cv,
                panic: &panic_slot,
            });
            g.epoch += 1;
            cv.notify_all();
        }
        {
            let mut rem = done_lock.lock().unwrap();
            while *rem > 0 {
                rem = done_cv.wait(rem).unwrap();
            }
        }
        {
            let (lock, _) = &*self.state;
            lock.lock().unwrap().job = None;
        }
        if let Some(p) = panic_slot.into_inner().unwrap() {
            std::panic::resume_unwind(p);
        }
    }
}

fn parallel_map_idx<T: Send, F: Fn(usize) -> T + Sync>(
    n: usize,
    seq_threshold: usize,
    max_workers: usize,
    _stack_bytes: Option<usize>,
    f: F,
) -> Vec<T> {
    if n == 0 {
        return Vec::new();
    }
    if n <= seq_threshold {
        return (0..n).map(f).collect();
    }
    let pool = MuWorkerPool::global();
    let workers = pool.num_workers.min(max_workers).min(n);
    let next = AtomicUsize::new(0);
    let buckets: Vec<Mutex<Vec<(usize, T)>>> = (0..workers)
        .map(|_| Mutex::new(Vec::with_capacity(n / workers + 8)))
        .collect();
    pool.run(workers, |wid| {
        let mut local = Vec::with_capacity(n / workers + 8);
        loop {
            let i = next.fetch_add(1, Ordering::Relaxed);
            if i >= n {
                break;
            }
            local.push((i, f(i)));
        }
        *buckets[wid].lock().unwrap() = local;
    });
    let mut slots: Vec<Option<T>> = (0..n).map(|_| None).collect();
    for b in buckets {
        for (i, val) in b.into_inner().unwrap() {
            slots[i] = Some(val);
        }
    }
    slots.into_iter().map(|s| s.unwrap()).collect()
}

// -----------------------------------------------------------------------------
// Timing / profiling helpers (MU_TIMING=1)
// -----------------------------------------------------------------------------

static MU_T0: std::sync::OnceLock<Instant> = std::sync::OnceLock::new();
static MU_TIMING: std::sync::OnceLock<bool> = std::sync::OnceLock::new();

fn mu_timing_enabled() -> bool {
    *MU_TIMING.get_or_init(|| std::env::var("MU_TIMING").ok().as_deref() == Some("1"))
}

fn mu_log_timing(label: &str, d: std::time::Duration) {
    if mu_timing_enabled() {
        let t0 = MU_T0.get_or_init(Instant::now);
        eprintln!(
            "[mu-timing +{:6}ms] {:<45} {:6}ms",
            t0.elapsed().as_millis(),
            label,
            d.as_millis()
        );
    }
}

static BATCH_IMMORTAL: AtomicBool = AtomicBool::new(false);

pub fn enableBatchMode() {
    let enabled = std::env::var("MU_NO_IMMORTAL").ok().as_deref() != Some("1");
    BATCH_IMMORTAL.store(enabled, Ordering::Relaxed);
}

pub fn finishProfile() {}

// -----------------------------------------------------------------------------
// Record types matching Mu.Host / Mu.FFI.Host
// -----------------------------------------------------------------------------

pub struct ReadResult {
    pub error: String,
    pub ok: bool,
    pub value: String,
}

pub struct ReadFileItem {
    pub error: String,
    pub ok: bool,
    pub path: String,
    pub value: String,
}

pub struct WriteResult {
    pub error: String,
    pub ok: bool,
}

pub struct WriteOutputItem {
    pub json: String,
    pub modName: String,
}

pub struct WriteFileItem {
    pub content: String,
    pub path: String,
}

pub struct StatItem {
    pub exists: bool,
    pub mtimeNs: String,
    pub path: String,
    pub size: i64,
}

pub struct NumberResult {
    pub ok: bool,
    pub value: f64,
}

pub struct IntResult {
    pub ok: bool,
    pub value: i64,
}

pub struct DagPlan {
    pub depFlat: Vec<i64>,
    pub depOffsets: Vec<i64>,
    pub order: Vec<i64>,
}

// -----------------------------------------------------------------------------
// Process / console / filesystem I/O
// -----------------------------------------------------------------------------

fn parallel_for<F: Fn(usize) + Sync>(n: usize, seq_threshold: usize, max_workers: usize, f: F) {
    if n == 0 {
        return;
    }
    if n <= seq_threshold {
        for i in 0..n {
            f(i);
        }
        return;
    }
    let pool = MuWorkerPool::global();
    let workers = pool.num_workers.min(max_workers).min(n);
    let next = AtomicUsize::new(0);
    pool.run(workers, |_wid| loop {
        let i = next.fetch_add(1, Ordering::Relaxed);
        if i >= n {
            return;
        }
        f(i);
    });
}

pub fn argv() -> Vec<String> {
    let _ = MU_T0.get_or_init(Instant::now);
    std::env::args().skip(1).collect()
}

fn read_file_fast(path: &str) -> std::io::Result<String> {
    let mut f = std::fs::File::open(path)?;
    let len = f.metadata().map(|m| m.len() as usize).unwrap_or(0);
    if len > 0 {
        #[cfg(unix)]
        {
            use std::os::unix::io::AsRawFd;
            const PROT_READ: i32 = 1;
            const MAP_PRIVATE: i32 = 2;
            const MAP_FAILED: *mut std::ffi::c_void = !0usize as *mut std::ffi::c_void;
            unsafe extern "C" {
                fn mmap(
                    addr: *mut std::ffi::c_void,
                    length: usize,
                    prot: i32,
                    flags: i32,
                    fd: i32,
                    offset: i64,
                ) -> *mut std::ffi::c_void;
                fn munmap(addr: *mut std::ffi::c_void, length: usize) -> i32;
            }
            let ptr = unsafe {
                mmap(
                    std::ptr::null_mut(),
                    len,
                    PROT_READ,
                    MAP_PRIVATE,
                    f.as_raw_fd(),
                    0,
                )
            };
            if ptr != MAP_FAILED {
                let slice = unsafe { std::slice::from_raw_parts(ptr as *const u8, len) };
                let res = std::str::from_utf8(slice)
                    .map(|s| s.to_owned())
                    .map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, e));
                unsafe {
                    munmap(ptr, len);
                }
                return res;
            }
        }
        let mut buf = vec![0u8; len];
        if f.read_exact(&mut buf).is_ok() {
            return String::from_utf8(buf)
                .map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, e));
        }
        let mut f2 = std::fs::File::open(path)?;
        let mut s = String::new();
        f2.read_to_string(&mut s)?;
        return Ok(s);
    }
    let mut s = String::new();
    f.read_to_string(&mut s)?;
    Ok(s)
}

pub fn readTextFile(path: &str) -> ReadResult {
    match read_file_fast(path) {
        Ok(value) => ReadResult { ok: true, value, error: String::new() },
        Err(e) => ReadResult { ok: false, value: String::new(), error: e.to_string() },
    }
}

pub fn readTextFilesPar(paths: &[String]) -> Vec<ReadFileItem> {
    let t0 = Instant::now();
    let res = parallel_map_idx(paths.len(), 4, perf_core_count().clamp(2, 4), None, |i| {
        let p = &paths[i];
        match read_file_fast(p) {
            Ok(value) => ReadFileItem { path: p.clone(), ok: true, value, error: String::new() },
            Err(e) => ReadFileItem { path: p.clone(), ok: false, value: String::new(), error: e.to_string() },
        }
    });
    mu_log_timing(&format!("ReadTextFilesPar({})", paths.len()), t0.elapsed());
    res
}

pub fn statFilesPar(paths: &[String]) -> Vec<StatItem> {
    parallel_map_idx(paths.len(), 8, perf_core_count().clamp(2, 4), None, |i| {
        let p = &paths[i];
        match std::fs::metadata(p) {
            Ok(info) => {
                let mtime_ns = info
                    .modified()
                    .ok()
                    .and_then(|t| t.duration_since(UNIX_EPOCH).ok())
                    .map(|d| d.as_nanos().to_string())
                    .unwrap_or_default();
                StatItem {
                    path: p.clone(),
                    exists: true,
                    mtimeNs: mtime_ns,
                    size: info.len() as i64,
                }
            }
            Err(_) => StatItem {
                path: p.clone(),
                exists: false,
                mtimeNs: String::new(),
                size: 0,
            },
        }
    })
}

pub fn writeTextFile(path: &str, content: &str) -> WriteResult {
    match std::fs::write(path, content) {
        Ok(()) => WriteResult { ok: true, error: String::new() },
        Err(e) => WriteResult { ok: false, error: e.to_string() },
    }
}

pub fn writeFilesPar(items: &[WriteFileItem]) -> WriteResult {
    let t0 = Instant::now();
    let n = items.len();
    if n == 0 {
        return WriteResult { ok: true, error: String::new() };
    }
    let mut dirs = HashSet::new();
    for it in items {
        if let Some(d) = Path::new(&it.path).parent() {
            if !d.as_os_str().is_empty() && dirs.insert(d.to_path_buf()) {
                if let Err(e) = std::fs::create_dir_all(d) {
                    return WriteResult {
                        ok: false,
                        error: format!("mu: failed to create {}: {e}", d.display()),
                    };
                }
            }
        }
    }
    let errs: Vec<Mutex<Option<String>>> = (0..n).map(|_| Mutex::new(None)).collect();
    parallel_for(n, 4, 32, |i| {
        let it = &items[i];
        if let Err(e) = std::fs::write(&it.path, &it.content) {
            *errs[i].lock().unwrap() = Some(format!("mu: failed to write {}: {e}", it.path));
        }
    });
    mu_log_timing(&format!("WriteFilesPar({n})"), t0.elapsed());
    for e in errs {
        if let Some(msg) = e.into_inner().unwrap() {
            return WriteResult { ok: false, error: msg };
        }
    }
    WriteResult { ok: true, error: String::new() }
}

pub fn writeOutputsPar(output_dir: &str, quiet: bool, items: &[WriteOutputItem]) -> WriteResult {
    let n = items.len();
    if n == 0 {
        return WriteResult { ok: true, error: String::new() };
    }
    if let Err(e) = std::fs::create_dir_all(output_dir) {
        return WriteResult {
            ok: false,
            error: format!("mu: failed to create {output_dir}: {e}"),
        };
    }
    let errs: Vec<Mutex<Option<String>>> = (0..n).map(|_| Mutex::new(None)).collect();
    parallel_for(n, 1, 32, |i| {
        let it = &items[i];
        let mod_dir = format!("{output_dir}/{}", it.modName);
        if let Err(e) = std::fs::create_dir_all(&mod_dir) {
            *errs[i].lock().unwrap() = Some(format!("mu: failed to create {mod_dir}: {e}"));
            return;
        }
        let out_path = format!("{mod_dir}/corefn.json");
        if let Err(e) = std::fs::write(&out_path, &it.json) {
            *errs[i].lock().unwrap() = Some(format!("mu: failed to write {out_path}: {e}"));
        }
    });
    for e in errs {
        if let Some(msg) = e.into_inner().unwrap() {
            return WriteResult { ok: false, error: msg };
        }
    }
    let names: Vec<String> = items.iter().map(|it| it.modName.clone()).collect();
    printCompiledSummary(output_dir, quiet, &names);
    WriteResult { ok: true, error: String::new() }
}

pub fn mkdirAll(path: &str) -> WriteResult {
    match std::fs::create_dir_all(path) {
        Ok(()) => WriteResult { ok: true, error: String::new() },
        Err(e) => WriteResult { ok: false, error: e.to_string() },
    }
}

pub fn fileExists(path: &str) -> bool {
    std::fs::metadata(path).is_ok()
}

pub fn printLine(message: &str) {
    println!("{message}");
}

pub fn printErrLine(message: &str) {
    eprintln!("{message}");
}

pub fn printErrText(message: &str) {
    if !message.is_empty() {
        let mut err = std::io::stderr().lock();
        let _ = err.write_all(message.as_bytes());
    }
}

pub fn exitCode(code: i64) {
    finishProfile();
    let _ = std::io::stdout().flush();
    let _ = std::io::stderr().flush();
    std::process::exit(code as i32);
}

pub fn printCompiledSummary(output_dir: &str, quiet: bool, mod_names: &[String]) {
    let n = mod_names.len();
    if n == 0 {
        return;
    }
    if quiet {
        let mut out = std::io::BufWriter::new(std::io::stderr().lock());
        for (i, m) in mod_names.iter().enumerate() {
            let _ = writeln!(out, "[{} of {}] Compiling {}", i + 1, n, m);
        }
        let _ = out.flush();
    } else {
        let mut out = std::io::BufWriter::new(std::io::stdout().lock());
        for m in mod_names {
            let _ = writeln!(out, "mu: compiled {} -> {}/{}/corefn.json", m, output_dir, m);
        }
        let _ = out.flush();
    }
}

// -----------------------------------------------------------------------------
// Async corefn.json output writer
// -----------------------------------------------------------------------------

struct AsyncWriter {
    tx: Option<mpsc::SyncSender<(String, String)>>,
    handles: Vec<std::thread::JoinHandle<()>>,
    err: Arc<Mutex<Option<String>>>,
}

static ASYNC_WRITER: Mutex<Option<(String, AsyncWriter)>> = Mutex::new(None);

pub fn writeOutputFileSync(output_dir: &str, mod_name: &str, json_str: &str) -> String {
    let mod_dir = format!("{output_dir}/{mod_name}");
    if let Err(e) = std::fs::create_dir(&mod_dir) {
        if e.kind() != std::io::ErrorKind::AlreadyExists {
            if let Err(e2) = std::fs::create_dir_all(&mod_dir) {
                return format!("mu: failed to create {mod_dir}: {e2}");
            }
        }
    }
    let out_path = format!("{mod_dir}/corefn.json");
    match std::fs::write(&out_path, json_str) {
        Ok(()) => String::new(),
        Err(e) => format!("mu: failed to write {out_path}: {e}"),
    }
}

fn close_writer(mut w: AsyncWriter) -> Option<String> {
    drop(w.tx.take());
    for h in w.handles.drain(..) {
        let _ = h.join();
    }
    w.err.lock().unwrap().clone()
}

pub fn startAsyncOutputWriter(output_dir: &str) -> i64 {
    if let Some((_, prev)) = ASYNC_WRITER.lock().unwrap().take() {
        let _ = close_writer(prev);
    }
    let err_slot = Arc::new(Mutex::new(None));
    let _ = std::fs::create_dir_all(output_dir);
    let (tx, rx) = mpsc::sync_channel::<(String, String)>(256);
    let rx = Arc::new(Mutex::new(rx));
    let mut handles = Vec::with_capacity(8);
    for _ in 0..8 {
        let rx_c = rx.clone();
        let dir_c = output_dir.to_owned();
        let err_c = err_slot.clone();
        handles.push(std::thread::spawn(move || loop {
            let job = { rx_c.lock().unwrap().recv() };
            let Ok((m, j)) = job else { return; };
            let e = writeOutputFileSync(&dir_c, &m, &j);
            if !e.is_empty() {
                let mut g = err_c.lock().unwrap();
                if g.is_none() {
                    *g = Some(e);
                }
            }
        }));
    }
    *ASYNC_WRITER.lock().unwrap() = Some((
        output_dir.to_owned(),
        AsyncWriter {
            tx: Some(tx),
            handles,
            err: err_slot,
        },
    ));
    1
}

pub fn enqueueOutputFile(_h: i64, mod_name: &str, json_str: &str) -> String {
    let tx_and_dir = {
        let g = ASYNC_WRITER.lock().unwrap();
        g.as_ref().map(|(d, w)| (d.clone(), w.tx.clone()))
    };
    if let Some((dir, Some(tx))) = tx_and_dir {
        if tx.send((mod_name.to_owned(), json_str.to_owned())).is_ok() {
            return String::new();
        }
        return writeOutputFileSync(&dir, mod_name, json_str);
    }
    String::new()
}

pub fn flushAsyncOutputWriter(_x: Value) -> WriteResult {
    let t0 = Instant::now();
    let prev = ASYNC_WRITER.lock().unwrap().take();
    if let Some((_, w)) = prev {
        if let Some(err) = close_writer(w) {
            mu_log_timing("FlushAsyncOutputs", t0.elapsed());
            return WriteResult { ok: false, error: err };
        }
    }
    mu_log_timing("FlushAsyncOutputs", t0.elapsed());
    WriteResult { ok: true, error: String::new() }
}

// -----------------------------------------------------------------------------
// Packfile cache (.mu-cache/externs.pack + manifest)
// -----------------------------------------------------------------------------

struct PackCache {
    path: String,
    bytes: Vec<u8>,
    index: Option<FxHashMap<String, (usize, usize)>>,
}

static PACK_CACHE: Mutex<PackCache> = Mutex::new(PackCache {
    path: String::new(),
    bytes: Vec::new(),
    index: None,
});

fn invalidate_pack(c: &mut PackCache) {
    c.path.clear();
    c.bytes.clear();
    c.index = None;
}

fn load_pack_locked(c: &mut PackCache, pack_path: &str) {
    if c.path == pack_path && c.index.is_some() {
        return;
    }
    let Ok(data) = std::fs::read(pack_path) else {
        c.path = pack_path.to_owned();
        c.bytes.clear();
        c.index = Some(FxHashMap::default());
        return;
    };
    let mut idx = FxHashMap::with_capacity_and_hasher(512, Default::default());
    let mut pos = 0usize;
    let n = data.len();
    while pos + 8 <= n {
        let k_len = u32::from_be_bytes(data[pos..pos + 4].try_into().unwrap()) as usize;
        let v_len = u32::from_be_bytes(data[pos + 4..pos + 8].try_into().unwrap()) as usize;
        pos += 8;
        let rem = n - pos;
        if k_len > rem || v_len > rem - k_len {
            break;
        }
        let k_end = pos + k_len;
        let v_end = k_end + v_len;
        let key = String::from_utf8_lossy(&data[pos..k_end]).into_owned();
        idx.insert(key, (k_end, v_end));
        pos = v_end;
    }
    c.path = pack_path.to_owned();
    c.bytes = data;
    c.index = Some(idx);
}

fn push_frame(buf: &mut Vec<u8>, k_prefix: &str, k_suffix: &str, val: &str) {
    let k_len = (k_prefix.len() + k_suffix.len()) as u32;
    let v_len = val.len() as u32;
    buf.extend_from_slice(&k_len.to_be_bytes());
    buf.extend_from_slice(&v_len.to_be_bytes());
    buf.extend_from_slice(k_prefix.as_bytes());
    buf.extend_from_slice(k_suffix.as_bytes());
    buf.extend_from_slice(val.as_bytes());
}

pub fn packExistingKeys(pack_path: &str) -> Vec<String> {
    let mut c = PACK_CACHE.lock().unwrap();
    load_pack_locked(&mut c, pack_path);
    c.index.as_ref().unwrap().keys().cloned().collect()
}

pub fn readPackEntries(pack_path: &str, keys: &[String]) -> Vec<ReadFileItem> {
    let mut c = PACK_CACHE.lock().unwrap();
    load_pack_locked(&mut c, pack_path);
    let idx = c.index.as_ref().unwrap();
    keys.iter()
        .map(|k| match idx.get(k) {
            Some(&(s, e)) => ReadFileItem {
                path: k.clone(),
                ok: true,
                value: String::from_utf8_lossy(&c.bytes[s..e]).into_owned(),
                error: String::new(),
            },
            None => ReadFileItem {
                path: k.clone(),
                ok: false,
                value: String::new(),
                error: format!("missing pack entry: {k}"),
            },
        })
        .collect()
}

pub fn writePackEntries(pack_path: &str, reset: bool, items: &[WriteFileItem]) -> WriteResult {
    let t0 = Instant::now();
    let mut c = PACK_CACHE.lock().unwrap();
    invalidate_pack(&mut c);
    if items.is_empty() && !reset {
        return WriteResult { ok: true, error: String::new() };
    }
    if let Some(d) = Path::new(pack_path).parent() {
        if !d.as_os_str().is_empty() {
            if let Err(e) = std::fs::create_dir_all(d) {
                return WriteResult {
                    ok: false,
                    error: format!("mu: failed to create {}: {e}", d.display()),
                };
            }
        }
    }
    let total: usize = items.iter().map(|it| 8 + it.path.len() + it.content.len()).sum();
    let mut buf = Vec::with_capacity(total);
    for it in items {
        push_frame(&mut buf, &it.path, "", &it.content);
    }
    let res = if reset {
        std::fs::write(pack_path, &buf)
    } else {
        std::fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(pack_path)
            .and_then(|mut f| f.write_all(&buf))
    };
    mu_log_timing(&format!("WritePackEntries({})", items.len()), t0.elapsed());
    match res {
        Ok(()) => WriteResult { ok: true, error: String::new() },
        Err(e) => WriteResult { ok: false, error: format!("mu: failed to write {pack_path}: {e}") },
    }
}

pub fn writeColdCache(
    pack_path: &str,
    manifest_path: &str,
    mod_keys: &[String],
    iface_strs: &[String],
    insts_strs: &[String],
    manifest_entries: &[String],
) -> WriteResult {
    let t0 = Instant::now();
    let n = mod_keys.len();
    if let Some(d) = Path::new(pack_path).parent() {
        if !d.as_os_str().is_empty() {
            if let Err(e) = std::fs::create_dir_all(d) {
                return WriteResult { ok: false, error: format!("mu: failed to create {}: {e}", d.display()) };
            }
        }
    }
    if let Some(d) = Path::new(manifest_path).parent() {
        if !d.as_os_str().is_empty() {
            if let Err(e) = std::fs::create_dir_all(d) {
                return WriteResult { ok: false, error: format!("mu: failed to create {}: {e}", d.display()) };
            }
        }
    }
    let mut pack_err = String::new();
    let mut man_err = String::new();
    std::thread::scope(|s| {
        let pe = &mut pack_err;
        let me = &mut man_err;
        s.spawn(move || {
            let mut total = 0usize;
            for i in 0..n {
                let k_len = mod_keys[i].len() + 6;
                total += 8 + k_len + iface_strs[i].len();
                if !insts_strs[i].is_empty() {
                    total += 8 + k_len + insts_strs[i].len();
                }
            }
            let mut buf = Vec::with_capacity(total);
            for i in 0..n {
                push_frame(&mut buf, &mod_keys[i], ".iface", &iface_strs[i]);
                if !insts_strs[i].is_empty() {
                    push_frame(&mut buf, &mod_keys[i], ".insts", &insts_strs[i]);
                }
            }
            let mut c = PACK_CACHE.lock().unwrap();
            invalidate_pack(&mut c);
            if let Err(e) = std::fs::write(pack_path, &buf) {
                *pe = format!("mu: failed to write {pack_path}: {e}");
            }
        });
        s.spawn(move || {
            let mut sb = String::with_capacity(32 + manifest_entries.len() * 256);
            sb.push_str("mu-externs-v3\n");
            let _ = write!(sb, "{}", manifest_entries.len());
            for e in manifest_entries {
                sb.push('\n');
                sb.push_str(e);
            }
            if let Err(e) = std::fs::write(manifest_path, &sb) {
                *me = format!("mu: failed to write {manifest_path}: {e}");
            }
        });
    });
    mu_log_timing(&format!("WriteColdCache({n})"), t0.elapsed());
    if !pack_err.is_empty() {
        return WriteResult { ok: false, error: pack_err };
    }
    if !man_err.is_empty() {
        return WriteResult { ok: false, error: man_err };
    }
    WriteResult { ok: true, error: String::new() }
}

// -----------------------------------------------------------------------------
// Numbers, strings, hashing, JSON escaping, LineBuf
// -----------------------------------------------------------------------------

pub fn parseNumberImpl(s: &str) -> NumberResult {
    match s.parse::<f64>() {
        Ok(v) if v.is_finite() => NumberResult { ok: true, value: v },
        _ => NumberResult { ok: false, value: 0.0 },
    }
}

pub fn parseHexIntImpl(s: &str) -> IntResult {
    match i64::from_str_radix(s, 16) {
        Ok(v) => IntResult { ok: true, value: v },
        Err(_) => IntResult { ok: false, value: 0 },
    }
}

pub fn charFromCode(code: i64) -> char {
    purust_core::purust_char_from_code_unit((code & 0xFFFF) as u16)
}

fn push_json_str_body(dst: &mut String, s: &str) {
    let bytes = s.as_bytes();
    if !bytes.iter().any(|&c| c < 0x20 || c == b'"' || c == b'\\') {
        dst.push_str(s);
        return;
    }
    const HEX: &[u8; 16] = b"0123456789abcdef";
    for ch in s.chars() {
        match ch {
            '"' => dst.push_str("\\\""),
            '\\' => dst.push_str("\\\\"),
            '\n' => dst.push_str("\\n"),
            '\r' => dst.push_str("\\r"),
            '\t' => dst.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let b = c as u8;
                dst.push_str("\\u00");
                dst.push(HEX[(b >> 4) as usize] as char);
                dst.push(HEX[(b & 0x0f) as usize] as char);
            }
            c => dst.push(c),
        }
    }
}

fn push_json_str_body_raw(dst: &mut String, raw: &str) {
    let bytes = raw.as_bytes();
    if raw.is_ascii() && !bytes.iter().any(|&c| c < 0x20 || c == b'"' || c == b'\\') {
        dst.push_str(raw);
        return;
    }
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let units: Vec<u16> = raw.chars().map(purust_core::purust_char_to_code_unit).collect();
    let mut i = 0;
    while i < units.len() {
        let u = units[i];
        match u {
            0x22 => dst.push_str("\\\""),
            0x5c => dst.push_str("\\\\"),
            0x0a => dst.push_str("\\n"),
            0x0d => dst.push_str("\\r"),
            0x09 => dst.push_str("\\t"),
            0x00..=0x1f => {
                dst.push_str("\\u00");
                dst.push(HEX[((u >> 4) & 0xf) as usize] as char);
                dst.push(HEX[(u & 0xf) as usize] as char);
            }
            0xd800..=0xdbff => {
                if i + 1 < units.len() && (0xdc00..=0xdfff).contains(&units[i + 1]) {
                    let lo = units[i + 1];
                    let cp = 0x10000 + (((u as u32) - 0xd800) << 10) + ((lo as u32) - 0xdc00);
                    if let Some(ch) = char::from_u32(cp) {
                        dst.push(ch);
                    }
                    i += 2;
                    continue;
                }
                dst.push_str("\\u");
                dst.push(HEX[((u >> 12) & 0xf) as usize] as char);
                dst.push(HEX[((u >> 8) & 0xf) as usize] as char);
                dst.push(HEX[((u >> 4) & 0xf) as usize] as char);
                dst.push(HEX[(u & 0xf) as usize] as char);
            }
            0xdc00..=0xdfff => {
                dst.push_str("\\u");
                dst.push(HEX[((u >> 12) & 0xf) as usize] as char);
                dst.push(HEX[((u >> 8) & 0xf) as usize] as char);
                dst.push(HEX[((u >> 4) & 0xf) as usize] as char);
                dst.push(HEX[(u & 0xf) as usize] as char);
            }
            _ => {
                if let Some(ch) = char::from_u32(u as u32) {
                    dst.push(ch);
                }
            }
        }
        i += 1;
    }
}

fn push_json_quoted_raw(dst: &mut String, raw: &str) {
    dst.push('"');
    push_json_str_body_raw(dst, raw);
    dst.push('"');
}

fn push_json_quoted(dst: &mut String, s: &str) {
    dst.push('"');
    push_json_str_body(dst, s);
    dst.push('"');
}

fn push_json_str_arr(dst: &mut String, xs: &[String]) {
    dst.push('[');
    for (i, s) in xs.iter().enumerate() {
        if i > 0 {
            dst.push(',');
        }
        push_json_quoted(dst, s);
    }
    dst.push(']');
}

fn push_json_int_arr(dst: &mut String, xs: &[i64]) {
    dst.push('[');
    for (i, &n) in xs.iter().enumerate() {
        if i > 0 {
            dst.push(',');
        }
        push_i64(dst, n);
    }
    dst.push(']');
}

pub fn escapeJsonString(s: &RawString) -> String {
    let raw = s.as_str();
    if raw.is_ascii() && !raw.bytes().any(|c| c < 0x20 || c == b'"' || c == b'\\') {
        return raw.to_owned();
    }
    let mut out = String::with_capacity(raw.len() + 8);
    push_json_str_body_raw(&mut out, raw);
    out
}

pub fn joinStrings(sep: &str, xs: &[String]) -> String {
    xs.join(sep)
}

pub fn joinInts(sep: &str, xs: &[i64]) -> String {
    if xs.is_empty() {
        return String::new();
    }
    let mut out = String::with_capacity(xs.len() * 4);
    let _ = write!(out, "{}", xs[0]);
    for &x in &xs[1..] {
        out.push_str(sep);
        let _ = write!(out, "{x}");
    }
    out
}

pub struct LineBuf {
    lines: Vec<String>,
}

pub fn mkLineBuf(s: &str) -> LineBuf {
    LineBuf {
        lines: s.split('\n').map(|l| l.to_owned()).collect(),
    }
}

pub fn lineBufLen(b: &LineBuf) -> i64 {
    b.lines.len() as i64
}

pub fn lineBufAt(idx: i64, b: &LineBuf) -> Cow<'_, str> {
    if idx < 0 || (idx as usize) >= b.lines.len() {
        return Cow::Borrowed("");
    }
    Cow::Borrowed(b.lines[idx as usize].as_str())
}

pub fn splitLines(s: &str) -> Vec<String> {
    s.split('\n').map(|p| p.to_owned()).collect()
}

pub fn escapeLine(s: &str) -> Cow<'_, str> {
    if !s.bytes().any(|c| matches!(c, b'\\' | b'\n' | b'\r')) {
        return Cow::Borrowed(s);
    }
    let mut out = String::with_capacity(s.len() + 8);
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            c => out.push(c),
        }
    }
    Cow::Owned(out)
}

pub fn unescapeLine(s: &str) -> Cow<'_, str> {
    if !s.contains('\\') {
        return Cow::Borrowed(s);
    }
    let mut out = String::with_capacity(s.len());
    let mut chars = s.chars();
    while let Some(c) = chars.next() {
        if c == '\\' {
            if let Some(n) = chars.next() {
                match n {
                    'n' => out.push('\n'),
                    'r' => out.push('\r'),
                    '\\' => out.push('\\'),
                    other => {
                        out.push('\\');
                        out.push(other);
                    }
                }
            } else {
                out.push('\\');
            }
        } else {
            out.push(c);
        }
    }
    Cow::Owned(out)
}

pub fn sha256Hex(s: &str) -> String {
    let sum = Sha256::digest(s.as_bytes());
    hex::encode(sum)
}

// -----------------------------------------------------------------------------
// TypeTableBuf (hash-consed TAST type table with pointer-identity cache)
// -----------------------------------------------------------------------------

struct TypeTableInner {
    by_json: FxHashMap<String, i64>,
    by_key: FxHashMap<usize, (Value, i64)>,
    items: Vec<String>,
    scratch: String,
}

impl TypeTableInner {
    fn intern_scratch(&mut self, v: Value) -> i64 {
        let id = if let Some(&existing) = self.by_json.get(self.scratch.as_str()) {
            existing
        } else {
            let id = self.items.len() as i64;
            let s = self.scratch.clone();
            self.by_json.insert(s.clone(), id);
            self.items.push(s);
            id
        };
        if let Some(ptr_id) = v.ptr_identity() {
            self.by_key.insert(ptr_id, (v, id));
        }
        id
    }
}

pub struct TypeTableBuf {
    inner: SpinLock<TypeTableInner>,
}

pub fn newTypeTable(cap_hint: i64) -> Arc<TypeTableBuf> {
    let cap = cap_hint.max(16) as usize;
    Arc::new(TypeTableBuf {
        inner: SpinLock::new(TypeTableInner {
            by_json: FxHashMap::with_capacity_and_hasher(cap, Default::default()),
            by_key: FxHashMap::with_capacity_and_hasher(cap, Default::default()),
            items: Vec::with_capacity(cap),
            scratch: String::with_capacity(256),
        }),
    })
}

pub fn ttLookupPtr(tb: &TypeTableBuf, v: &Value) -> i64 {
    let Some(ptr_id) = v.ptr_identity() else {
        return -1;
    };
    let st = tb.inner.lock();
    st.by_key.get(&ptr_id).map_or(-1, |&(_, id)| id)
}

pub fn ttIntern(tb: &TypeTableBuf, v: Value, json: &str) -> i64 {
    let mut st = tb.inner.lock();
    let id = if let Some(&existing) = st.by_json.get(json) {
        existing
    } else {
        let id = st.items.len() as i64;
        let s = json.to_owned();
        st.by_json.insert(s.clone(), id);
        st.items.push(s);
        id
    };
    if let Some(ptr_id) = v.ptr_identity() {
        st.by_key.insert(ptr_id, (v, id));
    }
    id
}

pub fn ttInternNamed(tb: &TypeTableBuf, v: Value, prefix: &str, s: &str) -> i64 {
    let mut st = tb.inner.lock();
    st.scratch.clear();
    st.scratch.push_str(prefix);
    let mut sc = std::mem::take(&mut st.scratch);
    push_json_quoted(&mut sc, s);
    sc.push('}');
    st.scratch = sc;
    st.intern_scratch(v)
}

pub fn ttInternUnary(tb: &TypeTableBuf, v: Value, prefix: &str, id: i64) -> i64 {
    let mut st = tb.inner.lock();
    st.scratch.clear();
    st.scratch.push_str(prefix);
    let mut sc = std::mem::take(&mut st.scratch);
    push_i64(&mut sc, id);
    sc.push('}');
    st.scratch = sc;
    st.intern_scratch(v)
}

pub fn ttInternAdt(tb: &TypeTableBuf, v: Value, fqn: &[String], args: &[i64]) -> i64 {
    let mut st = tb.inner.lock();
    let mut sc = std::mem::take(&mut st.scratch);
    sc.clear();
    sc.push_str(r#"{"type":"Adt","fqn":"#);
    push_json_str_arr(&mut sc, fqn);
    sc.push_str(r#","args":"#);
    push_json_int_arr(&mut sc, args);
    sc.push('}');
    st.scratch = sc;
    st.intern_scratch(v)
}

pub fn ttInternTypeApp(tb: &TypeTableBuf, v: Value, cid: i64, args: &[i64]) -> i64 {
    let mut st = tb.inner.lock();
    let mut sc = std::mem::take(&mut st.scratch);
    sc.clear();
    sc.push_str(r#"{"type":"TypeApp","constructor":"#);
    push_i64(&mut sc, cid);
    sc.push_str(r#","args":"#);
    push_json_int_arr(&mut sc, args);
    sc.push('}');
    st.scratch = sc;
    st.intern_scratch(v)
}

pub fn ttInternFunc(tb: &TypeTableBuf, v: Value, args: &[i64], ret_id: i64) -> i64 {
    let mut st = tb.inner.lock();
    let mut sc = std::mem::take(&mut st.scratch);
    sc.clear();
    sc.push_str(r#"{"type":"Func","args":"#);
    push_json_int_arr(&mut sc, args);
    sc.push_str(r#","ret":"#);
    push_i64(&mut sc, ret_id);
    sc.push('}');
    st.scratch = sc;
    st.intern_scratch(v)
}

pub fn ttInternRow(
    tb: &TypeTableBuf,
    v: Value,
    labels: &[String],
    type_ids: &[i64],
    tail_id: i64,
) -> i64 {
    let mut st = tb.inner.lock();
    let mut sc = std::mem::take(&mut st.scratch);
    sc.clear();
    sc.push_str(r#"{"type":"Row","fields":["#);
    let n = labels.len().min(type_ids.len());
    for i in 0..n {
        if i > 0 {
            sc.push(',');
        }
        sc.push_str(r#"{"label":"#);
        push_json_quoted(&mut sc, &labels[i]);
        sc.push_str(r#","type":"#);
        push_i64(&mut sc, type_ids[i]);
        sc.push('}');
    }
    sc.push_str(r#"],"tail":"#);
    if tail_id < 0 {
        sc.push_str("null}");
    } else {
        push_i64(&mut sc, tail_id);
        sc.push('}');
    }
    st.scratch = sc;
    st.intern_scratch(v)
}

pub fn ttInternForAll(tb: &TypeTableBuf, v: Value, vars: &[String], body_id: i64) -> i64 {
    let mut st = tb.inner.lock();
    let mut sc = std::mem::take(&mut st.scratch);
    sc.clear();
    sc.push_str(r#"{"type":"ForAll","vars":"#);
    push_json_str_arr(&mut sc, vars);
    sc.push_str(r#","body":"#);
    push_i64(&mut sc, body_id);
    sc.push('}');
    st.scratch = sc;
    st.intern_scratch(v)
}

pub fn ttInternTypeLam(tb: &TypeTableBuf, v: Value, vars: &[String], body_id: i64) -> i64 {
    let mut st = tb.inner.lock();
    let mut sc = std::mem::take(&mut st.scratch);
    sc.clear();
    sc.push_str(r#"{"type":"TypeLam","vars":"#);
    push_json_str_arr(&mut sc, vars);
    sc.push_str(r#","body":"#);
    push_i64(&mut sc, body_id);
    sc.push('}');
    st.scratch = sc;
    st.intern_scratch(v)
}

pub fn ttFormatConstraint(fqn: &[String], args: &[i64]) -> String {
    let mut out = String::with_capacity(64);
    out.push_str(r#"{"fqn":"#);
    push_json_str_arr(&mut out, fqn);
    out.push_str(r#","args":"#);
    push_json_int_arr(&mut out, args);
    out.push('}');
    out
}

pub fn ttInternConstrained(tb: &TypeTableBuf, v: Value, cs: &[String], body_id: i64) -> i64 {
    let mut st = tb.inner.lock();
    let mut sc = std::mem::take(&mut st.scratch);
    sc.clear();
    sc.push_str(r#"{"type":"ConstrainedType","constraints":["#);
    for (i, c) in cs.iter().enumerate() {
        if i > 0 {
            sc.push(',');
        }
        sc.push_str(c);
    }
    sc.push_str(r#"],"body":"#);
    push_i64(&mut sc, body_id);
    sc.push('}');
    st.scratch = sc;
    st.intern_scratch(v)
}

pub fn ttSeq(tb: Arc<TypeTableBuf>, _n: i64) -> Arc<TypeTableBuf> {
    tb
}

pub fn ttEntriesJson(tb: &TypeTableBuf) -> String {
    let st = tb.inner.lock();
    if st.items.is_empty() {
        return "[]".to_owned();
    }
    let total: usize = 2 + st.items.len() - 1 + st.items.iter().map(|s| s.len()).sum::<usize>();
    let mut out = String::with_capacity(total);
    out.push('[');
    for (i, s) in st.items.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push_str(s);
    }
    out.push(']');
    out
}

// -----------------------------------------------------------------------------
// PtrMemo & StrInterner
// -----------------------------------------------------------------------------

struct PtrMemoInner {
    small: Vec<(usize, Value, Value)>,
    map: Option<FxHashMap<usize, (Value, Value)>>,
}

pub struct PtrMemo {
    inner: SpinLock<PtrMemoInner>,
}

pub fn newPtrMemo(_cap: i64) -> PtrMemo {
    PtrMemo {
        inner: SpinLock::new(PtrMemoInner {
            small: Vec::with_capacity(4),
            map: None,
        }),
    }
}

pub fn ptrMemoApply(m: &PtrMemo, f: Func1<Value, Value>, v: Value) -> Value {
    let Some(id) = v.ptr_identity() else {
        return f(v);
    };
    {
        let st = m.inner.lock();
        if let Some(ref mp) = st.map {
            if let Some((_, val)) = mp.get(&id) {
                return val.clone();
            }
        } else {
            for (k, _, val) in &st.small {
                if *k == id {
                    return val.clone();
                }
            }
        }
    }
    let res = f(v.clone());
    let mut st = m.inner.lock();
    if let Some(ref mut mp) = st.map {
        mp.insert(id, (v, res.clone()));
        return res;
    }
    for (k, _, val) in &mut st.small {
        if *k == id {
            *val = res.clone();
            return res;
        }
    }
    if st.small.len() < 4 {
        st.small.push((id, v, res.clone()));
        return res;
    }
    let mut mp = FxHashMap::with_capacity_and_hasher(8, Default::default());
    for (k, kv, vv) in st.small.drain(..) {
        mp.insert(k, (kv, vv));
    }
    mp.insert(id, (v, res.clone()));
    st.map = Some(mp);
    res
}

pub struct StrInterner {
    by_str: SpinLock<Option<FxHashMap<String, String>>>,
    cap_hint: usize,
}

pub fn newStrInterner(cap_hint: i64) -> StrInterner {
    let cap = cap_hint.max(16) as usize;
    StrInterner {
        by_str: SpinLock::new(None),
        cap_hint: cap,
    }
}

pub fn strIntern(m: &StrInterner, s: &str) -> String {
    let mut slot = m.by_str.lock();
    let map = slot.get_or_insert_with(|| FxHashMap::with_capacity_and_hasher(m.cap_hint, Default::default()));
    if let Some(id) = map.get(s) {
        return id.clone();
    }
    let mut id = String::with_capacity(8);
    id.push('#');
    push_i64(&mut id, map.len() as i64);
    map.insert(s.to_owned(), id.clone());
    id
}

// -----------------------------------------------------------------------------
// StrBuf (zero-lock fast path via Arc::get_mut when uniquely owned)
// -----------------------------------------------------------------------------

struct StrBufInner {
    sb: String,
    lines: usize,
}

pub struct StrBuf {
    inner: SpinLock<StrBufInner>,
}

#[inline(always)]
fn with_sb<F: FnOnce(&mut StrBufInner)>(b: &mut Arc<StrBuf>, f: F) {
    if let Some(owned) = Arc::get_mut(b) {
        f(owned.inner.get_mut());
    } else {
        let mut g = b.inner.lock();
        f(&mut g);
    }
}

pub fn newStrBuf(cap_hint: i64) -> Arc<StrBuf> {
    let cap = cap_hint.max(0) as usize;
    Arc::new(StrBuf {
        inner: SpinLock::new(StrBufInner {
            sb: String::with_capacity(cap),
            lines: 0,
        }),
    })
}

pub fn sbWrite(mut b: Arc<StrBuf>, s: &str) -> Arc<StrBuf> {
    with_sb(&mut b, |st| st.sb.push_str(s));
    b
}

pub fn sbWriteInt(mut b: Arc<StrBuf>, n: i64) -> Arc<StrBuf> {
    with_sb(&mut b, |st| push_i64(&mut st.sb, n));
    b
}

pub fn sbWriteJsonStr(mut b: Arc<StrBuf>, s: &RawString) -> Arc<StrBuf> {
    with_sb(&mut b, |st| push_json_quoted_raw(&mut st.sb, s.as_str()));
    b
}

pub fn sbWriteJsonStrArray(mut b: Arc<StrBuf>, xs: &[String]) -> Arc<StrBuf> {
    with_sb(&mut b, |st| push_json_str_arr(&mut st.sb, xs));
    b
}

pub fn sbWriteJsonIntArray(mut b: Arc<StrBuf>, xs: &[i64]) -> Arc<StrBuf> {
    with_sb(&mut b, |st| push_json_int_arr(&mut st.sb, xs));
    b
}

pub fn sbWriteTypeTable(mut b: Arc<StrBuf>, tb: &TypeTableBuf) -> Arc<StrBuf> {
    let t = tb.inner.lock();
    with_sb(&mut b, |st| {
        st.sb.push('[');
        for (i, s) in t.items.iter().enumerate() {
            if i > 0 {
                st.sb.push(',');
            }
            st.sb.push_str(s);
        }
        st.sb.push(']');
    });
    b
}

pub fn sbReset(mut b: Arc<StrBuf>) -> Arc<StrBuf> {
    with_sb(&mut b, |st| {
        st.sb.clear();
        st.lines = 0;
    });
    b
}

pub fn sbWriteLine(mut b: Arc<StrBuf>, s: &str) -> Arc<StrBuf> {
    with_sb(&mut b, |st| {
        if st.lines > 0 {
            st.sb.push('\n');
        }
        st.sb.push_str(s);
        st.lines += 1;
    });
    b
}

pub fn sbWriteEscapedLine(mut b: Arc<StrBuf>, s: &str) -> Arc<StrBuf> {
    with_sb(&mut b, |st| {
        if st.lines > 0 {
            st.sb.push('\n');
        }
        st.lines += 1;
        if !s.bytes().any(|c| matches!(c, b'\\' | b'\n' | b'\r' | b'\t')) {
            st.sb.push_str(s);
            return;
        }
        for ch in s.chars() {
            match ch {
                '\\' => st.sb.push_str("\\\\"),
                '\n' => st.sb.push_str("\\n"),
                '\r' => st.sb.push_str("\\r"),
                '\t' => st.sb.push_str("\\t"),
                c => st.sb.push(c),
            }
        }
    });
    b
}

pub fn sbWriteIntLine(mut b: Arc<StrBuf>, n: i64) -> Arc<StrBuf> {
    with_sb(&mut b, |st| {
        if st.lines > 0 {
            st.sb.push('\n');
        }
        push_i64(&mut st.sb, n);
        st.lines += 1;
    });
    b
}

pub fn sbFinish(b: &StrBuf) -> String {
    b.inner.lock().sb.clone()
}

// -----------------------------------------------------------------------------
// Code points & Unicode classification
// -----------------------------------------------------------------------------

fn raw_to_code_points(raw: &str) -> Vec<u32> {
    let units: Vec<u16> = raw.chars().map(purust_core::purust_char_to_code_unit).collect();
    let mut cps = Vec::with_capacity(units.len());
    let mut i = 0;
    while i < units.len() {
        let u = units[i] as u32;
        if (0xD800..=0xDBFF).contains(&u) && i + 1 < units.len() {
            let lo = units[i + 1] as u32;
            if (0xDC00..=0xDFFF).contains(&lo) {
                cps.push(0x10000 + ((u - 0xD800) << 10) + (lo - 0xDC00));
                i += 2;
                continue;
            }
        }
        cps.push(u);
        i += 1;
    }
    cps
}

fn encode_cps_to_raw(cps: &[u32]) -> RawString {
    let mut out = String::with_capacity(cps.len() * 2);
    for &cp in cps {
        if cp <= 0xFFFF {
            out.push(purust_core::purust_char_from_code_unit(cp as u16));
        } else if let Some(ch) = char::from_u32(cp) {
            let mut buf = [0u16; 2];
            for &mut u in ch.encode_utf16(&mut buf) {
                out.push(purust_core::purust_char_from_code_unit(u));
            }
        }
    }
    RawString::from(out)
}

pub fn stringToCodePoints(s: &RawString) -> Vec<i64> {
    let raw = s.as_str();
    if raw.is_ascii() {
        return raw.as_bytes().iter().map(|&b| b as i64).collect();
    }
    raw_to_code_points(raw).into_iter().map(|c| c as i64).collect()
}

pub fn codePointAt(idx: i64, cps: &[i64]) -> i64 {
    if idx < 0 || (idx as usize) >= cps.len() {
        return -1;
    }
    cps[idx as usize]
}

pub fn sliceCodePoints(start: i64, end: i64, cps: &[i64]) -> RawString {
    let n = cps.len() as i64;
    let st = start.max(0) as usize;
    let en = end.min(n) as usize;
    if st >= en {
        return RawString::from(String::new());
    }
    let sub = &cps[st..en];
    if sub.iter().all(|&cp| (0..0x80).contains(&cp)) {
        let bytes: Vec<u8> = sub.iter().map(|&cp| cp as u8).collect();
        return RawString::from(unsafe { String::from_utf8_unchecked(bytes) });
    }
    let mut u32s = Vec::with_capacity(sub.len());
    let mut i = 0;
    while i < sub.len() {
        let cp = sub[i];
        if (0xD800..=0xDBFF).contains(&cp) && i + 1 < sub.len() {
            let next = sub[i + 1];
            if (0xDC00..=0xDFFF).contains(&next) {
                u32s.push((0x10000 + ((cp - 0xD800) << 10) + (next - 0xDC00)) as u32);
                i += 2;
                continue;
            }
        }
        u32s.push(cp.max(0) as u32);
        i += 1;
    }
    encode_cps_to_raw(&u32s)
}

pub fn codePointsToString(cps: &[i64]) -> RawString {
    sliceCodePoints(0, cps.len() as i64, cps)
}

pub struct NativeCodePoints {
    ascii: Option<String>,
    cps: Vec<u32>,
}

pub fn newNativeCodePoints(s: &RawString) -> NativeCodePoints {
    let raw = s.as_str();
    if raw.is_ascii() {
        return NativeCodePoints {
            ascii: Some(raw.to_owned()),
            cps: Vec::new(),
        };
    }
    NativeCodePoints {
        ascii: None,
        cps: raw_to_code_points(raw),
    }
}

pub fn nativeCodePointsArray(ncp: &NativeCodePoints) -> Vec<i64> {
    if let Some(ref s) = ncp.ascii {
        s.as_bytes().iter().map(|&b| b as i64).collect()
    } else {
        ncp.cps.iter().map(|&c| c as i64).collect()
    }
}

pub fn nativeCodePointsSlice(ncp: &NativeCodePoints, start: i64, end: i64) -> RawString {
    let n = if let Some(ref s) = ncp.ascii {
        s.len() as i64
    } else {
        ncp.cps.len() as i64
    };
    let st = start.max(0) as usize;
    let en = end.min(n) as usize;
    if st >= en {
        return RawString::from(String::new());
    }
    if let Some(ref s) = ncp.ascii {
        RawString::from(s[st..en].to_owned())
    } else {
        encode_cps_to_raw(&ncp.cps[st..en])
    }
}

pub fn isUnicodeLower(cp: i64) -> bool {
    let Some(ch) = char::from_u32(cp as u32) else { return false; };
    matches!(
        get_general_category(ch),
        GeneralCategory::LowercaseLetter
            | GeneralCategory::ModifierLetter
            | GeneralCategory::OtherLetter
    )
}

pub fn isUnicodeUpper(cp: i64) -> bool {
    let Some(ch) = char::from_u32(cp as u32) else { return false; };
    matches!(
        get_general_category(ch),
        GeneralCategory::UppercaseLetter | GeneralCategory::TitlecaseLetter
    )
}

pub fn isUnicodeOp(cp: i64) -> bool {
    let Some(ch) = char::from_u32(cp as u32) else { return false; };
    matches!(
        get_general_category(ch),
        GeneralCategory::MathSymbol
            | GeneralCategory::CurrencySymbol
            | GeneralCategory::ModifierSymbol
            | GeneralCategory::OtherSymbol
            | GeneralCategory::ConnectorPunctuation
            | GeneralCategory::DashPunctuation
            | GeneralCategory::OpenPunctuation
            | GeneralCategory::ClosePunctuation
            | GeneralCategory::InitialPunctuation
            | GeneralCategory::FinalPunctuation
            | GeneralCategory::OtherPunctuation
    )
}

// -----------------------------------------------------------------------------
// Parallel map, DAG planner, Kahn topoSort, ancestors, runDag
// -----------------------------------------------------------------------------

pub fn parMap(f: Func1<Value, Value>, xs: &[Value]) -> Vec<Value> {
    let t0 = Instant::now();
    let n = xs.len();
    if n == 0 {
        return Vec::new();
    }
    if n == 1 || IN_SUB_POOL.with(|c| c.get()) {
        return xs.iter().map(|x| f(x.clone())).collect();
    }
    if IN_MU_POOL.with(|c| c.get()) {
        let pool = MuWorkerPool::global();
        let active = ACTIVE_DAG_WORKERS.load(Ordering::Relaxed);
        let idle = pool.num_workers.saturating_sub(active);
        if idle == 0 {
            return xs.iter().map(|x| f(x.clone())).collect();
        }
        let sub = SubWorkerPool::global();
        let helper_count = idle.min(n - 1).min(sub.num_workers);
        struct SubBatch {
            xs: Vec<Value>,
            f: Func1<Value, Value>,
            next: AtomicUsize,
            out: Vec<Mutex<Option<Value>>>,
            remaining: Mutex<usize>,
            done_cv: Condvar,
        }
        let batch = Arc::new(SubBatch {
            xs: xs.to_vec(),
            f,
            next: AtomicUsize::new(0),
            out: (0..n).map(|_| Mutex::new(None)).collect(),
            remaining: Mutex::new(helper_count),
            done_cv: Condvar::new(),
        });
        fn drain(b: &SubBatch) {
            let n = b.xs.len();
            loop {
                let i = b.next.fetch_add(1, Ordering::Relaxed);
                if i >= n {
                    return;
                }
                let val = (b.f)(b.xs[i].clone());
                *b.out[i].lock().unwrap() = Some(val);
            }
        }
        for _ in 0..helper_count {
            let b = batch.clone();
            sub.push(Box::new(move || {
                drain(&b);
                let mut rem = b.remaining.lock().unwrap();
                *rem -= 1;
                if *rem == 0 {
                    b.done_cv.notify_one();
                }
            }));
        }
        drain(&batch);
        {
            let mut rem = batch.remaining.lock().unwrap();
            while *rem > 0 {
                rem = batch.done_cv.wait(rem).unwrap();
            }
        }
        return batch
            .out
            .iter()
            .map(|slot| slot.lock().unwrap().take().unwrap())
            .collect();
    }
    let out = parallel_map_idx(n, 1, 64, Some(32 * 1024 * 1024), |i| f(xs[i].clone()));
    mu_log_timing(&format!("ParMap({n})"), t0.elapsed());
    out
}

fn alloc_reverse_csr(rev_count: &[i32]) -> (Vec<i32>, Vec<i32>, Vec<i32>) {
    let n = rev_count.len();
    let mut rev_offs = vec![0i32; n + 1];
    for i in 0..n {
        rev_offs[i + 1] = rev_offs[i] + rev_count[i];
    }
    let rev_flat = vec![0i32; rev_offs[n] as usize];
    let cursor = rev_offs[..n].to_vec();
    (rev_offs, rev_flat, cursor)
}

fn heap_push<F: Fn(usize, usize) -> bool>(heap: &mut Vec<usize>, node: usize, better: &F) {
    heap.push(node);
    let mut i = heap.len() - 1;
    while i > 0 {
        let p = (i - 1) >> 1;
        if !better(heap[i], heap[p]) {
            break;
        }
        heap.swap(p, i);
        i = p;
    }
}

fn heap_pop<F: Fn(usize, usize) -> bool>(heap: &mut Vec<usize>, better: &F) -> usize {
    let top = heap[0];
    let last = heap.pop().unwrap();
    if !heap.is_empty() {
        heap[0] = last;
        let mut i = 0;
        let sz = heap.len();
        loop {
            let l = 2 * i + 1;
            if l >= sz {
                break;
            }
            let mut best = l;
            let r = l + 1;
            if r < sz && better(heap[r], heap[l]) {
                best = r;
            }
            if !better(heap[best], heap[i]) {
                break;
            }
            heap.swap(i, best);
            i = best;
        }
    }
    top
}

pub fn topoSort(names: &[String], dep_offsets: &[i64], dep_flat: &[String]) -> Vec<i64> {
    let t0 = Instant::now();
    let n = names.len();
    if n == 0 {
        return Vec::new();
    }
    let mut name_to_idx: FxHashMap<&str, usize> =
        FxHashMap::with_capacity_and_hasher(n, Default::default());
    for (i, name) in names.iter().enumerate() {
        name_to_idx.insert(name.as_str(), i);
    }
    let mut indegree = vec![0i32; n];
    let mut rev_count = vec![0i32; n];
    let mut seen = vec![0i32; n];
    let mut local_deps = Vec::with_capacity(dep_flat.len());
    let mut local_offs = vec![0i32; n + 1];
    for i in 0..n {
        let stamp = (i + 1) as i32;
        seen[i] = stamp;
        let start = dep_offsets[i] as usize;
        let end = dep_offsets[i + 1] as usize;
        for dep_name in &dep_flat[start..end] {
            if let Some(&d_idx) = name_to_idx.get(dep_name.as_str()) {
                if seen[d_idx] != stamp {
                    seen[d_idx] = stamp;
                    local_deps.push(d_idx as i32);
                    indegree[i] += 1;
                    rev_count[d_idx] += 1;
                }
            }
        }
        local_offs[i + 1] = local_deps.len() as i32;
    }
    let (rev_offs, mut rev_flat, mut cursor) = alloc_reverse_csr(&rev_count);
    for i in 0..n {
        for k in local_offs[i]..local_offs[i + 1] {
            let d = local_deps[k as usize] as usize;
            rev_flat[cursor[d] as usize] = i as i32;
            cursor[d] += 1;
        }
    }
    let earlier = |a: usize, b: usize| names[a] < names[b];
    let mut ready = Vec::with_capacity(n);
    for i in 0..n {
        if indegree[i] == 0 {
            heap_push(&mut ready, i, &earlier);
        }
    }
    let mut order = Vec::with_capacity(n);
    while !ready.is_empty() {
        let u = heap_pop(&mut ready, &earlier);
        order.push(u as i64);
        for k in rev_offs[u]..rev_offs[u + 1] {
            let v = rev_flat[k as usize] as usize;
            indegree[v] -= 1;
            if indegree[v] == 0 {
                heap_push(&mut ready, v, &earlier);
            }
        }
    }
    mu_log_timing(&format!("TopoSort({n})"), t0.elapsed());
    if order.len() < n {
        return vec![-1];
    }
    order
}

pub fn buildDagPlan(names: &[String], dep_csvs: &[String]) -> DagPlan {
    let t0 = Instant::now();
    let n = names.len();
    if n == 0 {
        return DagPlan {
            order: Vec::new(),
            depOffsets: vec![0],
            depFlat: Vec::new(),
        };
    }
    let mut name_to_idx: FxHashMap<&str, usize> =
        FxHashMap::with_capacity_and_hasher(n, Default::default());
    for (i, name) in names.iter().enumerate() {
        name_to_idx.insert(name.as_str(), i);
    }
    let mut indegree = vec![0i32; n];
    let mut rev_count = vec![0i32; n];
    let mut seen = vec![0i32; n];
    let mut local_deps = Vec::with_capacity(n * 8);
    let mut local_offs = vec![0i32; n + 1];
    for i in 0..n {
        let stamp = (i + 1) as i32;
        seen[i] = stamp;
        for dep_name in dep_csvs[i].split(',') {
            if !dep_name.is_empty() {
                if let Some(&d_idx) = name_to_idx.get(dep_name) {
                    if seen[d_idx] != stamp {
                        seen[d_idx] = stamp;
                        local_deps.push(d_idx as i32);
                        indegree[i] += 1;
                        rev_count[d_idx] += 1;
                    }
                }
            }
        }
        local_offs[i + 1] = local_deps.len() as i32;
    }
    let (rev_offs, mut rev_flat, mut cursor) = alloc_reverse_csr(&rev_count);
    for i in 0..n {
        for k in local_offs[i]..local_offs[i + 1] {
            let d = local_deps[k as usize] as usize;
            rev_flat[cursor[d] as usize] = i as i32;
            cursor[d] += 1;
        }
    }
    let earlier = |a: usize, b: usize| names[a] < names[b];
    let mut ready = Vec::with_capacity(n);
    for i in 0..n {
        if indegree[i] == 0 {
            heap_push(&mut ready, i, &earlier);
        }
    }
    let mut order = Vec::with_capacity(n);
    let mut pos_in_order = vec![0i64; n];
    while !ready.is_empty() {
        let u = heap_pop(&mut ready, &earlier);
        pos_in_order[u] = order.len() as i64;
        order.push(u as i64);
        for k in rev_offs[u]..rev_offs[u + 1] {
            let v = rev_flat[k as usize] as usize;
            indegree[v] -= 1;
            if indegree[v] == 0 {
                heap_push(&mut ready, v, &earlier);
            }
        }
    }
    if order.len() < n {
        mu_log_timing(&format!("BuildDagPlan({n}) CYCLE"), t0.elapsed());
        return DagPlan {
            order: vec![-1],
            depOffsets: vec![0],
            depFlat: Vec::new(),
        };
    }
    let mut dag_offs = vec![0i64; n + 1];
    let mut dag_flat = Vec::with_capacity(local_deps.len());
    for new_idx in 0..n {
        let orig_idx = order[new_idx] as usize;
        for k in local_offs[orig_idx]..local_offs[orig_idx + 1] {
            dag_flat.push(pos_in_order[local_deps[k as usize] as usize]);
        }
        dag_offs[new_idx + 1] = dag_flat.len() as i64;
    }
    mu_log_timing(&format!("BuildDagPlan({n})"), t0.elapsed());
    DagPlan {
        order,
        depOffsets: dag_offs,
        depFlat: dag_flat,
    }
}

pub fn computeAncestors(dep_offsets: &[i64], dep_flat: &[i64], seeds: &[i64]) -> Vec<bool> {
    let n = dep_offsets.len().saturating_sub(1);
    if n == 0 {
        return Vec::new();
    }
    let mut visited = vec![false; n];
    let mut stack = Vec::with_capacity(seeds.len() * 2 + 16);
    for &s in seeds {
        if s >= 0 && (s as usize) < n && !visited[s as usize] {
            visited[s as usize] = true;
            stack.push(s as usize);
        }
    }
    while let Some(u) = stack.pop() {
        let start = dep_offsets[u] as usize;
        let end = dep_offsets[u + 1] as usize;
        for &d in &dep_flat[start..end] {
            if d >= 0 && (d as usize) < n && !visited[d as usize] {
                visited[d as usize] = true;
                stack.push(d as usize);
            }
        }
    }
    visited
}

pub fn runDag(
    _jobs: i64,
    dep_offsets: &[i64],
    dep_flat: &[i64],
    priorities: &[i64],
    init_env: Value,
    worker_fn: Func2<Value, i64, Value>,
    commit_fn: Func2<Value, Value, Value>,
    is_err_fn: Func1<Value, bool>,
) -> Vec<Value> {
    let t0 = Instant::now();
    let n = priorities.len();
    if n == 0 {
        return Vec::new();
    }
    let mut indegree = vec![0i32; n];
    let mut rev_count = vec![0i32; n];
    for i in 0..n {
        let start = dep_offsets[i] as usize;
        let end = dep_offsets[i + 1] as usize;
        indegree[i] = (end - start) as i32;
        for &d in &dep_flat[start..end] {
            rev_count[d as usize] += 1;
        }
    }
    let (rev_offs, mut rev_flat, mut cursor) = alloc_reverse_csr(&rev_count);
    for i in 0..n {
        let start = dep_offsets[i] as usize;
        let end = dep_offsets[i + 1] as usize;
        for &d in &dep_flat[start..end] {
            let du = d as usize;
            rev_flat[cursor[du] as usize] = i as i32;
            cursor[du] += 1;
        }
    }

    // Size-weighted critical-path priority: schedule nodes blocking the heaviest
    // downstream chains first. Input nodes are topologically ordered (dep < node).
    let mut cp_weight = vec![0i64; n];
    for i in (0..n).rev() {
        let mut max_w = 0i64;
        for k in rev_offs[i]..rev_offs[i + 1] {
            let w = cp_weight[rev_flat[k as usize] as usize];
            if w > max_w {
                max_w = w;
            }
        }
        cp_weight[i] = priorities[i].max(256) + max_w;
    }
    let higher = |a: usize, b: usize| cp_weight[a] > cp_weight[b];
    let mut ready = Vec::with_capacity(n);
    for i in 0..n {
        if indegree[i] == 0 {
            heap_push(&mut ready, i, &higher);
        }
    }

    let immortal = BATCH_IMMORTAL.load(Ordering::Relaxed);
    if immortal {
        purust_core::freeze_immortal(&init_env);
    }

    struct State {
        ready: Vec<usize>,
        indegree: Vec<i32>,
        shared_env: Value,
        results: Vec<Option<Value>>,
        remaining: usize,
        had_err: bool,
        first_err: Option<Value>,
    }

    let state = Mutex::new(State {
        ready,
        indegree,
        shared_env: init_env,
        results: (0..n).map(|_| None).collect(),
        remaining: n,
        had_err: false,
        first_err: None,
    });
    let cond = Condvar::new();
    let pool = MuWorkerPool::global();
    let workers = pool.num_workers.min(n);

    pool.run(workers, |_wid| {
        let higher_w = |a: usize, b: usize| cp_weight[a] > cp_weight[b];
        loop {
            let (node, snap) = {
                let mut g = state.lock().unwrap();
                while g.ready.is_empty() && g.remaining > 0 && !g.had_err {
                    g = cond.wait(g).unwrap();
                }
                if g.had_err || g.remaining == 0 {
                    return;
                }
                let node = heap_pop(&mut g.ready, &higher_w);
                let snap = g.shared_env.clone();
                (node, snap)
            };
            struct ActiveGuard;
            impl Drop for ActiveGuard {
                fn drop(&mut self) {
                    ACTIVE_DAG_WORKERS.fetch_sub(1, Ordering::Relaxed);
                }
            }
            ACTIVE_DAG_WORKERS.fetch_add(1, Ordering::Relaxed);
            let _active_guard = ActiveGuard;
            let res = worker_fn(snap, node as i64);
            drop(_active_guard);
            let is_err = is_err_fn(res.clone());
            let mut g = state.lock().unwrap();
            if is_err {
                if !g.had_err {
                    g.had_err = true;
                    g.first_err = Some(res);
                }
                cond.notify_all();
                return;
            }
            g.results[node] = Some(res.clone());
            let prev_env = std::mem::replace(&mut g.shared_env, Value::Unit);
            g.shared_env = commit_fn(res, prev_env);
            if immortal {
                purust_core::freeze_immortal(&g.shared_env);
            }
            g.remaining -= 1;
            let mut pushed = 0usize;
            for k in rev_offs[node]..rev_offs[node + 1] {
                let dep = rev_flat[k as usize] as usize;
                g.indegree[dep] -= 1;
                if g.indegree[dep] == 0 {
                    heap_push(&mut g.ready, dep, &higher_w);
                    pushed += 1;
                }
            }
            if g.remaining == 0 || pushed > 1 {
                cond.notify_all();
            } else if pushed == 1 {
                cond.notify_one();
            }
        }
    });

    mu_log_timing(&format!("RunDag({n})"), t0.elapsed());
    let st = state.into_inner().unwrap();
    if st.had_err {
        return vec![st.first_err.unwrap()];
    }
    st.results.into_iter().map(|v| v.unwrap()).collect()
}

// -----------------------------------------------------------------------------
// Glob expansion (parallelized across patterns, matching Host.go)
// -----------------------------------------------------------------------------

fn match_wildcard(pat: &str, text: &str) -> bool {
    glob::Pattern::new(pat)
        .map(|p| p.matches(text))
        .unwrap_or(false)
}

fn expand_one_glob(pat: &str) -> Vec<String> {
    if !pat.contains(['*', '?', '[']) {
        return vec![pat.to_owned()];
    }
    if let Some(idx) = pat.find("**") {
        let raw_prefix = &pat[..idx];
        let prefix = raw_prefix.trim_end_matches('/');
        let prefix = if prefix.is_empty() {
            if raw_prefix.starts_with('/') { "/" } else { "." }
        } else {
            prefix
        };
        let suffix = pat[idx + 2..].trim_start_matches('/');
        let has_slash = suffix.contains('/');
        let ext_suffix = if !has_slash
            && suffix.starts_with("*.")
            && !suffix[2..].contains(['*', '?', '['])
        {
            Some(&suffix[1..])
        } else {
            None
        };
        let Ok(real_root) = std::fs::canonicalize(prefix) else {
            return Vec::new();
        };
        let mut visited = HashSet::new();
        visited.insert(real_root);
        let mut matched = Vec::new();
        let mut stack = vec![PathBuf::from(prefix)];
        let root_path = Path::new(prefix);
        while let Some(dir) = stack.pop() {
            let Ok(rd) = std::fs::read_dir(&dir) else { continue; };
            for ent in rd.filter_map(Result::ok) {
                let Ok(ft) = ent.file_type() else { continue; };
                if ft.is_dir() {
                    stack.push(ent.path());
                    continue;
                }
                if ft.is_symlink() {
                    let full = ent.path();
                    let Ok(meta) = std::fs::metadata(&full) else { continue; };
                    if meta.is_dir() {
                        if let Ok(real_dir) = std::fs::canonicalize(&full) {
                            if visited.insert(real_dir) {
                                stack.push(full);
                            }
                        }
                        continue;
                    }
                    if !meta.is_file() {
                        continue;
                    }
                }
                let fname = ent.file_name();
                let base = fname.to_string_lossy();
                let ok = if suffix.is_empty() {
                    true
                } else if let Some(ext) = ext_suffix {
                    base.ends_with(ext)
                } else if !has_slash {
                    match_wildcard(suffix, &base)
                } else {
                    let full = ent.path();
                    let rel = full.strip_prefix(root_path).unwrap_or(&full);
                    let rel_s = rel.to_string_lossy().replace('\\', "/");
                    match_wildcard(suffix, &rel_s)
                        || rel_s
                            .match_indices('/')
                            .any(|(i, _)| match_wildcard(suffix, &rel_s[i + 1..]))
                };
                if ok {
                    matched.push(ent.path().to_string_lossy().into_owned());
                }
            }
        }
        matched.sort();
        return matched;
    }
    if let Ok(paths) = glob::glob(pat) {
        let mut ms: Vec<String> = paths
            .filter_map(Result::ok)
            .map(|p| p.to_string_lossy().into_owned())
            .collect();
        ms.sort();
        return ms;
    }
    Vec::new()
}

pub fn expandGlobs(patterns: &[String]) -> Vec<String> {
    let t0 = Instant::now();
    // Pre-expand 1 level of subdirectories for `**` globs so giant single-root
    // trees (like `b8x/src/**/*.purs`) distribute across all worker threads.
    let mut work: Vec<(usize, String)> = Vec::with_capacity(patterns.len() * 2);
    let mut direct: Vec<(usize, Vec<String>)> = Vec::new();
    for (pi, pat) in patterns.iter().enumerate() {
        if let Some(idx) = pat.find("**") {
            let raw_prefix = &pat[..idx];
            let prefix = raw_prefix.trim_end_matches('/');
            let suffix = pat[idx + 2..].trim_start_matches('/');
            let is_simple_ext = !prefix.is_empty()
                && !suffix.contains('/')
                && suffix.starts_with("*.")
                && !suffix[2..].contains(['*', '?', '[']);
            if is_simple_ext {
                let ext = &suffix[1..];
                if let Ok(rd) = std::fs::read_dir(prefix) {
                    let mut root_files = Vec::new();
                    let mut sub_pats = Vec::new();
                    for ent in rd.filter_map(Result::ok) {
                        let Ok(ft) = ent.file_type() else { continue; };
                        let p = ent.path();
                        if ft.is_dir() {
                            sub_pats.push(format!("{}/**/{suffix}", p.to_string_lossy()));
                        } else if ft.is_symlink() {
                            if let Ok(meta) = std::fs::metadata(&p) {
                                if meta.is_dir() {
                                    sub_pats.push(format!("{}/**/{suffix}", p.to_string_lossy()));
                                } else if meta.is_file() && ent.file_name().to_string_lossy().ends_with(ext) {
                                    root_files.push(p.to_string_lossy().into_owned());
                                }
                            }
                        } else if ent.file_name().to_string_lossy().ends_with(ext) {
                            root_files.push(p.to_string_lossy().into_owned());
                        }
                    }
                    if !root_files.is_empty() {
                        root_files.sort();
                        direct.push((pi, root_files));
                    }
                    sub_pats.sort();
                    for sp in sub_pats {
                        work.push((pi, sp));
                    }
                    continue;
                }
            }
        }
        work.push((pi, pat.clone()));
    }
    let lists = parallel_map_idx(work.len(), 2, 16, None, |i| expand_one_glob(&work[i].1));
    let mut by_pat: Vec<Vec<String>> = (0..patterns.len()).map(|_| Vec::new()).collect();
    for (pi, files) in direct {
        by_pat[pi].extend(files);
    }
    for ((pi, _), files) in work.into_iter().zip(lists) {
        by_pat[pi].extend(files);
    }
    for v in &mut by_pat {
        v.sort();
    }
    let total: usize = by_pat.iter().map(|v| v.len()).sum();
    let mut seen = HashSet::with_capacity(total);
    let mut out = Vec::with_capacity(total);
    for ms in by_pat {
        for m in ms {
            if seen.insert(m.clone()) {
                out.push(m);
            }
        }
    }
    mu_log_timing(&format!("ExpandGlobs({} -> {})", patterns.len(), out.len()), t0.elapsed());
    out
}
