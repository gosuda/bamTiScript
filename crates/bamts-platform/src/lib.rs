//! Host facts and process observation.
//!
//! OS-specific reads live here so callers stay portable. A fact the host
//! cannot provide is [`UNAVAILABLE`] or a typed error, never a fabricated value.

use std::fmt;

#[cfg(any(target_os = "linux", test))]
mod linux;
#[cfg(any(target_os = "macos", test))]
mod macos;
#[cfg(any(target_os = "windows", test))]
mod windows;

/// Recorded for a fact this host does not have, such as a CPU governor on macOS.
pub const UNAVAILABLE: &str = "unavailable";

/// The file the Linux backend reads for the CPU governor. A host manifest
/// records it as the evidence source of its `governor` condition, so a test can
/// hold the manifest to the code that does the reading.
pub const LINUX_GOVERNOR_SOURCE: &str = "/sys/devices/system/cpu/cpu0/cpufreq/scaling_governor";

/// Why a host fact could not be read.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PlatformError {
    /// This host has no implementation of the named capability.
    Unsupported(&'static str),
    /// The host cannot find the process, which has exited or is exiting.
    ProcessGone(u32),
    /// The process shows no address space at this moment. It may be exiting,
    /// replacing its image with `exec` on macOS, or running on after its main
    /// thread exited on Linux. Only a later read can tell which.
    NoAddressSpace(u32),
    /// The host failed the read.
    Read { source: String, detail: String },
    /// The host answered in a shape the parser does not accept.
    Malformed { source: String, detail: String },
}

impl fmt::Display for PlatformError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Unsupported(what) => write!(formatter, "{what} is not available on this host"),
            Self::ProcessGone(pid) => write!(formatter, "process {pid} no longer exists"),
            Self::NoAddressSpace(pid) => {
                write!(formatter, "process {pid} has no address space right now")
            }
            Self::Read { source, detail } | Self::Malformed { source, detail } => {
                write!(formatter, "{source}: {detail}")
            }
        }
    }
}

impl std::error::Error for PlatformError {}

/// Facts that identify the machine, for matching a measurement host.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MachineFacts {
    /// Kernel release, such as `7.0.0-30-generic`.
    pub kernel_release: String,
    /// Kernel build version tail.
    pub kernel_version: String,
    /// CPU model name.
    pub cpu_model: String,
    /// Distinct physical sockets.
    pub sockets: u32,
    /// Physical cores per socket.
    pub cores_per_socket: u32,
    /// CPU microcode revision, or [`UNAVAILABLE`].
    pub microcode: String,
    /// CPU frequency governor, or the host's marker for none.
    pub governor: String,
    /// Total swap in KiB.
    pub swap_total_kib: u64,
}

/// How the calling thread is placed on the machine.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ThreadPlacement {
    /// CPUs the thread may run on, such as `0-19`, or [`UNAVAILABLE`].
    pub cpu_affinity: String,
    /// NUMA memory policy, or [`UNAVAILABLE`].
    pub memory_policy: String,
    /// NUMA memory nodes, or [`UNAVAILABLE`].
    pub memory_nodes: String,
}

/// Reads the facts that identify this machine.
///
/// # Errors
/// Returns [`PlatformError`] when this host has no implementation or the host
/// answers in a shape the reader does not accept.
pub fn machine_facts() -> Result<MachineFacts, PlatformError> {
    #[cfg(target_os = "linux")]
    {
        linux::machine_facts()
    }
    #[cfg(target_os = "macos")]
    {
        macos::machine_facts()
    }
    #[cfg(target_os = "windows")]
    {
        windows::machine_facts()
    }
    #[cfg(not(any(target_os = "linux", target_os = "macos", target_os = "windows")))]
    {
        Err(PlatformError::Unsupported("machine facts"))
    }
}

/// Reads how the calling thread is placed on this machine.
///
/// # Errors
/// Returns [`PlatformError`] when this host has no implementation or the host
/// answers in a shape the reader does not accept.
pub fn thread_placement() -> Result<ThreadPlacement, PlatformError> {
    #[cfg(target_os = "linux")]
    {
        linux::thread_placement()
    }
    #[cfg(target_os = "macos")]
    {
        macos::thread_placement()
    }
    #[cfg(target_os = "windows")]
    {
        windows::thread_placement()
    }
    #[cfg(not(any(target_os = "linux", target_os = "macos", target_os = "windows")))]
    {
        Err(PlatformError::Unsupported("thread placement"))
    }
}

/// The governor of CPU 0, or [`UNAVAILABLE`] on a host without one. A Linux host
/// that cannot say fails here, unlike [`MachineFacts::governor`], which identifies
/// a machine and tolerates the gap.
///
/// # Errors
/// Returns [`PlatformError`] when this host has no implementation or the host
/// fails the read.
pub fn cpu_governor() -> Result<String, PlatformError> {
    #[cfg(target_os = "linux")]
    {
        linux::cpu_governor()
    }
    #[cfg(any(target_os = "macos", target_os = "windows"))]
    {
        Ok(UNAVAILABLE.to_owned())
    }
    #[cfg(not(any(target_os = "linux", target_os = "macos", target_os = "windows")))]
    {
        Err(PlatformError::Unsupported("cpu governor"))
    }
}

/// Total swap in KiB.
///
/// # Errors
/// Returns [`PlatformError`] when this host has no implementation or the host
/// answers in a shape the reader does not accept.
pub fn swap_total_kib() -> Result<u64, PlatformError> {
    #[cfg(target_os = "linux")]
    {
        linux::swap_total_kib()
    }
    #[cfg(target_os = "macos")]
    {
        macos::swap_total_kib()
    }
    #[cfg(target_os = "windows")]
    {
        windows::swap_total_kib()
    }
    #[cfg(not(any(target_os = "linux", target_os = "macos", target_os = "windows")))]
    {
        Err(PlatformError::Unsupported("swap total"))
    }
}

/// The CPUs the calling thread may run on, such as `0-19`, or [`UNAVAILABLE`].
///
/// # Errors
/// Returns [`PlatformError`] when this host has no implementation or the host
/// answers in a shape the reader does not accept.
pub fn cpu_affinity() -> Result<String, PlatformError> {
    #[cfg(target_os = "linux")]
    {
        linux::cpu_affinity()
    }
    #[cfg(target_os = "macos")]
    {
        Ok(UNAVAILABLE.to_owned())
    }
    #[cfg(target_os = "windows")]
    {
        windows::cpu_affinity()
    }
    #[cfg(not(any(target_os = "linux", target_os = "macos", target_os = "windows")))]
    {
        Err(PlatformError::Unsupported("cpu affinity"))
    }
}

/// The CPUs that are online, as a kernel CPU list such as `0-19`.
///
/// # Errors
/// Returns [`PlatformError`] when this host has no implementation or the host
/// fails the read.
pub fn online_cpu_list() -> Result<String, PlatformError> {
    #[cfg(target_os = "linux")]
    {
        linux::online_cpu_list()
    }
    #[cfg(target_os = "macos")]
    {
        macos::online_cpu_list()
    }
    #[cfg(target_os = "windows")]
    {
        windows::online_cpu_list()
    }
    #[cfg(not(any(target_os = "linux", target_os = "macos", target_os = "windows")))]
    {
        Err(PlatformError::Unsupported("online CPU list"))
    }
}

/// The frequency governor of each online CPU, sorted. A host that has none,
/// such as macOS, reports a single [`UNAVAILABLE`].
///
/// # Errors
/// Returns [`PlatformError`] when this host has no implementation or the host
/// fails the read.
pub fn cpu_governors() -> Result<Vec<String>, PlatformError> {
    #[cfg(target_os = "linux")]
    {
        linux::cpu_governors()
    }
    #[cfg(any(target_os = "macos", target_os = "windows"))]
    {
        Ok(vec![UNAVAILABLE.to_owned()])
    }
    #[cfg(not(any(target_os = "linux", target_os = "macos", target_os = "windows")))]
    {
        Err(PlatformError::Unsupported("CPU governors"))
    }
}

/// The memory policy of this process as `numactl --show` reports it, or
/// [`UNAVAILABLE`] when the host or the tool does not say.
#[must_use]
pub fn numa_policy_mode() -> String {
    #[cfg(target_os = "linux")]
    {
        linux::numa_policy_mode()
    }
    #[cfg(not(target_os = "linux"))]
    {
        UNAVAILABLE.to_owned()
    }
}

/// The memory nodes this process is bound to. A host without NUMA nodes, such as
/// macOS, has none and returns an empty list. Windows binds a process to no subset
/// of its nodes, so it lists every node the host reports.
///
/// # Errors
/// Returns [`PlatformError`] when this host has no implementation or the host
/// fails the read.
pub fn numa_memory_nodes() -> Result<Vec<u32>, PlatformError> {
    #[cfg(target_os = "linux")]
    {
        linux::numa_memory_nodes()
    }
    #[cfg(target_os = "macos")]
    {
        Ok(Vec::new())
    }
    #[cfg(target_os = "windows")]
    {
        windows::numa_memory_nodes()
    }
    #[cfg(not(any(target_os = "linux", target_os = "macos", target_os = "windows")))]
    {
        Err(PlatformError::Unsupported("memory nodes"))
    }
}

/// One contiguous memory region of a process.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MemoryRegion {
    /// Names this region. Stable across samples of one address space.
    pub identity: String,
    /// Four characters: `r`, `w`, and `x`, each `-` when absent, then `p`.
    /// For example `r-xp`.
    pub permissions: String,
    /// The backing file, or `None` for anonymous memory.
    pub pathname: Option<String>,
}

/// Lists the memory regions of a process.
///
/// The read is not atomic. While a process execs or exits, a list can be partial
/// or mix its old and new images, so sample a changing process repeatedly. A
/// mapping that comes and goes between samples is not seen at all.
///
/// # Errors
/// Returns [`PlatformError::ProcessGone`] when the host cannot find the process
/// and [`PlatformError::NoAddressSpace`] when it has no regions at this moment.
/// Neither means a child can be reaped yet, so poll it rather than concluding
/// from one read, and do not block on it: after `NoAddressSpace` it may still be
/// running. Returns another [`PlatformError`] when this host has no
/// implementation or the host fails the read.
///
/// On Windows a region is a run of committed pages with one protection. Reserved
/// and free address space is left out, and a copy-on-write page counts as
/// writable. A file-backed region names its file as a DOS path, or as an NT path
/// when its device has no drive letter.
pub fn process_regions(pid: u32) -> Result<Vec<MemoryRegion>, PlatformError> {
    #[cfg(target_os = "linux")]
    {
        linux::process_regions(pid)
    }
    #[cfg(target_os = "macos")]
    {
        macos::process_regions(pid)
    }
    #[cfg(target_os = "windows")]
    {
        windows::process_regions(pid)
    }
    #[cfg(not(any(target_os = "linux", target_os = "macos", target_os = "windows")))]
    {
        let _ = pid;
        Err(PlatformError::Unsupported("process regions"))
    }
}

#[cfg(target_os = "linux")]
use linux::Window as WindowImpl;
#[cfg(target_os = "macos")]
use macos::Window as WindowImpl;
#[cfg(target_os = "windows")]
use windows::Window as WindowImpl;

/// A host with no peak-memory window cannot construct one.
#[cfg(not(any(target_os = "linux", target_os = "macos", target_os = "windows")))]
enum WindowImpl {}

#[cfg(not(any(target_os = "linux", target_os = "macos", target_os = "windows")))]
impl WindowImpl {
    fn start() -> Result<Self, PlatformError> {
        Err(PlatformError::Unsupported("peak memory window"))
    }

    fn finish(self) -> Result<u64, PlatformError> {
        match self {}
    }
}

/// Peak memory of a process since it started or last execed, in bytes.
///
/// This is the resident-set peak on Linux, the physical-footprint peak on macOS
/// and the peak working set on Windows.
///
/// # Errors
/// Returns [`PlatformError::ProcessGone`] when the host cannot find the process
/// and [`PlatformError::NoAddressSpace`] when it has no address space at this
/// moment. Returns another [`PlatformError`] when this host has no
/// implementation or the host fails the read.
///
/// To follow a child to its end, poll beside a `wait` until `ProcessGone`, which
/// comes only after the reap, and keep polling through `NoAddressSpace`. Linux
/// reads the main thread, so it reports that during an exit and for a process
/// running on after its main thread exited. macOS keeps answering with the
/// final peak until the reap. Windows answers [PlatformError::ProcessGone] as soon
/// as the process has exited, even while its parent still holds a handle to it,
/// because the host would otherwise keep answering until that handle closed.
pub fn peak_memory_bytes(pid: u32) -> Result<u64, PlatformError> {
    #[cfg(target_os = "linux")]
    {
        linux::peak_memory_bytes(pid)
    }
    #[cfg(target_os = "macos")]
    {
        macos::peak_memory_bytes(pid)
    }
    #[cfg(target_os = "windows")]
    {
        windows::peak_memory_bytes(pid)
    }
    #[cfg(not(any(target_os = "linux", target_os = "macos", target_os = "windows")))]
    {
        let _ = pid;
        Err(PlatformError::Unsupported("peak memory"))
    }
}

/// Reads the final peak memory in bytes without waiting for or reaping the child.
/// Returns `None` if its exit is not yet available. Call before reaping the child.
///
/// On Linux this is the wait resource accounting metric (`ru_maxrss` from the
/// exited child's resource usage, converted from KiB to bytes), which includes
/// waited-for descendants. It does not necessarily match `/proc` resident-set
/// samples exactly.
///
/// # Errors
/// Returns [`PlatformError::Unsupported`] outside 64-bit Linux,
/// [`PlatformError::ProcessGone`] if the child is no longer waitable, or another
/// [`PlatformError`] if the kernel read fails or returns an invalid report.
pub fn exited_child_peak_bytes(child: &std::process::Child) -> Result<Option<u64>, PlatformError> {
    #[cfg(all(target_os = "linux", target_pointer_width = "64"))]
    {
        linux::exited_child_peak_bytes(child)
    }
    #[cfg(not(all(target_os = "linux", target_pointer_width = "64")))]
    {
        let _ = child;
        Err(PlatformError::Unsupported("exited child peak memory"))
    }
}

/// Measures the peak memory of the current process across a span of work.
///
/// On Linux the host resets its high-water mark when the window starts, so
/// the result is exact. macOS has no public way to reset the peak, so the
/// window samples the process footprint every millisecond and a spike shorter
/// than that can be missed. Treat the macOS value as functional evidence, not
/// as a benchmark measurement.
///
/// Windows has no way to reset its peak working set either, so the window samples
/// it the same way and the same caveat applies.
///
/// Windows cannot overlap on Linux. Starting one resets a mark shared by the
/// whole process, which would lower the result of a window already open.
pub struct PeakWindow(WindowImpl);

impl PeakWindow {
    /// Starts measuring.
    ///
    /// # Errors
    /// Returns [`PlatformError`] when this host has no implementation or the
    /// host refuses to start the window.
    pub fn start() -> Result<Self, PlatformError> {
        WindowImpl::start().map(Self)
    }

    /// Stops measuring and returns the peak in bytes since [`PeakWindow::start`].
    ///
    /// # Errors
    /// Returns [`PlatformError`] when the host fails the final read.
    pub fn finish(self) -> Result<u64, PlatformError> {
        self.0.finish()
    }
}

/// Decodes what a console tool wrote to a pipe.
///
/// On Windows a tool such as `link.exe` writes in the OEM code page of the system,
/// so a path that is not ASCII is not UTF-8. Text that is valid UTF-8 stays as it
/// is. Other hosts write UTF-8, and what is not valid there is replaced.
#[must_use]
pub fn console_tool_text(bytes: &[u8]) -> String {
    #[cfg(target_os = "windows")]
    {
        windows::console_tool_text(bytes)
    }
    #[cfg(not(target_os = "windows"))]
    {
        String::from_utf8_lossy(bytes).into_owned()
    }
}

/// The Rust target triple of this host, in the form receipts record.
#[must_use]
pub fn host_triple() -> String {
    let environment = if cfg!(target_env = "musl") {
        "musl"
    } else if cfg!(target_env = "msvc") {
        "msvc"
    } else {
        "gnu"
    };
    match std::env::consts::OS {
        "linux" => format!("{}-unknown-linux-{environment}", std::env::consts::ARCH),
        "macos" => format!("{}-apple-darwin", std::env::consts::ARCH),
        "windows" => format!("{}-pc-windows-{environment}", std::env::consts::ARCH),
        os => format!("{}-unknown-{os}", std::env::consts::ARCH),
    }
}

#[cfg(test)]
mod peak_window_probe;

#[cfg(test)]
mod tests {
    use super::*;

    #[cfg(any(target_os = "linux", target_os = "macos", target_os = "windows"))]
    fn assert_peak_window_contract(measure: impl FnOnce()) {
        static SERIALIZE_LINUX_PEAK_WINDOWS: std::sync::Mutex<()> = std::sync::Mutex::new(());
        let _serial = SERIALIZE_LINUX_PEAK_WINDOWS
            .lock()
            .unwrap_or_else(|poison| poison.into_inner());
        match peak_window_probe::reset_denial() {
            Some((source, error)) => assert_eq!(
                PeakWindow::start().err(),
                Some(PlatformError::Read {
                    source: source.into(),
                    detail: error.to_string(),
                })
            ),
            None => measure(),
        }
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn a_window_does_not_count_an_earlier_peak() {
        assert_peak_window_contract(|| {
            const BYTES: usize = 64 * 1024 * 1024;
            let block = vec![1_u8; BYTES];
            assert_eq!(block.iter().filter(|byte| **byte == 1).count(), BYTES);
            drop(block);
            let peak = PeakWindow::start().unwrap().finish().unwrap();
            assert!(
                peak < BYTES as u64,
                "peak {peak} still includes the allocation made before the window"
            );
        });
    }

    #[cfg(any(target_os = "linux", target_os = "macos", target_os = "windows"))]
    #[test]
    fn a_touched_allocation_raises_the_peak_window() {
        assert_peak_window_contract(|| {
            const BYTES: usize = 64 * 1024 * 1024;
            const HOLD_FOR_SAMPLER: std::time::Duration = std::time::Duration::from_millis(150);
            let idle = PeakWindow::start().unwrap();
            let baseline = idle.finish().unwrap();

            let window = PeakWindow::start().unwrap();
            let live_allocation = vec![1_u8; BYTES];
            std::thread::sleep(HOLD_FOR_SAMPLER);
            assert_eq!(
                live_allocation.iter().filter(|byte| **byte == 1).count(),
                BYTES
            );
            drop(live_allocation);
            let peak = window.finish().unwrap();

            let margin = 16 * 1024 * 1024;
            assert!(
                peak >= baseline + (BYTES - margin) as u64,
                "peak {peak} did not rise from the idle {baseline} by the allocation"
            );
            assert!(peak >= BYTES as u64, "peak {peak} is below the allocation");
        });
    }

    #[cfg(any(target_os = "linux", target_os = "macos", target_os = "windows"))]
    #[test]
    fn the_process_peak_covers_its_current_footprint() {
        assert!(peak_memory_bytes(std::process::id()).unwrap() > 0);
    }

    #[cfg(all(target_os = "linux", target_pointer_width = "64"))]
    #[test]
    fn exited_child_peak_bytes_preserves_the_wait_status() {
        use std::io::{Read, Write};
        use std::os::fd::{AsFd, OwnedFd};
        use std::os::unix::net::UnixStream;
        use std::process::{Child, Command, Stdio};
        use std::time::{Duration, Instant};

        const PROBE: &str = "BAMTS_PLATFORM_EXITED_CHILD_PEAK_PROBE";
        const BYTES: usize = 16 * 1024 * 1024;
        const TIMEOUT: Duration = Duration::from_secs(5);

        fn resident_bytes() -> u64 {
            std::fs::read_to_string("/proc/self/status")
                .expect("read live resident set")
                .lines()
                .find_map(|line| line.strip_prefix("VmRSS:"))
                .and_then(|rss| rss.trim().strip_suffix(" kB"))
                .expect("VmRSS in KiB")
                .parse::<u64>()
                .expect("numeric VmRSS")
                * 1024
        }

        let allocation = u64::try_from(BYTES).expect("allocation fits in u64");
        if std::env::var(PROBE).as_deref() == Ok("allocate") {
            let stdin = std::io::stdin();
            let socket = stdin.as_fd().try_clone_to_owned().expect("clone stdin");
            let mut gate = UnixStream::from(socket);
            gate.set_read_timeout(Some(TIMEOUT))
                .expect("arm child watchdog for a blocking waitid");
            gate.set_write_timeout(Some(TIMEOUT))
                .expect("bound RSS report");
            let pages = vec![1_u8; BYTES];
            std::hint::black_box(&pages);
            let touched = resident_bytes();
            drop(pages);
            let released = resident_bytes();
            assert!(
                touched >= released + allocation / 2,
                "resident set did not fall after release: {touched} -> {released}"
            );
            assert!(
                touched >= allocation && released < allocation,
                "allocation not isolated: {touched} -> {released}"
            );
            gate.write_all(&released.to_ne_bytes()).expect("report RSS");
            assert_eq!(gate.read(&mut [0]).expect("wait for EOF"), 0);
            std::process::exit(37);
        }

        struct Reap(Child);
        impl Drop for Reap {
            fn drop(&mut self) {
                if matches!(self.0.try_wait(), Ok(None)) {
                    let _ = self.0.kill();
                    let started = Instant::now();
                    while started.elapsed() < TIMEOUT && matches!(self.0.try_wait(), Ok(None)) {
                        std::thread::yield_now();
                    }
                }
            }
        }

        let (mut gate, input) = UnixStream::pair().expect("probe socket");
        gate.set_read_timeout(Some(TIMEOUT))
            .expect("bound RSS wait");
        let mut probe = Reap(
            Command::new(std::env::current_exe().expect("test binary"))
                .args([
                    "--exact",
                    "tests::exited_child_peak_bytes_preserves_the_wait_status",
                ])
                .env(PROBE, "allocate")
                .stdin(Stdio::from(OwnedFd::from(input)))
                .stdout(Stdio::null())
                .spawn()
                .expect("start peak probe"),
        );
        let child = &mut probe.0;
        assert_eq!(exited_child_peak_bytes(child), Ok(None));
        let mut report = [0; 8];
        gate.read_exact(&mut report).expect("read post-release RSS");
        let released = u64::from_ne_bytes(report);
        assert_eq!(child.try_wait().expect("check live probe"), None);
        assert_eq!(exited_child_peak_bytes(child), Ok(None));
        drop(gate);

        let started = Instant::now();
        let peak = loop {
            if let Some(bytes) = exited_child_peak_bytes(child).expect("read child peak") {
                break bytes;
            }
            assert!(started.elapsed() < TIMEOUT, "no child exit report");
            std::thread::yield_now();
        };
        assert!(peak >= allocation);
        assert!(
            peak > released,
            "terminal peak {peak} reported the final resident set {released}"
        );
        assert_eq!(exited_child_peak_bytes(child), Ok(Some(peak)));
        let status = child.try_wait().expect("reap child").expect("child exited");
        assert_eq!(status.code(), Some(37));
        assert_eq!(
            exited_child_peak_bytes(child),
            Err(PlatformError::ProcessGone(child.id()))
        );
    }

    #[test]
    fn host_triple_matches_the_running_host() {
        let triple = host_triple();
        assert!(triple.starts_with(std::env::consts::ARCH), "{triple}");
        if cfg!(target_os = "macos") {
            assert_eq!(triple, format!("{}-apple-darwin", std::env::consts::ARCH));
        }
        if cfg!(target_os = "linux") {
            assert!(triple.contains("-unknown-linux-"), "{triple}");
        }
    }
}
