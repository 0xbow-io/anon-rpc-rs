#[derive(Debug, Default, Clone, Copy)]
pub(crate) struct Usage {
    user_us: u64,
    system_us: u64,
    pub(crate) max_rss_bytes: u64,
    pub(crate) voluntary: u64,
    pub(crate) involuntary: u64,
}

#[cfg(target_os = "macos")]
fn max_rss_bytes(usage: &libc::rusage) -> u64 {
    count(usage.ru_maxrss)
}

#[cfg(target_os = "linux")]
fn max_rss_bytes(_usage: &libc::rusage) -> u64 {
    let status = std::fs::read_to_string("/proc/self/status").expect("this process's status");
    let kib = status
        .lines()
        .find_map(|line| line.strip_prefix("VmHWM:"))
        .and_then(|value| {
            value
                .trim()
                .trim_end_matches("kB")
                .trim()
                .parse::<u64>()
                .ok()
        })
        .expect("a resident peak since exec");
    kib * 1024
}

fn micros(time: libc::timeval) -> u64 {
    let seconds = u64::try_from(time.tv_sec).expect("a time since start");
    let micros = u64::try_from(time.tv_usec).expect("a fraction of a second");
    seconds * 1_000_000 + micros
}

fn count(value: libc::c_long) -> u64 {
    u64::try_from(value).expect("a count")
}

impl Usage {
    #[expect(
        unsafe_code,
        reason = "getrusage fills one struct rusage that it is given"
    )]
    pub(crate) fn read() -> Self {
        let mut usage = core::mem::MaybeUninit::<libc::rusage>::zeroed();
        // SAFETY: `usage` is one zeroed `struct rusage`, writable for the call.
        let done = unsafe { libc::getrusage(libc::RUSAGE_SELF, usage.as_mut_ptr()) };
        assert_eq!(done, 0, "getrusage reads this process");
        // SAFETY: zeroed bytes are a valid `struct rusage`, and the call filled it.
        let usage = unsafe { usage.assume_init() };
        Self {
            user_us: micros(usage.ru_utime),
            system_us: micros(usage.ru_stime),
            max_rss_bytes: max_rss_bytes(&usage),
            voluntary: count(usage.ru_nvcsw),
            involuntary: count(usage.ru_nivcsw),
        }
    }

    pub(crate) fn cpu_us(&self) -> u64 {
        self.user_us + self.system_us
    }

    pub(crate) fn line(&self) -> String {
        format!(
            "usage {} {} {} {} {}",
            self.user_us, self.system_us, self.max_rss_bytes, self.voluntary, self.involuntary
        )
    }

    pub(crate) fn parse(line: &str) -> Self {
        let values: Vec<u64> = line
            .split_whitespace()
            .skip(1)
            .map(|word| word.parse().expect("a count"))
            .collect();
        let [user_us, system_us, max_rss_bytes, voluntary, involuntary] = values[..] else {
            panic!("no usage line in {line:?}");
        };
        Self {
            user_us,
            system_us,
            max_rss_bytes,
            voluntary,
            involuntary,
        }
    }
}
