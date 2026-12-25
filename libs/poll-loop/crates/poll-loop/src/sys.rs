kernel_queue! {
    pub(crate) mod socket;
    pub(crate) use socket::open_stream;

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    #[expect(
        clippy::struct_excessive_bools,
        reason = "each flag is one bit of one kernel event that dispatch reads once"
    )]
    pub(crate) struct Readiness {
        pub(crate) token: usize,
        pub(crate) wake: bool,
        pub(crate) read: bool,
        pub(crate) write: bool,
        pub(crate) ended: bool,
    }

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub(crate) enum Writes {
        Unwatched,
        Once,
        Watched,
    }

    #[cfg(not(kani))]
    fn last_error() -> std::io::ErrorKind {
        std::io::Error::last_os_error().kind()
    }

    #[cfg(kani)]
    fn last_error() -> std::io::ErrorKind {
        std::io::ErrorKind::Other
    }
}
#[cfg(target_vendor = "apple")]
pub(crate) mod kqueue;
#[cfg(target_vendor = "apple")]
pub(crate) use kqueue::{EVENTS_MAX, Events, Poller, WAKE_TOKEN};
#[cfg(all(
    any(target_os = "linux", target_os = "android"),
    not(target_vendor = "apple")
))]
kernel_queue! {
    pub(crate) mod epoll;
    pub(crate) use epoll::{EVENTS_MAX, Events, Poller, WAKE_TOKEN};
}
#[cfg(all(
    any(target_vendor = "apple", target_os = "linux", target_os = "android"),
    not(kani),
    not(miri)
))]
pub(crate) mod thread;
#[cfg(kani)]
pub(crate) mod unix;
#[cfg(all(unix, not(kani)))]
no_kernel_queue! {
    pub(crate) mod unix;
}
#[cfg(any(windows, kani))]
pub(crate) mod windows;

#[cfg(unix)]
no_kernel_queue! {
    pub(crate) use unix::{PollEntry, wait};
}

#[cfg(unix)]
pub(crate) type Raw = core::ffi::c_int;

#[cfg(unix)]
#[expect(
    clippy::unnecessary_wraps,
    reason = "one signature for both systems: Windows refuses a socket handle wider than a pointer"
)]
pub(crate) fn raw(socket: &impl std::os::fd::AsRawFd) -> Option<Raw> {
    Some(socket.as_raw_fd())
}
#[cfg(windows)]
pub(crate) use windows::{PollEntry, Raw, raw, wait};
