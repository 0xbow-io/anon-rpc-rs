#[cfg(any(unix, kani))]
pub(crate) mod unix;
#[cfg(any(windows, kani))]
pub(crate) mod windows;

#[cfg(unix)]
pub(crate) use unix::{PollEntry, Raw, raw, wait};
#[cfg(windows)]
pub(crate) use windows::{PollEntry, Raw, raw, wait};
