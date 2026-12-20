use crate::sys::{unix, windows};

pub(crate) mod system {
    #![expect(
        unsafe_code,
        reason = "the models take the pointers the real functions take"
    )]

    use core::ffi::c_int;

    use crate::sys::{unix, windows};

    /// # Safety
    ///
    /// `entries` must be `count` initialized entries, readable and writable.
    pub(crate) unsafe fn poll(
        entries: *mut unix::PollEntry,
        count: unix::Nfds,
        _timeout_ms: c_int,
    ) -> c_int {
        let count = usize::try_from(count).unwrap_or(usize::MAX);
        if count > 0 {
            let at: usize = kani::any();
            kani::assume(at < count);
            // SAFETY: the caller's contract: `at < count` entries are valid.
            let entry = unsafe { entries.add(at) };
            // SAFETY: the caller's contract; the proof checks it at every `at`.
            unsafe { (*entry).revents = kani::any() };
        }
        kani::any()
    }

    /// # Safety
    ///
    /// `entries` must be `count` initialized entries, readable and writable.
    #[expect(non_snake_case, reason = "the system's name")]
    pub(crate) unsafe fn WSAPoll(
        entries: *mut windows::PollEntry,
        count: u32,
        _timeout_ms: i32,
    ) -> i32 {
        let count = usize::try_from(count).unwrap_or(usize::MAX);
        if count > 0 {
            let at: usize = kani::any();
            kani::assume(at < count);
            // SAFETY: the caller's contract: `at < count` entries are valid.
            let entry = unsafe { entries.add(at) };
            // SAFETY: the caller's contract; the proof checks it at every `at`.
            unsafe { (*entry).revents = kani::any() };
        }
        kani::any()
    }
}

const ENTRIES: usize = 4;

#[kani::proof]
fn poll_gets_every_entry_it_is_told_of() {
    let mut entries = [unix::PollEntry::new(kani::any(), kani::any(), kani::any()); ENTRIES];
    let length: usize = kani::any();
    kani::assume(length <= ENTRIES);
    match unix::wait(&mut entries[..length], kani::any()) {
        Ok(ready) => assert!(usize::try_from(ready).is_ok_and(|ready| ready <= length)),
        Err(kind) => assert!(matches!(
            kind,
            std::io::ErrorKind::Other | std::io::ErrorKind::InvalidData
        )),
    }
}

#[kani::proof]
fn wsapoll_gets_every_entry_it_is_told_of() {
    let mut entries = [windows::PollEntry::new(kani::any(), kani::any(), kani::any()); ENTRIES];
    let length: usize = kani::any();
    kani::assume(length <= ENTRIES);
    match windows::wait(&mut entries[..length], kani::any()) {
        Ok(ready) => assert!(usize::try_from(ready).is_ok_and(|ready| ready <= length)),
        Err(kind) => assert!(matches!(
            kind,
            std::io::ErrorKind::Other | std::io::ErrorKind::InvalidData
        )),
    }
}

#[kani::proof]
fn readiness_counts_every_error_as_both_ways() {
    let mut entry = unix::PollEntry::new(kani::any(), kani::any(), kani::any());
    entry.revents = kani::any();
    let failed = entry.revents & (unix::POLLERR | unix::POLLHUP | unix::POLLNVAL) != 0;
    assert!(!failed || (entry.readable() && entry.writable()));
    assert!(entry.readable() == (failed || entry.revents & unix::POLLIN != 0));
    assert!(entry.writable() == (failed || entry.revents & unix::POLLOUT != 0));
    let mut entry = windows::PollEntry::new(kani::any(), kani::any(), kani::any());
    entry.revents = kani::any();
    let failed = entry.revents & (windows::POLLERR | windows::POLLHUP | windows::POLLNVAL) != 0;
    assert!(!failed || (entry.readable() && entry.writable()));
    assert!(entry.readable() == (failed || entry.revents & windows::POLLRDNORM != 0));
    assert!(entry.writable() == (failed || entry.revents & windows::POLLWRNORM != 0));
}

#[kani::proof]
fn entries_ask_for_exactly_the_directions_given() {
    let (read, write): (bool, bool) = (kani::any(), kani::any());
    let entry = unix::PollEntry::new(kani::any(), read, write);
    assert!((entry.events & unix::POLLIN != 0) == read);
    assert!((entry.events & unix::POLLOUT != 0) == write);
    assert!(entry.events & !(unix::POLLIN | unix::POLLOUT) == 0 && entry.revents == 0);
    let entry = windows::PollEntry::new(kani::any(), read, write);
    assert!((entry.events & windows::POLLRDNORM != 0) == read);
    assert!((entry.events & windows::POLLWRNORM != 0) == write);
    assert!(entry.events & !(windows::POLLRDNORM | windows::POLLWRNORM) == 0);
}
