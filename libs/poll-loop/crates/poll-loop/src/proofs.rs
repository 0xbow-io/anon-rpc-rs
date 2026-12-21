use crate::sys::{unix, windows};

pub(crate) mod system {
    #![expect(
        unsafe_code,
        reason = "the models take the pointers the real functions take"
    )]

    use core::ffi::{c_int, c_uint, c_void};

    use crate::sys::{unix, windows};

    /// # Safety
    ///
    /// When `count` is positive, `items` must be `count` initialized values, readable.
    unsafe fn reads<T>(items: *const T, count: c_int) {
        if count > 0 {
            let at: usize = kani::any();
            kani::assume(at < usize::try_from(count).unwrap_or(0));
            // SAFETY: the caller's contract; the proof checks it at every `at`.
            let item = unsafe { core::ptr::read(items.add(at)) };
            core::mem::forget(item);
        }
    }

    /// # Safety
    ///
    /// When `count` is positive, `items` must be `count` initialized values, readable and
    /// writable.
    unsafe fn writes<T>(items: *mut T, count: c_int) {
        if count > 0 {
            let at: usize = kani::any();
            kani::assume(at < usize::try_from(count).unwrap_or(0));
            // SAFETY: the caller's contract; the proof checks it at every `at`.
            let item = unsafe { core::ptr::read(items.add(at)) };
            // SAFETY: the same entry, written back as the kernel would fill it.
            unsafe { core::ptr::write(items.add(at), item) };
        }
    }

    /// # Safety
    ///
    /// `bytes` must be `length` readable bytes.
    unsafe fn reads_bytes(bytes: *const c_void, length: u32) {
        let length = c_int::try_from(length).unwrap_or(c_int::MAX);
        // SAFETY: the caller's contract.
        unsafe { reads(bytes.cast::<u8>(), length) };
    }

    pub(crate) fn socket(_domain: c_int, _kind: c_int, _protocol: c_int) -> c_int {
        kani::any()
    }

    /// # Safety
    ///
    /// `address` must be `length` readable bytes.
    pub(crate) unsafe fn connect(_fd: c_int, address: *const c_void, length: u32) -> c_int {
        // SAFETY: the caller's contract.
        unsafe { reads_bytes(address, length) };
        kani::any()
    }

    #[cfg(target_vendor = "apple")]
    pub(crate) fn kqueue() -> c_int {
        kani::any()
    }

    #[cfg(target_vendor = "apple")]
    pub(crate) fn fcntl(_fd: c_int, _command: c_int, _argument: c_int) -> c_int {
        kani::any()
    }

    /// # Safety
    ///
    /// `value` must be `length` readable bytes.
    #[cfg(target_vendor = "apple")]
    pub(crate) unsafe fn setsockopt(
        _fd: c_int,
        _level: c_int,
        _name: c_int,
        value: *const c_void,
        length: u32,
    ) -> c_int {
        // SAFETY: the caller's contract.
        unsafe { reads_bytes(value, length) };
        kani::any()
    }

    /// # Safety
    ///
    /// `changes` must be `change_count` readable entries, `events` `event_count` readable and
    /// writable entries, and `timeout` null or one readable `struct timespec`.
    #[cfg(target_vendor = "apple")]
    pub(crate) unsafe fn kevent(
        _queue: c_int,
        changes: *const crate::sys::kqueue::Kevent,
        change_count: c_int,
        events: *mut crate::sys::kqueue::Kevent,
        event_count: c_int,
        timeout: *const crate::sys::kqueue::Timespec,
    ) -> c_int {
        // SAFETY: the caller's contract.
        unsafe { reads(changes, change_count) };
        if !timeout.is_null() {
            // SAFETY: the caller's contract.
            unsafe { reads(timeout, 1) };
        }
        // SAFETY: the caller's contract.
        unsafe { writes(events, event_count) };
        kani::any()
    }

    #[cfg(target_os = "linux")]
    pub(crate) fn epoll_create1(_flags: c_int) -> c_int {
        kani::any()
    }

    #[cfg(target_os = "linux")]
    pub(crate) fn eventfd(_initial: c_uint, _flags: c_int) -> c_int {
        kani::any()
    }

    /// # Safety
    ///
    /// `event` must be one readable `struct epoll_event`.
    #[cfg(target_os = "linux")]
    pub(crate) unsafe fn epoll_ctl(
        _queue: c_int,
        _operation: c_int,
        _fd: c_int,
        event: *mut crate::sys::epoll::EpollEvent,
    ) -> c_int {
        // SAFETY: the caller's contract.
        unsafe { reads(event, 1) };
        kani::any()
    }

    /// # Safety
    ///
    /// `events` must be `capacity` readable and writable entries.
    #[cfg(target_os = "linux")]
    pub(crate) unsafe fn epoll_wait(
        _queue: c_int,
        events: *mut crate::sys::epoll::EpollEvent,
        capacity: c_int,
        _timeout_ms: c_int,
    ) -> c_int {
        // SAFETY: the caller's contract.
        unsafe { writes(events, capacity) };
        kani::any()
    }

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

#[cfg(any(target_vendor = "apple", target_os = "linux"))]
mod kernel {
    use std::net::{Ipv4Addr, Ipv6Addr, SocketAddr, SocketAddrV4, SocketAddrV6};

    use crate::sys::{Events, Poller, WAKE_TOKEN, Writes, socket};

    const READY_MAX: usize = 64;

    fn any_writes() -> Writes {
        match kani::any::<u8>() % 3 {
            0 => Writes::Unwatched,
            1 => Writes::Once,
            _ => Writes::Watched,
        }
    }

    fn any_token() -> usize {
        let token: usize = kani::any();
        kani::assume(token != WAKE_TOKEN);
        token
    }

    fn any_address() -> SocketAddr {
        if kani::any() {
            SocketAddr::V4(SocketAddrV4::new(
                Ipv4Addr::from(kani::any::<u32>()),
                kani::any(),
            ))
        } else {
            let ip = Ipv6Addr::from(kani::any::<u128>());
            SocketAddr::V6(SocketAddrV6::new(ip, kani::any(), kani::any(), kani::any()))
        }
    }

    fn closes(_fd: &mut std::os::fd::OwnedFd) {}

    fn opened() -> Poller {
        let opened = Poller::new();
        kani::assume(opened.is_ok());
        opened.unwrap_or_else(|_| unreachable!())
    }

    #[kani::proof]
    #[kani::stub(<std::os::fd::OwnedFd as std::ops::Drop>::drop, closes)]
    fn a_queue_opens_with_its_wake_registered() {
        if let Ok(poller) = Poller::new() {
            core::mem::forget(poller);
        }
    }

    #[kani::proof]
    #[kani::stub(<std::os::fd::OwnedFd as std::ops::Drop>::drop, closes)]
    fn a_registration_passes_only_its_own_changes() {
        let poller = opened();
        poller
            .register(kani::any(), any_token(), any_writes())
            .unwrap_or(());
        core::mem::forget(poller);
    }

    #[kani::proof]
    #[kani::stub(<std::os::fd::OwnedFd as std::ops::Drop>::drop, closes)]
    fn a_write_watch_passes_one_change() {
        let poller = opened();
        poller.watch_writes(kani::any(), any_token()).unwrap_or(());
        core::mem::forget(poller);
    }

    #[kani::proof]
    #[kani::stub(<std::os::fd::OwnedFd as std::ops::Drop>::drop, closes)]
    #[kani::unwind(3)]
    fn a_deregistration_passes_one_change_a_filter() {
        let poller = opened();
        poller.deregister(kani::any(), any_token(), any_writes());
        core::mem::forget(poller);
    }

    #[kani::proof]
    #[kani::stub(<std::os::fd::OwnedFd as std::ops::Drop>::drop, closes)]
    fn a_wait_fills_only_its_list() {
        let poller = opened();
        let mut events = Events::new();
        if poller.wait(&mut events, kani::any()).is_ok() {
            assert!(events.len() <= READY_MAX);
            let index: usize = kani::any();
            assert!(events.get(index).is_some() == (index < events.len()));
        } else {
            assert!(events.len() == 0);
        }
        core::mem::forget(poller);
    }

    #[kani::proof]
    #[kani::stub(<std::os::fd::OwnedFd as std::ops::Drop>::drop, closes)]
    fn a_socket_opens_one_descriptor() {
        if let Ok(fd) = socket::open_socket(kani::any()) {
            core::mem::forget(fd);
        }
    }

    #[kani::proof]
    fn a_connect_passes_only_its_address() {
        socket::start(kani::any(), any_address());
    }

    #[cfg(target_vendor = "apple")]
    #[kani::proof]
    fn a_socket_guard_passes_one_flag() {
        socket::guard(kani::any()).unwrap_or(());
    }
}
