use core::ffi::{c_int, c_long, c_short};
#[cfg(not(kani))]
use std::io::Read as _;
#[cfg(not(kani))]
use std::os::fd::AsRawFd as _;

#[cfg(not(kani))]
use crate::{EntropyError, policy::with_fallback};

#[cfg(any(target_arch = "aarch64", target_arch = "riscv64"))]
const SYS_GETRANDOM: c_long = 278;
#[cfg(target_arch = "x86_64")]
const SYS_GETRANDOM: c_long = 318;
#[cfg(target_arch = "arm")]
const SYS_GETRANDOM: c_long = 384;
#[cfg(target_arch = "x86")]
const SYS_GETRANDOM: c_long = 355;

const FLAGS: c_long = 0;

#[repr(C)]
pub(crate) struct PollFd {
    pub(crate) fd: c_int,
    pub(crate) events: c_short,
    pub(crate) revents: c_short,
}

#[cfg(target_os = "android")]
pub(crate) type Nfds = core::ffi::c_uint;
#[cfg(not(target_os = "android"))]
pub(crate) type Nfds = core::ffi::c_ulong;

pub(crate) const POLLIN: c_short = 1;
pub(crate) const WAIT_FOREVER: c_int = -1;

#[cfg(not(kani))]
unsafe extern "C" {
    fn syscall(number: c_long, ...) -> c_long;
    fn poll(entries: *mut PollFd, count: Nfds, timeout: c_int) -> c_int;
    #[cfg_attr(target_os = "android", link_name = "__errno")]
    #[cfg_attr(not(target_os = "android"), link_name = "__errno_location")]
    fn errno_location() -> *mut c_int;
}
#[cfg(kani)]
use crate::proofs::system::{errno_location, poll, syscall};

#[cfg(not(kani))]
pub(crate) fn fill(bytes: &mut [u8]) -> Result<(), EntropyError> {
    with_fallback(bytes, &mut getrandom, &mut open_random, &mut open_urandom)
}

pub(crate) fn getrandom(rest: &mut [u8]) -> Result<usize, c_int> {
    // SAFETY: the kernel writes at most `rest.len()` bytes at the pointer, which is that many
    // writable bytes, and every argument is passed at the width the kernel reads it.
    let answered = unsafe { syscall(SYS_GETRANDOM, rest.as_mut_ptr(), rest.len(), FLAGS) };
    usize::try_from(answered).map_err(|_| errno())
}

fn errno() -> c_int {
    // SAFETY: `errno_location` takes nothing and returns the address of this thread's errno.
    let slot = unsafe { errno_location() };
    // SAFETY: the slot is initialized and lives as long as the thread.
    unsafe { *slot }
}

pub(crate) fn seeded(fd: c_int) -> Result<bool, c_int> {
    let mut entry = PollFd {
        fd,
        events: POLLIN,
        revents: 0,
    };
    // SAFETY: the pointer is to one writable `pollfd`, and the count says one.
    let answered = unsafe { poll(&raw mut entry, 1, WAIT_FOREVER) };
    match answered {
        ..0 => Err(errno()),
        0 => Ok(false),
        _ if entry.revents & POLLIN != 0 => Ok(true),
        _ => Err(0),
    }
}

#[cfg(not(kani))]
fn open_random() -> Result<impl FnMut() -> Result<bool, c_int>, c_int> {
    let device = std::fs::File::open("/dev/random").map_err(|error| number(&error))?;
    Ok(move || seeded(device.as_raw_fd()))
}

#[cfg(not(kani))]
fn open_urandom() -> Result<impl FnMut(&mut [u8]) -> Result<usize, c_int>, c_int> {
    let mut device = std::fs::File::open("/dev/urandom").map_err(|error| number(&error))?;
    Ok(move |rest: &mut [u8]| device.read(rest).map_err(|error| number(&error)))
}

#[cfg(not(kani))]
fn number(error: &std::io::Error) -> c_int {
    error.raw_os_error().unwrap_or(0)
}
