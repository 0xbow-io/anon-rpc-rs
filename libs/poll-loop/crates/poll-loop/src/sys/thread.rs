use core::ffi::{c_char, c_int, c_void};
use std::ffi::CString;
use std::io::ErrorKind;
use std::panic::AssertUnwindSafe;

pub(crate) const STACK_BYTES: usize = 2 << 20;
pub(crate) const GUARD_BYTES: usize = 64 << 10;
const ATTRIBUTES_BYTES: usize = 128;
#[cfg(target_vendor = "apple")]
const CREATE_DETACHED: c_int = 2;
#[cfg(not(target_vendor = "apple"))]
const CREATE_DETACHED: c_int = 1;
#[cfg(not(target_vendor = "apple"))]
const NAME_BYTES_MAX: usize = 15;

const _: () = assert!(STACK_BYTES.is_power_of_two() && GUARD_BYTES.is_power_of_two());
const _: () = assert!(GUARD_BYTES < STACK_BYTES);
const _: () = assert!(ATTRIBUTES_BYTES >= 64);

#[repr(C, align(16))]
struct Attributes([u8; ATTRIBUTES_BYTES]);

type Body = Box<dyn FnOnce() + Send + 'static>;

struct Start {
    name: CString,
    body: Body,
}

unsafe extern "C" {
    fn pthread_attr_init(attributes: *mut Attributes) -> c_int;
    fn pthread_attr_setstacksize(attributes: *mut Attributes, bytes: usize) -> c_int;
    fn pthread_attr_setdetachstate(attributes: *mut Attributes, state: c_int) -> c_int;
    fn pthread_attr_setguardsize(attributes: *mut Attributes, bytes: usize) -> c_int;
    fn pthread_attr_destroy(attributes: *mut Attributes) -> c_int;
    fn pthread_create(
        thread: *mut usize,
        attributes: *const Attributes,
        start: extern "C" fn(*mut c_void) -> *mut c_void,
        argument: *mut c_void,
    ) -> c_int;
    #[cfg(target_vendor = "apple")]
    fn pthread_setname_np(name: *const c_char) -> c_int;
    #[cfg(not(target_vendor = "apple"))]
    fn pthread_setname_np(thread: usize, name: *const c_char) -> c_int;
    #[cfg(not(target_vendor = "apple"))]
    fn pthread_self() -> usize;
}

pub(crate) fn start(name: &str, body: Body) -> Result<(), ErrorKind> {
    let start = Box::new(Start {
        name: thread_name(name),
        body,
    });
    let mut attributes = Attributes([0; ATTRIBUTES_BYTES]);
    // SAFETY: `attributes` is aligned storage at least as large as `pthread_attr_t` on every
    // target this module builds for, and `pthread_attr_init` only writes into it.
    let initialized = unsafe { pthread_attr_init(&raw mut attributes) };
    if initialized != 0 {
        return Err(kind(initialized));
    }
    // SAFETY: `attributes` was initialized above and is destroyed only after this call.
    let sized = unsafe { pthread_attr_setstacksize(&raw mut attributes, STACK_BYTES) };
    // SAFETY: as above.
    let detached = unsafe { pthread_attr_setdetachstate(&raw mut attributes, CREATE_DETACHED) };
    // SAFETY: as above.
    let guarded = unsafe { pthread_attr_setguardsize(&raw mut attributes, GUARD_BYTES) };
    let set = [sized, detached, guarded]
        .into_iter()
        .find(|code| *code != 0)
        .unwrap_or(0);
    let argument = Box::into_raw(start).cast::<c_void>();
    let mut thread = 0_usize;
    let created = if set == 0 {
        // SAFETY: `attributes` is initialized, `run` matches the start routine's signature, and
        // `argument` is a `Box<Start>` that the new thread alone takes back.
        unsafe { pthread_create(&raw mut thread, &raw const attributes, run, argument) }
    } else {
        set
    };
    // SAFETY: `attributes` was initialized above, and `pthread_create` keeps no reference to it.
    unsafe { pthread_attr_destroy(&raw mut attributes) };
    if created != 0 {
        // SAFETY: no thread started, so `argument` is still the `Box<Start>` made above, owned
        // here alone.
        drop(unsafe { Box::from_raw(argument.cast::<Start>()) });
        return Err(kind(created));
    }
    Ok(())
}

extern "C" fn run(argument: *mut c_void) -> *mut c_void {
    // SAFETY: `start` passes a `Box<Start>` made with `Box::into_raw`, and only this thread
    // takes it back.
    let start = unsafe { Box::from_raw(argument.cast::<Start>()) };
    let Start { name, body } = *start;
    set_name(&name);
    drop(name);
    drop(std::panic::catch_unwind(AssertUnwindSafe(body)));
    core::ptr::null_mut()
}

#[cfg(target_vendor = "apple")]
fn set_name(name: &CString) {
    // SAFETY: `name` is a NUL-terminated string that outlives the call, and the call names
    // the calling thread.
    unsafe { pthread_setname_np(name.as_ptr()) };
}

#[cfg(not(target_vendor = "apple"))]
fn set_name(name: &CString) {
    // SAFETY: `pthread_self` takes no arguments and always succeeds.
    let thread = unsafe { pthread_self() };
    // SAFETY: `name` is a NUL-terminated string of at most NAME_BYTES_MAX bytes before the NUL
    // that outlives the call, and `thread` is the calling thread.
    unsafe { pthread_setname_np(thread, name.as_ptr()) };
}

fn thread_name(name: &str) -> CString {
    let bytes = name.as_bytes();
    let end = bytes
        .iter()
        .position(|byte| *byte == 0)
        .unwrap_or(bytes.len());
    #[cfg(not(target_vendor = "apple"))]
    let end = end.min(NAME_BYTES_MAX);
    CString::new(bytes.get(..end).unwrap_or_default()).unwrap_or_default()
}

fn kind(code: c_int) -> ErrorKind {
    std::io::Error::from_raw_os_error(code).kind()
}
