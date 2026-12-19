use core::cell::Cell;

use crate::policy::{GETENTROPY_MAX, chunked, until_full, until_seeded, with_fallback};
use crate::{EntropyError, MAX_ENTROPY_CALLS, sys};

pub(crate) mod system {
    #![expect(
        unsafe_code,
        reason = "the models take the pointers the real functions take"
    )]

    use core::ffi::{c_int, c_long, c_void};

    static mut ERRNO: c_int = 0;

    /// # Safety
    ///
    /// `buffer` must be `length` writable bytes.
    unsafe fn write_any(buffer: *mut u8, length: usize) {
        if length == 0 {
            return;
        }
        let at: usize = kani::any();
        kani::assume(at < length);
        // SAFETY: the caller's contract; the proof checks it at every `at`.
        unsafe { buffer.add(at).write(kani::any()) };
    }

    pub(crate) unsafe fn errno_location() -> *mut c_int {
        let slot = &raw mut ERRNO;
        // SAFETY: the proofs run on one thread, and no reference to the static exists.
        unsafe { slot.write(kani::any()) };
        slot
    }

    pub(crate) fn set_errno(value: c_int) {
        // SAFETY: the proofs run on one thread, and no reference to the static exists.
        unsafe { (&raw mut ERRNO).write(value) };
    }

    pub(crate) fn errno() -> c_int {
        // SAFETY: the proofs run on one thread, and no reference to the static exists.
        unsafe { (&raw const ERRNO).read() }
    }

    pub(crate) unsafe fn getentropy(buffer: *mut c_void, length: usize) -> c_int {
        assert!(length <= super::GETENTROPY_MAX);
        // SAFETY: the caller's contract.
        unsafe { write_any(buffer.cast(), length) };
        kani::any()
    }

    #[expect(non_snake_case, reason = "the system's name")]
    pub(crate) unsafe fn SecRandomCopyBytes(
        generator: *const c_void,
        count: usize,
        bytes: *mut c_void,
    ) -> c_int {
        assert!(generator.is_null());
        // SAFETY: the caller's contract.
        unsafe { write_any(bytes.cast(), count) };
        kani::any()
    }

    #[expect(non_snake_case, reason = "the system's name")]
    pub(crate) unsafe fn ProcessPrng(data: *mut u8, length: usize) -> i32 {
        // SAFETY: the caller's contract.
        unsafe { write_any(data, length) };
        kani::any()
    }

    pub(crate) unsafe fn poll(
        entries: *mut crate::sys::linux::PollFd,
        count: crate::sys::linux::Nfds,
        timeout: c_int,
    ) -> c_int {
        use crate::sys::linux::{POLLIN, WAIT_FOREVER};
        assert!(count == 1 && timeout == WAIT_FOREVER);
        // SAFETY: the caller's contract: `count` entries, readable and writable.
        unsafe {
            assert!((*entries).events == POLLIN);
            (*entries).revents = kani::any();
        }
        kani::any()
    }

    pub(crate) unsafe fn syscall(
        _: c_long,
        buffer: *mut u8,
        length: usize,
        flags: c_long,
    ) -> c_long {
        assert!(flags == 0);
        // SAFETY: the caller's contract.
        unsafe { write_any(buffer, length) };
        kani::any()
    }
}

const BUFFER: usize = 2 * GETENTROPY_MAX + 1;

#[kani::proof]
#[kani::unwind(4)]
fn getentropy_gets_writable_chunks() {
    let mut buffer = [0_u8; BUFFER];
    let length: usize = kani::any();
    kani::assume(length <= BUFFER);
    system::set_errno(kani::any());
    let filled = sys::macos::fill(&mut buffer[..length]);
    assert!(filled.is_ok() || filled == Err(EntropyError::Failed(system::errno())));
}

#[kani::proof]
fn sec_random_gets_a_writable_buffer() {
    let mut buffer = [0_u8; BUFFER];
    let length: usize = kani::any();
    kani::assume(length <= BUFFER);
    let filled = sys::apple::fill(&mut buffer[..length]);
    assert!(filled != Err(EntropyError::Failed(0)));
}

#[kani::proof]
fn process_prng_gets_a_writable_buffer() {
    let mut buffer = [0_u8; BUFFER];
    let length: usize = kani::any();
    kani::assume(length <= BUFFER);
    let filled = sys::windows::fill(&mut buffer[..length]);
    assert!(matches!(filled, Ok(()) | Err(EntropyError::Failed(0))));
}

#[kani::proof]
fn getrandom_gets_a_writable_buffer() {
    let mut buffer = [0_u8; BUFFER];
    let length: usize = kani::any();
    kani::assume(length <= BUFFER);
    system::set_errno(kani::any());
    match sys::linux::getrandom(&mut buffer[..length]) {
        Ok(written) => assert!(isize::try_from(written).is_ok()),
        Err(code) => assert!(code == system::errno()),
    }
}

const LIMIT: usize = 3;
const SHORT: usize = 2 * LIMIT + 1;

#[kani::proof]
#[kani::unwind(9)]
fn chunked_writes_every_byte() {
    let mut buffer = [0_u8; SHORT];
    let length: usize = kani::any();
    kani::assume(length <= SHORT);
    let mut next = 1_u8;
    let mut failure = None;
    let filled = chunked(&mut buffer[..length], LIMIT, &mut |chunk: &mut [u8]| {
        assert!(failure.is_none());
        assert!(!chunk.is_empty() && chunk.len() <= LIMIT);
        for byte in chunk {
            *byte = next;
            next += 1;
        }
        if kani::any() {
            failure = Some(kani::any());
        }
        failure.map_or(Ok(()), Err)
    });
    assert!(filled == failure.map_or(Ok(()), |code| Err(EntropyError::Failed(code))));
    if filled.is_ok() {
        let at: usize = kani::any();
        kani::assume(at < SHORT);
        assert!(usize::from(buffer[at]) == if at < length { at + 1 } else { 0 });
    }
}

const CALLS: usize = 4;

#[kani::proof]
#[kani::unwind(6)]
fn until_full_trusts_no_answer() {
    let mut buffer = [0_u8; CALLS];
    let length: usize = kani::any();
    kani::assume(length <= CALLS);
    let mut next = 1_u8;
    let mut made = 0;
    let mut lied = false;
    let filled = until_full(&mut buffer[..length], CALLS, &mut |rest: &mut [u8]| {
        assert!(!rest.is_empty() && !lied);
        made += 1;
        let answer: Result<usize, i32> = if kani::any() {
            Ok(kani::any())
        } else {
            Err(kani::any())
        };
        if let Ok(written) = answer {
            lied = written > rest.len();
            for byte in rest.iter_mut().take(written) {
                *byte = next;
                next += 1;
            }
        }
        answer
    });
    assert!(made <= CALLS);
    match filled {
        Ok(()) => {
            assert!(!lied);
            let at: usize = kani::any();
            kani::assume(at < length);
            assert!(usize::from(buffer[at]) == at + 1);
        }
        Err(EntropyError::Exhausted) => {
            assert!(made == CALLS && !lied);
        }
        Err(error) => {
            assert!(matches!(error, EntropyError::Failed(_)));
        }
    }
}

#[kani::proof]
fn poll_gets_one_writable_entry() {
    let _ = sys::linux::seeded(kani::any());
}

const POLLS: usize = 4;

#[kani::proof]
#[kani::unwind(6)]
fn until_seeded_waits_for_the_answer() {
    let mut made = 0;
    let mut last = None;
    let waited = until_seeded(POLLS, &mut || {
        assert!(last != Some(Ok(true)));
        made += 1;
        let answer: Result<bool, i32> = if kani::any() {
            Ok(kani::any())
        } else {
            Err(kani::any())
        };
        last = Some(answer);
        answer
    });
    assert!(made <= POLLS);
    match waited {
        Ok(()) => {
            assert!(last == Some(Ok(true)));
        }
        Err(EntropyError::Exhausted) => {
            assert!(made == POLLS);
        }
        Err(EntropyError::Failed(code)) => {
            assert!(last == Some(Err(code)) && code != 4 && code != 11);
        }
        Err(EntropyError::Unsupported) => panic!("the wait has no unsupported answer"),
    }
}

#[kani::proof]
#[kani::unwind(66)]
fn fallback_reads_only_a_seeded_pool() {
    let mut buffer = [0_u8; 2];
    let refusal: i32 = if kani::any() { 1 } else { 38 };
    let seeded = Cell::new(false);
    let polls = Cell::new(0_usize);
    let opened = Cell::new(false);
    let filled = with_fallback(
        &mut buffer,
        &mut |_: &mut [u8]| Err(refusal),
        &mut || {
            if kani::any() {
                Ok(|| {
                    assert!(!seeded.get());
                    polls.set(polls.get() + 1);
                    let answer: Result<bool, i32> = if kani::any() {
                        Ok(kani::any())
                    } else {
                        Err(kani::any())
                    };
                    seeded.set(answer == Ok(true));
                    answer
                })
            } else {
                Err(kani::any())
            }
        },
        &mut || {
            assert!(seeded.get());
            opened.set(true);
            Ok(|rest: &mut [u8]| Ok(rest.len()))
        },
    );
    assert!(polls.get() <= MAX_ENTROPY_CALLS);
    assert!(filled.is_err() || (seeded.get() && opened.get()));
}

static HOST_ANSWER: core::sync::atomic::AtomicBool = core::sync::atomic::AtomicBool::new(false);
static HOST_CALLS: core::sync::atomic::AtomicUsize = core::sync::atomic::AtomicUsize::new(0);

fn host(chunk: &mut [u8]) -> bool {
    use core::sync::atomic::Ordering::Relaxed;
    for byte in chunk {
        *byte = kani::any();
    }
    let answer = kani::any();
    HOST_ANSWER.store(answer, Relaxed);
    HOST_CALLS.fetch_add(1, Relaxed);
    answer
}

#[kani::proof]
#[kani::unwind(4)]
fn web_fill_needs_the_hosts_yes() {
    use core::sync::atomic::Ordering::Relaxed;
    let mut buffer = [0_u8; 3];
    let length: usize = kani::any();
    kani::assume(length <= buffer.len());
    assert!(sys::web::from_host(None, &mut buffer[..length]) == Err(EntropyError::Unsupported));
    assert!(HOST_CALLS.load(Relaxed) == 0);
    let filled = sys::web::from_host(Some(host), &mut buffer[..length]);
    if length == 0 {
        assert!(filled == Ok(()) && HOST_CALLS.load(Relaxed) == 0);
    } else {
        assert!(HOST_CALLS.load(Relaxed) == 1);
        let answer = HOST_ANSWER.load(Relaxed);
        assert!(
            filled
                == if answer {
                    Ok(())
                } else {
                    Err(EntropyError::Failed(0))
                }
        );
    }
    kani::cover!(filled.is_ok() && length > 0);
    kani::cover!(filled == Err(EntropyError::Failed(0)));
}
