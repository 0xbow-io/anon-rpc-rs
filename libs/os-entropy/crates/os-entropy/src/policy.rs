#[cfg(any(
    target_os = "macos",
    all(target_arch = "wasm32", target_os = "unknown"),
    kani,
    feature = "fuzz"
))]
use crate::EntropyError;

#[cfg(any(target_os = "macos", kani, feature = "fuzz"))]
pub const GETENTROPY_MAX: usize = 256;

#[cfg(any(
    all(target_arch = "wasm32", target_os = "unknown"),
    kani,
    feature = "fuzz"
))]
pub const GET_RANDOM_VALUES_MAX: usize = 65_536;

#[cfg(any(
    target_os = "macos",
    all(target_arch = "wasm32", target_os = "unknown"),
    kani,
    feature = "fuzz"
))]
pub trait Whole {
    fn fill(&mut self, chunk: &mut [u8]) -> Result<(), i32>;
}

#[cfg(any(
    target_os = "macos",
    all(target_arch = "wasm32", target_os = "unknown"),
    kani,
    feature = "fuzz"
))]
impl<F: FnMut(&mut [u8]) -> Result<(), i32>> Whole for F {
    fn fill(&mut self, chunk: &mut [u8]) -> Result<(), i32> {
        self(chunk)
    }
}

#[cfg(any(
    target_os = "macos",
    all(target_arch = "wasm32", target_os = "unknown"),
    kani,
    feature = "fuzz"
))]
pub fn chunked<C: Whole>(bytes: &mut [u8], limit: usize, call: &mut C) -> Result<(), EntropyError> {
    assert!(limit > 0);
    let length = bytes.len();
    let mut start = 0;
    // Bound: each pass moves `start` on by at least one byte, up to `length`.
    while start < length {
        let end = if length - start < limit {
            length
        } else {
            start + limit
        };
        let Some(chunk) = bytes.get_mut(start..end) else {
            return Err(EntropyError::Failed(0));
        };
        if let Err(code) = call.fill(chunk) {
            return Err(EntropyError::Failed(code));
        }
        start = end;
    }
    Ok(())
}

#[cfg(any(target_os = "linux", target_os = "android", kani, feature = "fuzz"))]
pub use counted::with_fallback;
#[cfg(any(kani, feature = "fuzz"))]
pub use counted::{Counted, Open, Seeded, until_full, until_seeded};

#[cfg(any(target_os = "linux", target_os = "android", kani, feature = "fuzz"))]
mod counted {
    use crate::{EntropyError, MAX_ENTROPY_CALLS};

    const EPERM: i32 = 1;
    const EINTR: i32 = 4;
    const EAGAIN: i32 = 11;
    const ENOSYS: i32 = 38;

    pub trait Counted {
        fn read(&mut self, rest: &mut [u8]) -> Result<usize, i32>;
    }

    impl<F: FnMut(&mut [u8]) -> Result<usize, i32>> Counted for F {
        fn read(&mut self, rest: &mut [u8]) -> Result<usize, i32> {
            self(rest)
        }
    }

    pub trait Seeded {
        fn poll(&mut self) -> Result<bool, i32>;
    }

    impl<F: FnMut() -> Result<bool, i32>> Seeded for F {
        fn poll(&mut self) -> Result<bool, i32> {
            self()
        }
    }

    pub trait Open<Device> {
        fn open(&mut self) -> Result<Device, i32>;
    }

    impl<Device, F: FnMut() -> Result<Device, i32>> Open<Device> for F {
        fn open(&mut self) -> Result<Device, i32> {
            self()
        }
    }

    pub fn with_fallback<Call, Poll, Read, OpenRandom, OpenUrandom>(
        bytes: &mut [u8],
        getrandom: &mut Call,
        random: &mut OpenRandom,
        urandom: &mut OpenUrandom,
    ) -> Result<(), EntropyError>
    where
        Call: Counted,
        Poll: Seeded,
        Read: Counted,
        OpenRandom: Open<Poll>,
        OpenUrandom: Open<Read>,
    {
        match until_full(bytes, MAX_ENTROPY_CALLS, getrandom) {
            Err(EntropyError::Failed(code)) => {
                if code == ENOSYS || code == EPERM {
                    fallback(bytes, random, urandom)
                } else {
                    Err(EntropyError::Failed(code))
                }
            }
            filled => filled,
        }
    }

    fn fallback<Poll, Read, OpenRandom, OpenUrandom>(
        bytes: &mut [u8],
        random: &mut OpenRandom,
        urandom: &mut OpenUrandom,
    ) -> Result<(), EntropyError>
    where
        Poll: Seeded,
        Read: Counted,
        OpenRandom: Open<Poll>,
        OpenUrandom: Open<Read>,
    {
        let mut poll = match random.open() {
            Ok(poll) => poll,
            Err(code) => return Err(EntropyError::Failed(code)),
        };
        until_seeded(MAX_ENTROPY_CALLS, &mut poll)?;
        let mut read = match urandom.open() {
            Ok(read) => read,
            Err(code) => return Err(EntropyError::Failed(code)),
        };
        until_full(bytes, MAX_ENTROPY_CALLS, &mut read)
    }

    pub fn until_seeded<P: Seeded>(calls: usize, poll: &mut P) -> Result<(), EntropyError> {
        let mut made = 0;
        // Bound: `calls` passes, `MAX_ENTROPY_CALLS` at every caller.
        while made < calls {
            match poll.poll() {
                Ok(true) => return Ok(()),
                Ok(false) => {}
                Err(code) => {
                    if code != EINTR && code != EAGAIN {
                        return Err(EntropyError::Failed(code));
                    }
                }
            }
            made += 1;
        }
        Err(EntropyError::Exhausted)
    }

    pub fn until_full<C: Counted>(
        bytes: &mut [u8],
        calls: usize,
        call: &mut C,
    ) -> Result<(), EntropyError> {
        let length = bytes.len();
        let mut filled = 0;
        let mut made = 0;
        // Bound: `calls` passes, `MAX_ENTROPY_CALLS` at every caller.
        while made < calls {
            if filled == length {
                return Ok(());
            }
            let Some(rest) = bytes.get_mut(filled..length) else {
                return Err(EntropyError::Failed(0));
            };
            match call.read(rest) {
                Ok(written) => {
                    if written > length - filled {
                        return Err(EntropyError::Failed(0));
                    }
                    filled += written;
                }
                Err(code) => {
                    if code != EINTR {
                        return Err(EntropyError::Failed(code));
                    }
                }
            }
            made += 1;
        }
        if filled == length {
            Ok(())
        } else {
            Err(EntropyError::Exhausted)
        }
    }
}
