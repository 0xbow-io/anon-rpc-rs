use core::ffi::c_void;
use core::ptr;

#[cfg(not(kani))]
#[link(name = "CoreFoundation", kind = "framework")]
unsafe extern "C" {
    safe static kCFAllocatorDefault: *const c_void;
    safe static kCFBooleanTrue: *const c_void;
    safe static kCFURLIsExcludedFromBackupKey: *const c_void;
    fn CFURLCreateFromFileSystemRepresentation(
        allocator: *const c_void,
        buffer: *const u8,
        length: isize,
        is_directory: u8,
    ) -> *const c_void;
    fn CFURLSetResourcePropertyForKey(
        url: *const c_void,
        key: *const c_void,
        value: *const c_void,
        error: *mut *const c_void,
    ) -> u8;
    fn CFRelease(object: *const c_void);
}
#[cfg(kani)]
use proofs::system::{
    CFRelease, CFURLCreateFromFileSystemRepresentation, CFURLSetResourcePropertyForKey,
    kCFAllocatorDefault, kCFBooleanTrue, kCFURLIsExcludedFromBackupKey,
};

pub(crate) fn exclude(path: &[u8]) -> bool {
    let Ok(length) = isize::try_from(path.len()) else {
        return false;
    };
    // SAFETY: `path` is `length` readable bytes, and the URL it makes is released below.
    let url = unsafe {
        CFURLCreateFromFileSystemRepresentation(kCFAllocatorDefault, path.as_ptr(), length, 1)
    };
    if url.is_null() {
        return false;
    }
    // SAFETY: `url` is a live URL, and the key and value are Core Foundation constants.
    let set = unsafe {
        CFURLSetResourcePropertyForKey(
            url,
            kCFURLIsExcludedFromBackupKey,
            kCFBooleanTrue,
            ptr::null_mut(),
        )
    };
    // SAFETY: `url` was made above and is released once.
    unsafe { CFRelease(url) };
    set != 0
}

#[cfg(kani)]
mod proofs {
    pub(super) mod system {
        #![expect(non_upper_case_globals, reason = "the system's names")]
        #![expect(non_snake_case, reason = "the system's names")]

        use core::ffi::c_void;
        use core::ptr;

        pub(crate) const kCFAllocatorDefault: *const c_void = ptr::null();
        pub(crate) const kCFBooleanTrue: *const c_void = ptr::without_provenance(0x10);
        pub(crate) const kCFURLIsExcludedFromBackupKey: *const c_void =
            ptr::without_provenance(0x20);
        const URL: *const c_void = ptr::without_provenance(0x30);

        static mut LIVE: bool = false;

        pub(crate) fn live() -> bool {
            // SAFETY: the proofs run on one thread, and no reference to the static exists.
            unsafe { (&raw const LIVE).read() }
        }

        fn set_live(value: bool) {
            // SAFETY: the proofs run on one thread, and no reference to the static exists.
            unsafe { (&raw mut LIVE).write(value) };
        }

        pub(crate) unsafe fn CFURLCreateFromFileSystemRepresentation(
            allocator: *const c_void,
            buffer: *const u8,
            length: isize,
            is_directory: u8,
        ) -> *const c_void {
            assert!(allocator.is_null() && is_directory == 1 && !live());
            let length = usize::try_from(length).unwrap_or(0);
            if length > 0 {
                let at: usize = kani::any();
                kani::assume(at < length);
                // SAFETY: the caller's contract; the proof checks it at every `at`.
                let _ = unsafe { buffer.add(at).read() };
            }
            if kani::any() {
                return ptr::null();
            }
            set_live(true);
            URL
        }

        pub(crate) unsafe fn CFURLSetResourcePropertyForKey(
            url: *const c_void,
            key: *const c_void,
            value: *const c_void,
            error: *mut *const c_void,
        ) -> u8 {
            assert!(url == URL && live());
            assert!(key == kCFURLIsExcludedFromBackupKey && value == kCFBooleanTrue);
            assert!(error.is_null());
            kani::any()
        }

        pub(crate) unsafe fn CFRelease(object: *const c_void) {
            assert!(object == URL && live());
            set_live(false);
        }
    }

    const LEN_MAX: usize = 8;

    #[kani::proof]
    #[kani::unwind(10)]
    fn exclude_releases_the_url_it_makes() {
        let (bytes, length): ([u8; LEN_MAX], usize) = (kani::any(), kani::any());
        kani::assume(length <= LEN_MAX);
        let _ = super::exclude(&bytes[..length]);
        assert!(!system::live());
        kani::cover!(length == 0);
        kani::cover!(length == LEN_MAX);
    }
}
