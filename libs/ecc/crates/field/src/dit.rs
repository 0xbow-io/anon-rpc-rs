#[cfg(all(
    target_arch = "aarch64",
    any(
        target_feature = "dit",
        target_vendor = "apple",
        target_os = "android",
        target_os = "linux"
    )
))]
pub use dit_state::{Guard, holds};

#[cfg(not(all(
    target_arch = "aarch64",
    any(
        target_feature = "dit",
        target_vendor = "apple",
        target_os = "android",
        target_os = "linux"
    )
)))]
pub use no_dit::{Guard, holds};

#[cfg(all(
    target_arch = "aarch64",
    any(
        target_feature = "dit",
        target_vendor = "apple",
        target_os = "android",
        target_os = "linux"
    )
))]
#[expect(
    unsafe_code,
    reason = "PSTATE.DIT and the operating system's CPU feature query have no safe interface; \
              this module holds the only unsafe code of the ecc crates"
)]
mod dit_state {
    pub struct Guard {
        clear_on_drop: bool,
    }

    impl Guard {
        #[inline]
        #[must_use = "PSTATE.DIT is restored when the guard drops"]
        pub fn set() -> Self {
            if !has_dit() {
                return Self {
                    clear_on_drop: false,
                };
            }
            // SAFETY: `has_dit` found `FEAT_DIT`, which `set_dit` needs.
            let was_set = unsafe { set_dit() };
            Self {
                clear_on_drop: !was_set,
            }
        }
    }

    impl Drop for Guard {
        #[inline]
        fn drop(&mut self) {
            if self.clear_on_drop {
                // SAFETY: `Guard::set` asks for this only after `has_dit` found `FEAT_DIT`.
                unsafe { clear_dit() }
            }
        }
    }

    #[inline]
    pub fn holds() -> bool {
        // SAFETY: `read_dit` runs only after `has_dit` found `FEAT_DIT`.
        !has_dit() || unsafe { read_dit() }
    }

    const DIT_BIT: u64 = 1 << 24;

    #[target_feature(enable = "dit")]
    #[inline]
    unsafe fn read_dit() -> bool {
        let state: u64;
        // SAFETY: `mrs` of PSTATE.DIT reads no memory and changes no state, and the caller found
        // `FEAT_DIT`.
        unsafe {
            core::arch::asm!(
                "mrs {state}, DIT",
                state = out(reg) state,
                options(nomem, nostack, preserves_flags),
            );
        }
        state & DIT_BIT != 0
    }

    #[target_feature(enable = "dit")]
    #[inline]
    unsafe fn set_dit() -> bool {
        let state: u64;
        // SAFETY: `mrs` and `msr` of PSTATE.DIT change no memory and no other state, and the
        // caller found `FEAT_DIT`. Without `nomem`, the compiler keeps the secret operation's
        // memory accesses after the write.
        unsafe {
            core::arch::asm!(
                "mrs {state}, DIT",
                "tbnz {state}, #24, 2f",
                "msr DIT, #1",
                "2:",
                state = out(reg) state,
                options(nostack, preserves_flags),
            );
        }
        state & DIT_BIT != 0
    }

    #[target_feature(enable = "dit")]
    #[inline]
    unsafe fn clear_dit() {
        // SAFETY: as in `set_dit`.
        unsafe {
            core::arch::asm!("msr DIT, #0", options(nostack, preserves_flags));
        }
    }

    #[cfg(target_feature = "dit")]
    #[inline]
    const fn has_dit() -> bool {
        true
    }

    #[cfg(not(target_feature = "dit"))]
    #[expect(
        clippy::disallowed_types,
        reason = "the one state shared between threads is the CPU's answer, the same for every caller"
    )]
    #[inline]
    fn has_dit() -> bool {
        use core::sync::atomic::{AtomicU8, Ordering};
        const UNKNOWN: u8 = 0;
        const ABSENT: u8 = 1;
        const PRESENT: u8 = 2;
        static ANSWER: AtomicU8 = AtomicU8::new(UNKNOWN);
        match ANSWER.load(Ordering::Relaxed) {
            PRESENT => true,
            ABSENT => false,
            _ => {
                #[cfg(target_vendor = "apple")]
                let present = sysctl_has_dit();
                #[cfg(not(target_vendor = "apple"))]
                let present = hwcap_has_dit();
                ANSWER.store(if present { PRESENT } else { ABSENT }, Ordering::Relaxed);
                present
            }
        }
    }

    #[cfg(any(kani, all(not(target_feature = "dit"), target_vendor = "apple")))]
    unsafe extern "C" {
        fn sysctlbyname(
            name: *const core::ffi::c_char,
            oldp: *mut core::ffi::c_void,
            oldlenp: *mut usize,
            newp: *mut core::ffi::c_void,
            newlen: usize,
        ) -> core::ffi::c_int;
    }

    #[cfg(any(kani, all(not(target_feature = "dit"), target_vendor = "apple")))]
    fn sysctl_has_dit() -> bool {
        use core::ffi::c_int;
        const NAME: &[u8; 25] = b"hw.optional.arm.FEAT_DIT\0";
        let mut value: c_int = 0;
        let mut len = size_of::<c_int>();
        // SAFETY: the name is NUL-terminated, `value` has room for the `len` octets the call may
        // write, and passing no new value makes the call a read.
        let status = unsafe {
            sysctlbyname(
                NAME.as_ptr().cast(),
                (&raw mut value).cast(),
                &raw mut len,
                core::ptr::null_mut(),
                0,
            )
        };
        status == 0 && value == 1
    }

    #[cfg(any(
        kani,
        all(
            not(target_feature = "dit"),
            any(target_os = "android", target_os = "linux")
        )
    ))]
    unsafe extern "C" {
        fn getauxval(kind: core::ffi::c_ulong) -> core::ffi::c_ulong;
    }

    #[cfg(any(
        kani,
        all(
            not(target_feature = "dit"),
            any(target_os = "android", target_os = "linux")
        )
    ))]
    fn hwcap_has_dit() -> bool {
        use core::ffi::c_ulong;
        const AT_HWCAP: c_ulong = 16;
        const HWCAP_DIT: c_ulong = 1 << 24;
        // SAFETY: `getauxval` reads the process's auxiliary vector and takes any key.
        let hwcap = unsafe { getauxval(AT_HWCAP) };
        hwcap & HWCAP_DIT != 0
    }

    #[cfg(kani)]
    mod proofs {
        use core::ffi::{c_char, c_int, c_ulong, c_void};
        use core::sync::atomic::{AtomicBool, Ordering};

        use super::Guard;

        static CPU_HAS_DIT: AtomicBool = AtomicBool::new(false);
        static DIT: AtomicBool = AtomicBool::new(false);

        #[expect(dead_code, reason = "Kani calls it only through `#[kani::stub]`")]
        fn has_dit_model() -> bool {
            CPU_HAS_DIT.load(Ordering::Relaxed)
        }

        #[expect(dead_code, reason = "Kani calls it only through `#[kani::stub]`")]
        unsafe fn set_dit_model() -> bool {
            assert!(
                CPU_HAS_DIT.load(Ordering::Relaxed),
                "msr DIT only where the CPU has FEAT_DIT"
            );
            DIT.swap(true, Ordering::Relaxed)
        }

        #[expect(dead_code, reason = "Kani calls it only through `#[kani::stub]`")]
        unsafe fn clear_dit_model() {
            assert!(
                CPU_HAS_DIT.load(Ordering::Relaxed),
                "msr DIT only where the CPU has FEAT_DIT"
            );
            DIT.store(false, Ordering::Relaxed);
        }

        #[expect(dead_code, reason = "Kani calls it only through `#[kani::stub]`")]
        unsafe fn read_dit_model() -> bool {
            assert!(
                CPU_HAS_DIT.load(Ordering::Relaxed),
                "mrs DIT only where the CPU has FEAT_DIT"
            );
            DIT.load(Ordering::Relaxed)
        }

        #[kani::proof]
        #[kani::stub(super::has_dit, has_dit_model)]
        #[kani::stub(super::set_dit, set_dit_model)]
        #[kani::stub(super::clear_dit, clear_dit_model)]
        #[kani::stub(super::read_dit, read_dit_model)]
        fn guard_sets_dit_and_restores_the_callers_value() {
            let has: bool = kani::any();
            let initial: bool = kani::any();
            kani::assume(has || !initial);
            CPU_HAS_DIT.store(has, Ordering::Relaxed);
            DIT.store(initial, Ordering::Relaxed);
            assert_eq!(super::holds(), !has || initial);
            let outer = Guard::set();
            assert_eq!(DIT.load(Ordering::Relaxed), has || initial);
            assert!(super::holds());
            let inner = Guard::set();
            assert_eq!(DIT.load(Ordering::Relaxed), has || initial);
            drop(inner);
            assert_eq!(DIT.load(Ordering::Relaxed), has || initial);
            assert!(super::holds());
            drop(outer);
            assert_eq!(DIT.load(Ordering::Relaxed), initial);
            assert_eq!(super::holds(), !has || initial);
        }

        #[expect(dead_code, reason = "Kani calls it only through `#[kani::stub]`")]
        unsafe fn sysctlbyname_model(
            name: *const c_char,
            oldp: *mut c_void,
            oldlenp: *mut usize,
            newp: *mut c_void,
            newlen: usize,
        ) -> c_int {
            // SAFETY: the caller passes the NUL-terminated name of the sysctl.
            let octets = unsafe { name.cast::<[u8; 25]>().read() };
            assert!(octets == *b"hw.optional.arm.FEAT_DIT\0");
            assert!(newp.is_null() && newlen == 0, "the call is a read");
            // SAFETY: the caller passes the length of the buffer at `oldp`.
            unsafe {
                assert!(*oldlenp == size_of::<c_int>());
                oldp.cast::<c_int>().write(kani::any());
            }
            kani::any()
        }

        #[kani::proof]
        #[kani::unwind(26)]
        #[kani::stub(super::sysctlbyname, sysctlbyname_model)]
        fn the_sysctl_query_is_a_read_into_a_buffer_of_its_length() {
            let present = super::sysctl_has_dit();
            kani::cover!(present);
            kani::cover!(!present);
        }

        #[expect(dead_code, reason = "Kani calls it only through `#[kani::stub]`")]
        unsafe fn getauxval_model(kind: c_ulong) -> c_ulong {
            assert!(kind == 16, "the key is AT_HWCAP");
            kani::any()
        }

        #[kani::proof]
        #[kani::stub(super::getauxval, getauxval_model)]
        fn the_hwcap_query_asks_for_the_capabilities() {
            let present = super::hwcap_has_dit();
            kani::cover!(present);
            kani::cover!(!present);
        }
    }
}

#[cfg(not(all(
    target_arch = "aarch64",
    any(
        target_feature = "dit",
        target_vendor = "apple",
        target_os = "android",
        target_os = "linux"
    )
)))]
mod no_dit {
    pub struct Guard;

    impl Guard {
        #[inline]
        #[must_use = "PSTATE.DIT is restored when the guard drops"]
        pub const fn set() -> Self {
            Self
        }
    }

    #[inline]
    pub const fn holds() -> bool {
        true
    }
}
