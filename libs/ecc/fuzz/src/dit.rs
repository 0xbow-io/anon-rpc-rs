#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
#[expect(unsafe_code, reason = "PSTATE.DIT has no safe interface")]
mod register {
    const DIT_BIT: u64 = 1 << 24;

    pub fn dit() -> bool {
        // SAFETY: every Apple silicon Mac has `FEAT_DIT`, which `mrs` of DIT needs.
        unsafe { read() }
    }

    #[target_feature(enable = "dit")]
    unsafe fn read() -> bool {
        let state: u64;
        // SAFETY: `mrs` of PSTATE.DIT reads no memory and changes no state.
        unsafe {
            core::arch::asm!(
                "mrs {state}, DIT",
                state = out(reg) state,
                options(nomem, nostack, preserves_flags),
            );
        }
        state & DIT_BIT != 0
    }
}

#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
pub fn check() {
    use ecc_field::dit::Guard;
    use register::dit;

    let before = dit();
    let outer = Guard::set();
    assert!(dit(), "a guard sets PSTATE.DIT");
    let inner = Guard::set();
    assert!(dit(), "a nested guard keeps PSTATE.DIT set");
    drop(inner);
    assert!(
        dit(),
        "a nested guard leaves PSTATE.DIT set for the guard outside it"
    );
    drop(outer);
    assert_eq!(dit(), before, "the outer guard restores the caller's value");
}

#[cfg(not(all(target_arch = "aarch64", target_os = "macos")))]
pub const fn check() {}
