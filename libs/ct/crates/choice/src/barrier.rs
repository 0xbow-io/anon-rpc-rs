#[inline]
#[must_use]
pub fn hide(value: u64) -> u64 {
    #[cfg(all(
        not(kani),
        not(miri),
        any(
            target_arch = "aarch64",
            target_arch = "x86_64",
            target_arch = "riscv64",
            target_arch = "loongarch64",
        )
    ))]
    {
        let mut value = value;
        #[expect(
            unsafe_code,
            reason = "inline assembly is the barrier the compiler can't see through"
        )]
        // SAFETY: the block is empty: it reads and writes no memory, leaves the stack and the
        // flags as they were, and returns the register it was given unchanged.
        unsafe {
            core::arch::asm!(
                "/* {0} */",
                inout(reg) value,
                options(pure, nomem, nostack, preserves_flags),
            );
        }
        value
    }
    #[cfg(all(
        not(kani),
        not(miri),
        any(target_arch = "arm", target_arch = "x86", target_arch = "riscv32")
    ))]
    {
        #[expect(
            clippy::cast_possible_truncation,
            reason = "the low half, the truncation is the point"
        )]
        let mut low = value as u32;
        let mut high = (value >> 32) as u32;
        #[expect(
            unsafe_code,
            reason = "inline assembly is the barrier the compiler can't see through"
        )]
        // SAFETY: the block is empty: it reads and writes no memory, leaves the stack and the
        // flags as they were, and returns the registers it was given unchanged.
        unsafe {
            core::arch::asm!(
                "/* {0} {1} */",
                inout(reg) low,
                inout(reg) high,
                options(pure, nomem, nostack, preserves_flags),
            );
        }
        (u64::from(high) << 32) | u64::from(low)
    }
    #[cfg(not(all(
        not(kani),
        not(miri),
        any(
            target_arch = "aarch64",
            target_arch = "x86_64",
            target_arch = "riscv64",
            target_arch = "loongarch64",
            target_arch = "arm",
            target_arch = "x86",
            target_arch = "riscv32",
        )
    )))]
    {
        core::hint::black_box(value)
    }
}

#[inline]
#[must_use]
pub(crate) fn hide_in_register(value: u64) -> u64 {
    if cfg!(all(
        not(kani),
        not(miri),
        any(
            target_arch = "aarch64",
            target_arch = "x86_64",
            target_arch = "riscv64",
            target_arch = "loongarch64",
            target_arch = "arm",
            target_arch = "x86",
            target_arch = "riscv32",
        )
    )) {
        hide(value)
    } else {
        value
    }
}
