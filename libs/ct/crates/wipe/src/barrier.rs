pub(crate) const ASSEMBLY: bool = cfg!(all(
    not(kani),
    not(miri),
    any(
        target_arch = "aarch64",
        target_arch = "arm",
        target_arch = "x86",
        target_arch = "x86_64",
        target_arch = "riscv32",
        target_arch = "riscv64",
        target_arch = "loongarch64",
    )
));

#[inline]
pub fn barrier<T: ?Sized>(value: &T) {
    #[cfg(all(
        not(kani),
        not(miri),
        any(
            target_arch = "aarch64",
            target_arch = "arm",
            target_arch = "x86",
            target_arch = "x86_64",
            target_arch = "riscv32",
            target_arch = "riscv64",
            target_arch = "loongarch64",
        )
    ))]
    #[expect(
        unsafe_code,
        reason = "inline assembly is the barrier the compiler can't see through"
    )]
    // SAFETY: the block is empty: it reads no memory, writes none, and leaves the stack and the
    // flags as they were. `readonly` without `nomem` tells the compiler it may read memory, so the
    // writes before it stay.
    unsafe {
        core::arch::asm!(
            "/* {0} */",
            in(reg) core::ptr::from_ref(value).cast::<u8>(),
            options(readonly, preserves_flags, nostack),
        );
    }
    #[cfg(not(all(
        not(kani),
        not(miri),
        any(
            target_arch = "aarch64",
            target_arch = "arm",
            target_arch = "x86",
            target_arch = "x86_64",
            target_arch = "riscv32",
            target_arch = "riscv64",
            target_arch = "loongarch64",
        )
    )))]
    core::hint::black_box(value);
}
