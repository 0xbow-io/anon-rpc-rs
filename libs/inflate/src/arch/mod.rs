#[cfg(all(
    target_arch = "aarch64",
    target_endian = "little",
    target_feature = "neon",
    not(inflate_portable)
))]
#[expect(
    unsafe_code,
    reason = "the NEON Adler-32 and CRC32-instruction kernels, borrowed from the relayer"
)]
mod aarch64;

#[cfg(all(
    target_arch = "wasm32",
    target_feature = "simd128",
    not(inflate_portable)
))]
mod wasm32;

#[cfg(all(
    target_arch = "aarch64",
    target_endian = "little",
    target_feature = "neon",
    not(inflate_portable)
))]
pub(crate) fn adler32(check: &mut u32, bytes: &[u8]) -> usize {
    aarch64::adler32(check, bytes)
}

#[cfg(all(
    target_arch = "wasm32",
    target_feature = "simd128",
    not(inflate_portable)
))]
pub(crate) fn adler32(check: &mut u32, bytes: &[u8]) -> usize {
    wasm32::adler32(check, bytes)
}

#[cfg(not(any(
    all(
        target_arch = "aarch64",
        target_endian = "little",
        target_feature = "neon",
        not(inflate_portable)
    ),
    all(
        target_arch = "wasm32",
        target_feature = "simd128",
        not(inflate_portable)
    )
)))]
pub(crate) fn adler32(_: &mut u32, _: &[u8]) -> usize {
    0
}

#[cfg(all(
    target_arch = "aarch64",
    target_endian = "little",
    target_feature = "neon",
    not(inflate_portable)
))]
pub(crate) fn crc32(crc: &mut u32, bytes: &[u8]) -> bool {
    aarch64::crc32(crc, bytes)
}

#[cfg(not(all(
    target_arch = "aarch64",
    target_endian = "little",
    target_feature = "neon",
    not(inflate_portable)
)))]
pub(crate) fn crc32(_: &mut u32, _: &[u8]) -> bool {
    false
}
