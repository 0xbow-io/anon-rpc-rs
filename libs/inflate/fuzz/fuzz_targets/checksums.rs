#![no_main]

use inflate_decoder::checksums::{adler32, adler32_portable, crc32, crc32_portable};
use libfuzzer_sys::fuzz_target;

const CHECK_BYTES: usize = 4;
const ADLER_MODULUS: u32 = 65_521;

fuzz_target!(|data: &[u8]| {
    let Some((check, bytes)) = data.split_first_chunk::<CHECK_BYTES>() else {
        return;
    };
    let check = u32::from_le_bytes(*check);
    let adler = (((check >> 16) % ADLER_MODULUS) << 16) | ((check & 0xffff) % ADLER_MODULUS);
    for start in 0..bytes.len().min(CHECK_BYTES) {
        let bytes = &bytes[start..];
        assert_eq!(
            adler32(adler, bytes),
            adler32_portable(adler, bytes),
            "Adler-32 kernels agree"
        );
        assert_eq!(
            crc32(check, bytes),
            crc32_portable(check, bytes),
            "CRC-32 kernels agree"
        );
    }
});
