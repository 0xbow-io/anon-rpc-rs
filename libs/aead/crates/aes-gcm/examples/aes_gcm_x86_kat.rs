#[cfg(target_arch = "x86_64")]
mod kat {
    use core::arch::x86_64::{
        __m128i, _mm_aesdec_si128, _mm_aesdeclast_si128, _mm_aesenc_si128, _mm_aesenclast_si128,
        _mm_aesimc_si128, _mm_clmulepi64_si128, _mm_cvtsi128_si64, _mm_loadu_si128, _mm_set_epi64x,
        _mm_setzero_si128, _mm_storeu_si128, _mm_unpackhi_epi64, _mm_xor_si128,
    };
    use std::fmt::Write as _;
    use std::io::Write as _;

    fn next(seed: &mut u64) -> u64 {
        *seed ^= *seed << 13;
        *seed ^= *seed >> 7;
        *seed ^= *seed << 17;
        *seed
    }

    fn bytes(seed: &mut u64) -> [u8; 16] {
        let lo = next(seed).to_le_bytes();
        let hi = next(seed).to_le_bytes();
        core::array::from_fn(|i| if i < 8 { lo[i] } else { hi[i - 8] })
    }

    #[expect(unsafe_code, reason = "an SSE store writes through a pointer")]
    fn bits(v: __m128i) -> u128 {
        let mut out = [0u8; 16];
        // SAFETY: `out` is 16 writable bytes, and `_mm_storeu_si128` writes 16 bytes with no
        // alignment requirement.
        unsafe { _mm_storeu_si128(out.as_mut_ptr().cast(), v) };
        u128::from_le_bytes(out)
    }

    #[expect(unsafe_code, reason = "an SSE load reads through a pointer")]
    fn reg(b: &[u8; 16]) -> __m128i {
        // SAFETY: `b` is 16 readable bytes, and `_mm_loadu_si128` reads 16 bytes with no
        // alignment requirement.
        unsafe { _mm_loadu_si128(b.as_ptr().cast()) }
    }

    fn line(out: &mut String, name: &str, args: &str, r: __m128i) {
        writeln!(out, "{name} {args} r={:032x}", bits(r)).expect("a String takes writes");
    }

    #[target_feature(enable = "aes,pclmulqdq")]
    pub(super) fn run(runs: usize, out: &mut String) {
        let mut seed = 0x510e_527f_ade6_82d1_u64;
        for _ in 0..runs {
            let (oct_a, oct_b) = (bytes(&mut seed), bytes(&mut seed));
            let (a, b) = (reg(&oct_a), reg(&oct_b));
            let hex_a = u128::from_le_bytes(oct_a);
            let ab = format!("a={hex_a:032x} b={:032x}", u128::from_le_bytes(oct_b));
            line(out, "_mm_aesenc_si128", &ab, _mm_aesenc_si128(a, b));
            line(out, "_mm_aesenclast_si128", &ab, _mm_aesenclast_si128(a, b));
            line(out, "_mm_aesdec_si128", &ab, _mm_aesdec_si128(a, b));
            line(out, "_mm_aesdeclast_si128", &ab, _mm_aesdeclast_si128(a, b));
            let args = format!("a={hex_a:032x}");
            line(out, "_mm_aesimc_si128", &args, _mm_aesimc_si128(a));
            for (imm, product) in [
                (0x00, _mm_clmulepi64_si128(a, b, 0x00)),
                (0x01, _mm_clmulepi64_si128(a, b, 0x01)),
                (0x10, _mm_clmulepi64_si128(a, b, 0x10)),
                (0x11, _mm_clmulepi64_si128(a, b, 0x11)),
            ] {
                line(
                    out,
                    "_mm_clmulepi64_si128",
                    &format!("n={imm} {ab}"),
                    product,
                );
            }
            line(out, "_mm_xor_si128", &ab, _mm_xor_si128(a, b));
            let (e1, e0) = (next(&mut seed), next(&mut seed));
            let set = _mm_set_epi64x(e1.cast_signed(), e0.cast_signed());
            line(
                out,
                "_mm_set_epi64x",
                &format!("x={e1:016x} y={e0:016x}"),
                set,
            );
            let low = _mm_cvtsi128_si64(a).cast_unsigned();
            writeln!(out, "_mm_cvtsi128_si64 a={hex_a:032x} r={low:016x}")
                .expect("a String takes writes");
            line(out, "_mm_unpackhi_epi64", &ab, _mm_unpackhi_epi64(a, b));
        }
        line(out, "_mm_setzero_si128", "", _mm_setzero_si128());
    }

    pub(super) fn main() {
        assert!(
            std::arch::is_x86_feature_detected!("aes")
                && std::arch::is_x86_feature_detected!("pclmulqdq"),
            "the CPU has AES-NI and PCLMULQDQ"
        );
        let runs = std::env::args()
            .nth(1)
            .map_or(100_000, |n| n.parse().expect("a run count"));
        let mut out = String::new();
        #[expect(unsafe_code, reason = "calls a #[target_feature] function")]
        // SAFETY: the assertion above found both features `run` enables.
        unsafe {
            run(runs, &mut out);
        }
        std::io::stdout()
            .write_all(out.as_bytes())
            .expect("stdout takes the lines");
    }
}

fn main() {
    #[cfg(target_arch = "x86_64")]
    kat::main();
    #[cfg(not(target_arch = "x86_64"))]
    eprintln!("aes_gcm_x86_kat runs on x86_64 only");
}
