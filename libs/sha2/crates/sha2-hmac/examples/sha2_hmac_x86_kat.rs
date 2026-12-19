#[cfg(target_arch = "x86_64")]
mod kat {
    use core::arch::x86_64::{
        __m128i, _mm_add_epi32, _mm_alignr_epi8, _mm_blend_epi16, _mm_extract_epi32, _mm_set_epi32,
        _mm_set_epi64x, _mm_sha256msg1_epu32, _mm_sha256msg2_epu32, _mm_sha256rnds2_epu32,
        _mm_shuffle_epi8, _mm_shuffle_epi32, _mm_storeu_si128,
    };
    use std::fmt::Write as _;
    use std::io::Write as _;

    fn next(seed: &mut u64) -> u64 {
        *seed ^= *seed << 13;
        *seed ^= *seed >> 7;
        *seed ^= *seed << 17;
        *seed
    }

    #[target_feature(enable = "sse2")]
    fn reg(seed: &mut u64) -> __m128i {
        let (hi, lo) = (next(seed), next(seed));
        _mm_set_epi64x(hi.cast_signed(), lo.cast_signed())
    }

    #[expect(unsafe_code, reason = "an SSE store writes through a pointer")]
    fn bits(v: __m128i) -> u128 {
        let mut out = [0u8; 16];
        // SAFETY: `out` is 16 writable bytes, and `_mm_storeu_si128` writes 16 bytes with no
        // alignment requirement.
        unsafe { _mm_storeu_si128(out.as_mut_ptr().cast(), v) };
        u128::from_le_bytes(out)
    }

    fn line(out: &mut String, name: &str, args: &str, r: __m128i) {
        writeln!(out, "{name} {args} r={:032x}", bits(r)).expect("a String takes writes");
    }

    macro_rules! immediates {
        ($out:ident, $name:ident, $args:expr, $operands:tt, $($imm:literal)*) => {
            $( line($out, stringify!($name), &format!("n={} {}", $imm, $args),
                $name::<$imm> $operands); )*
        };
    }

    #[target_feature(enable = "sse2,ssse3,sse4.1")]
    pub(super) fn sse(runs: usize, out: &mut String) {
        let mut seed = 0x9b05_688c_2b3e_6c1f_u64;
        for _ in 0..runs {
            let (a, b) = (reg(&mut seed), reg(&mut seed));
            let only_a = format!("a={:032x}", bits(a));
            let ab = format!("{only_a} b={:032x}", bits(b));
            line(out, "_mm_add_epi32", &ab, _mm_add_epi32(a, b));
            line(out, "_mm_shuffle_epi8", &ab, _mm_shuffle_epi8(a, b));
            let x: [u32; 4] = core::array::from_fn(|_| (next(&mut seed) >> 32) as u32);
            let set = _mm_set_epi32(
                x[3].cast_signed(),
                x[2].cast_signed(),
                x[1].cast_signed(),
                x[0].cast_signed(),
            );
            line(
                out,
                "_mm_set_epi32",
                &format!(
                    "x3={:08x} x2={:08x} x1={:08x} x0={:08x}",
                    x[3], x[2], x[1], x[0]
                ),
                set,
            );
            immediates!(out, _mm_shuffle_epi32, only_a, (a), 0x0e 0xb1 0x1b 0xe4 0x39);
            immediates!(out, _mm_alignr_epi8, ab, (a, b), 4 8 0 5 17);
            immediates!(out, _mm_blend_epi16, ab, (a, b), 0xf0 0x0f 0x35);
            for (n, lane) in [
                _mm_extract_epi32::<0>(a),
                _mm_extract_epi32::<1>(a),
                _mm_extract_epi32::<2>(a),
                _mm_extract_epi32::<3>(a),
            ]
            .into_iter()
            .enumerate()
            {
                writeln!(
                    out,
                    "_mm_extract_epi32 n={n} {only_a} r={:08x}",
                    lane.cast_unsigned()
                )
                .expect("a String takes writes");
            }
        }
    }

    #[target_feature(enable = "sha,sse2")]
    pub(super) fn sha(runs: usize, out: &mut String) {
        let mut seed = 0x1f83_d9ab_fb41_bd6b_u64;
        for _ in 0..runs {
            let (a, b, c) = (reg(&mut seed), reg(&mut seed), reg(&mut seed));
            let ab = format!("a={:032x} b={:032x}", bits(a), bits(b));
            line(out, "_mm_sha256msg1_epu32", &ab, _mm_sha256msg1_epu32(a, b));
            line(out, "_mm_sha256msg2_epu32", &ab, _mm_sha256msg2_epu32(a, b));
            line(
                out,
                "_mm_sha256rnds2_epu32",
                &format!("{ab} c={:032x}", bits(c)),
                _mm_sha256rnds2_epu32(a, b, c),
            );
        }
    }

    pub(super) fn main() {
        let mut args = std::env::args().skip(1);
        let runs = args
            .next()
            .map_or(100_000, |n| n.parse().expect("a run count"));
        let set = args.next().expect("the intrinsics to run: sse or sha");
        let mut out = String::new();
        match set.as_str() {
            "sse" => {
                assert!(
                    std::arch::is_x86_feature_detected!("ssse3")
                        && std::arch::is_x86_feature_detected!("sse4.1"),
                    "the CPU has SSSE3 and SSE4.1"
                );
                #[expect(unsafe_code, reason = "calls a #[target_feature] function")]
                // SAFETY: the assertion above found the features `sse` enables, and every x86_64
                // CPU has SSE2.
                unsafe {
                    sse(runs, &mut out);
                }
            }
            "sha" => {
                assert!(
                    std::arch::is_x86_feature_detected!("sha"),
                    "the CPU has the SHA extensions"
                );
                #[expect(unsafe_code, reason = "calls a #[target_feature] function")]
                // SAFETY: the assertion above found the feature `sha` enables, and every x86_64
                // CPU has SSE2.
                unsafe {
                    sha(runs, &mut out);
                }
            }
            other => panic!("unknown intrinsics '{other}', want sse or sha"),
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
    eprintln!("sha2_hmac_x86_kat runs on x86_64 only");
}
