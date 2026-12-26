#[cfg(target_arch = "aarch64")]
mod kat {
    use core::arch::aarch64::{
        uint8x16_t, uint32x4_t, uint64x2_t, vaddq_u32, vaddq_u64, vextq_u64, vgetq_lane_u32,
        vgetq_lane_u64, vld1q_u8, vld1q_u32, vld1q_u64, vreinterpretq_u8_u32, vreinterpretq_u8_u64,
        vreinterpretq_u32_u8, vreinterpretq_u64_u8, vrev32q_u8, vrev64q_u8, vsha256h2q_u32,
        vsha256hq_u32, vsha256su0q_u32, vsha256su1q_u32, vsha512h2q_u64, vsha512hq_u64,
        vsha512su0q_u64, vsha512su1q_u64, vst1q_u8,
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

    #[target_feature(enable = "neon")]
    #[expect(unsafe_code, reason = "a NEON store writes through a pointer")]
    fn bits8(v: uint8x16_t) -> u128 {
        let mut out = [0u8; 16];
        // SAFETY: `out` is 16 writable bytes, and `vst1q_u8` writes 16 bytes with no alignment
        // requirement.
        unsafe { vst1q_u8(out.as_mut_ptr(), v) };
        u128::from_le_bytes(out)
    }

    #[target_feature(enable = "neon")]
    fn bits32(v: uint32x4_t) -> u128 {
        bits8(vreinterpretq_u8_u32(v))
    }

    #[target_feature(enable = "neon")]
    fn bits64(v: uint64x2_t) -> u128 {
        bits8(vreinterpretq_u8_u64(v))
    }

    #[target_feature(enable = "neon")]
    #[expect(unsafe_code, reason = "a NEON load reads through a pointer")]
    fn reg8(b: &[u8; 16]) -> uint8x16_t {
        // SAFETY: `b` is 16 readable bytes, and `vld1q_u8` reads 16 bytes with no alignment
        // requirement.
        unsafe { vld1q_u8(b.as_ptr()) }
    }

    #[target_feature(enable = "neon")]
    fn reg32(b: &[u8; 16]) -> uint32x4_t {
        vreinterpretq_u32_u8(reg8(b))
    }

    #[target_feature(enable = "neon")]
    fn reg64(b: &[u8; 16]) -> uint64x2_t {
        vreinterpretq_u64_u8(reg8(b))
    }

    fn hex(b: &[u8; 16]) -> u128 {
        u128::from_le_bytes(*b)
    }

    fn line(out: &mut String, name: &str, args: &str, r: u128) {
        writeln!(out, "{name} {args} r={r:032x}").expect("a String takes writes");
    }

    #[target_feature(enable = "neon,sha2,sha3")]
    pub(super) fn run(runs: usize, out: &mut String) {
        let mut seed = 0x2545_f491_4f6c_dd1d_u64;
        for _ in 0..runs {
            let (a, b, c) = (bytes(&mut seed), bytes(&mut seed), bytes(&mut seed));
            sha2(&a, &b, &c, out);
            arithmetic(&a, &b, out);
            loads(&c, out);
        }
    }

    #[target_feature(enable = "neon,sha2,sha3")]
    fn sha2(a: &[u8; 16], b: &[u8; 16], c: &[u8; 16], out: &mut String) {
        let (hex_a, hex_b, hex_c) = (hex(a), hex(b), hex(c));
        let abc = format!("a={hex_a:032x} b={hex_b:032x} c={hex_c:032x}");
        let ab = format!("a={hex_a:032x} b={hex_b:032x}");
        let res = bits32(vsha256hq_u32(reg32(a), reg32(b), reg32(c)));
        line(out, "vsha256hq_u32", &abc, res);
        let res = bits32(vsha256h2q_u32(reg32(a), reg32(b), reg32(c)));
        line(out, "vsha256h2q_u32", &abc, res);
        let res = bits32(vsha256su0q_u32(reg32(a), reg32(b)));
        line(out, "vsha256su0q_u32", &ab, res);
        let res = bits32(vsha256su1q_u32(reg32(a), reg32(b), reg32(c)));
        line(out, "vsha256su1q_u32", &abc, res);
        let res = bits64(vsha512hq_u64(reg64(a), reg64(b), reg64(c)));
        line(out, "vsha512hq_u64", &abc, res);
        let res = bits64(vsha512h2q_u64(reg64(a), reg64(b), reg64(c)));
        line(out, "vsha512h2q_u64", &abc, res);
        let res = bits64(vsha512su0q_u64(reg64(a), reg64(b)));
        line(out, "vsha512su0q_u64", &ab, res);
        let res = bits64(vsha512su1q_u64(reg64(a), reg64(b), reg64(c)));
        line(out, "vsha512su1q_u64", &abc, res);
    }

    #[target_feature(enable = "neon")]
    fn arithmetic(a: &[u8; 16], b: &[u8; 16], out: &mut String) {
        let (hex_a, hex_b) = (hex(a), hex(b));
        let ab = format!("a={hex_a:032x} b={hex_b:032x}");
        line(out, "vaddq_u32", &ab, bits32(vaddq_u32(reg32(a), reg32(b))));
        line(out, "vaddq_u64", &ab, bits64(vaddq_u64(reg64(a), reg64(b))));
        let res = bits64(vextq_u64::<0>(reg64(a), reg64(b)));
        line(out, "vextq_u64", &format!("n=0 {ab}"), res);
        let res = bits64(vextq_u64::<1>(reg64(a), reg64(b)));
        line(out, "vextq_u64", &format!("n=1 {ab}"), res);
        line(
            out,
            "vrev32q_u8",
            &format!("a={hex_a:032x}"),
            bits8(vrev32q_u8(reg8(a))),
        );
        line(
            out,
            "vrev64q_u8",
            &format!("a={hex_a:032x}"),
            bits8(vrev64q_u8(reg8(a))),
        );
        let reg = reg32(a);
        let lanes32 = [
            vgetq_lane_u32::<0>(reg),
            vgetq_lane_u32::<1>(reg),
            vgetq_lane_u32::<2>(reg),
            vgetq_lane_u32::<3>(reg),
        ];
        for (lane, res) in lanes32.into_iter().enumerate() {
            line(
                out,
                "vgetq_lane_u32",
                &format!("n={lane} a={hex_a:032x}"),
                res.into(),
            );
        }
        let reg = reg64(a);
        let lanes64 = [vgetq_lane_u64::<0>(reg), vgetq_lane_u64::<1>(reg)];
        for (lane, res) in lanes64.into_iter().enumerate() {
            line(
                out,
                "vgetq_lane_u64",
                &format!("n={lane} a={hex_a:032x}"),
                res.into(),
            );
        }
    }

    #[target_feature(enable = "neon")]
    #[expect(
        unsafe_code,
        reason = "the NEON loads under test read through pointers"
    )]
    fn loads(c: &[u8; 16], out: &mut String) {
        let hex_c = hex(c);
        let words: [u32; 4] = core::array::from_fn(|i| {
            u32::from_le_bytes(c[4 * i..4 * i + 4].try_into().expect("four bytes"))
        });
        let doubles: [u64; 2] = core::array::from_fn(|i| {
            u64::from_le_bytes(c[8 * i..8 * i + 8].try_into().expect("eight bytes"))
        });
        // SAFETY: each pointer is to 16 readable bytes at its element's alignment, and the
        // loads read 16 bytes.
        let (r8, r32, r64) = unsafe {
            (
                bits8(vld1q_u8(c.as_ptr())),
                bits32(vld1q_u32(words.as_ptr())),
                bits64(vld1q_u64(doubles.as_ptr())),
            )
        };
        line(out, "vld1q_u8", &format!("p={hex_c:032x}"), r8);
        line(out, "vld1q_u32", &format!("p={hex_c:032x}"), r32);
        line(out, "vld1q_u64", &format!("p={hex_c:032x}"), r64);
    }

    pub(super) fn main() {
        assert!(
            std::arch::is_aarch64_feature_detected!("sha2")
                && std::arch::is_aarch64_feature_detected!("sha3"),
            "the CPU has FEAT_SHA256 and FEAT_SHA512"
        );
        let runs = std::env::args()
            .nth(1)
            .map_or(100_000, |n| n.parse().expect("a run count"));
        let mut out = String::new();
        #[expect(unsafe_code, reason = "calls a #[target_feature] function")]
        // SAFETY: the assertion above found `sha2` and `sha3`, and `neon` is in every aarch64
        // build.
        unsafe {
            run(runs, &mut out);
        }
        std::io::stdout()
            .write_all(out.as_bytes())
            .expect("stdout takes the lines");
    }
}

fn main() {
    #[cfg(target_arch = "aarch64")]
    kat::main();
    #[cfg(not(target_arch = "aarch64"))]
    eprintln!("sha2_hmac_arm_kat runs on aarch64 only");
}
