#[cfg(target_arch = "aarch64")]
mod kat {
    use core::arch::aarch64::{
        uint32x4_t, vld1q_u8, vreinterpretq_u8_p128, vreinterpretq_u8_u32, vreinterpretq_u32_p128,
        vreinterpretq_u32_u8, vsha1cq_u32, vsha1h_u32, vsha1mq_u32, vsha1pq_u32, vsha1su0q_u32,
        vsha1su1q_u32, vst1q_u8,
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
    fn bits8(v: core::arch::aarch64::uint8x16_t) -> u128 {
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
    #[expect(unsafe_code, reason = "a NEON load reads through a pointer")]
    fn reg32(b: &[u8; 16]) -> uint32x4_t {
        // SAFETY: `b` is 16 readable bytes, and `vld1q_u8` reads 16 bytes with no alignment
        // requirement.
        let v = unsafe { vld1q_u8(b.as_ptr()) };
        vreinterpretq_u32_u8(v)
    }

    fn line(out: &mut String, name: &str, args: &str, r: u128) {
        writeln!(out, "{name} {args} r={r:032x}").expect("a String takes writes");
    }

    #[target_feature(enable = "neon,sha2,aes")]
    pub(super) fn run(runs: usize, out: &mut String) {
        let mut seed = 0x9e37_79b9_7f4a_7c15_u64;
        for _ in 0..runs {
            let (a, b, c) = (bytes(&mut seed), bytes(&mut seed), bytes(&mut seed));
            #[expect(
                clippy::cast_possible_truncation,
                reason = "the scalar is the low 32 bits"
            )]
            let x = next(&mut seed) as u32;
            sha1(&a, &b, &c, x, out);
        }
    }

    #[target_feature(enable = "neon,sha2,aes")]
    fn sha1(a: &[u8; 16], b: &[u8; 16], c: &[u8; 16], x: u32, out: &mut String) {
        let (hex_a, hex_b, hex_c) = (
            u128::from_le_bytes(*a),
            u128::from_le_bytes(*b),
            u128::from_le_bytes(*c),
        );
        let axb = format!("a={hex_a:032x} x={x:08x} b={hex_b:032x}");
        let res = bits32(vsha1cq_u32(reg32(a), x, reg32(b)));
        line(out, "vsha1cq_u32", &axb, res);
        let res = bits32(vsha1pq_u32(reg32(a), x, reg32(b)));
        line(out, "vsha1pq_u32", &axb, res);
        let res = bits32(vsha1mq_u32(reg32(a), x, reg32(b)));
        line(out, "vsha1mq_u32", &axb, res);
        line(
            out,
            "vsha1h_u32",
            &format!("x={x:08x}"),
            vsha1h_u32(x).into(),
        );
        let abc = format!("a={hex_a:032x} b={hex_b:032x} c={hex_c:032x}");
        let res = bits32(vsha1su0q_u32(reg32(a), reg32(b), reg32(c)));
        line(out, "vsha1su0q_u32", &abc, res);
        let ab = format!("a={hex_a:032x} b={hex_b:032x}");
        let res = bits32(vsha1su1q_u32(reg32(a), reg32(b)));
        line(out, "vsha1su1q_u32", &ab, res);
        let res = bits32(vreinterpretq_u32_p128(hex_c));
        line(
            out,
            "vreinterpretq_u32_p128",
            &format!("x={hex_c:032x}"),
            res,
        );
        let res = bits8(vreinterpretq_u8_p128(hex_c));
        line(
            out,
            "vreinterpretq_u8_p128",
            &format!("x={hex_c:032x}"),
            res,
        );
    }

    pub(super) fn main() {
        assert!(
            std::arch::is_aarch64_feature_detected!("sha2")
                && std::arch::is_aarch64_feature_detected!("aes"),
            "the CPU has FEAT_SHA1 and FEAT_AES"
        );
        let runs = std::env::args()
            .nth(1)
            .map_or(100_000, |n| n.parse().expect("a run count"));
        let mut out = String::new();
        #[expect(unsafe_code, reason = "calls a #[target_feature] function")]
        // SAFETY: the assertion above found `sha2`, which covers FEAT_SHA1, and `aes`, and
        // `neon` is in every aarch64 build.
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
    eprintln!("sha1_arm_kat runs on aarch64 only");
}
