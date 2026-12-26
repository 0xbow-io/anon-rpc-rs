#[cfg(target_arch = "aarch64")]
mod kat {
    use core::arch::aarch64::{
        uint8x16_t, uint32x4_t, vld1q_u8, vqtbl1q_u8, vreinterpretq_u8_u32, vreinterpretq_u16_u32,
        vreinterpretq_u32_u8, vreinterpretq_u32_u16, vrev32q_u16, vst1q_u8,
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

    fn hex(b: &[u8; 16]) -> u128 {
        u128::from_le_bytes(*b)
    }

    #[target_feature(enable = "neon")]
    pub(super) fn run(runs: usize, out: &mut String) {
        let mut seed = 0x2545_f491_4f6c_dd1d_u64;
        for _ in 0..runs {
            let (a, b) = (bytes(&mut seed), bytes(&mut seed));
            let idx: [u8; 16] = core::array::from_fn(|i| b[i] & 0x1f);
            let (hex_a, hex_b, hex_idx) = (hex(&a), hex(&b), hex(&idx));
            let line = |out: &mut String, name: &str, args: &str, r: u128| {
                writeln!(out, "{name} {args} r={r:032x}").expect("a String takes writes");
            };
            let res = bits8(vqtbl1q_u8(reg8(&a), reg8(&idx)));
            line(
                out,
                "vqtbl1q_u8",
                &format!("a={hex_a:032x} b={hex_idx:032x}"),
                res,
            );
            let res = bits8(vqtbl1q_u8(reg8(&a), reg8(&b)));
            line(
                out,
                "vqtbl1q_u8",
                &format!("a={hex_a:032x} b={hex_b:032x}"),
                res,
            );
            let res = bits32(vreinterpretq_u32_u16(vrev32q_u16(vreinterpretq_u16_u32(
                reg32(&a),
            ))));
            line(out, "vrev32q_u16", &format!("a={hex_a:032x}"), res);
        }
    }

    pub(super) fn main() {
        let runs = std::env::args()
            .nth(1)
            .map_or(100_000, |n| n.parse().expect("a run count"));
        let mut out = String::new();
        #[expect(unsafe_code, reason = "calls a #[target_feature] function")]
        // SAFETY: `neon` is in every aarch64 build.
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
    eprintln!("arm_kat_chacha runs on aarch64 only");
}
