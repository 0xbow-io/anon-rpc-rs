#[cfg(target_arch = "aarch64")]
mod kat {
    use core::arch::aarch64::{
        __crc32b, __crc32d, uint8x8_t, uint8x16_t, uint16x4_t, uint16x8_t, uint32x4_t, vaddq_u32,
        vaddvq_u32, vaddw_high_u8, vaddw_u8, vdupq_n_u16, vdupq_n_u32, vget_low_u8, vget_low_u16,
        vld1_u8, vld1q_u8, vmlal_high_u16, vmlal_u16, vmovl_high_u8, vmovl_u8, vpadalq_u8,
        vpadalq_u16, vpaddlq_u8, vreinterpret_u8_u16, vreinterpret_u16_u8, vreinterpretq_u8_u16,
        vreinterpretq_u8_u32, vreinterpretq_u16_u8, vreinterpretq_u32_u8, vshlq_n_u32, vst1_u8,
        vst1q_u8,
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
    #[expect(unsafe_code, reason = "a NEON store writes through a pointer")]
    fn bits8x8(v: uint8x8_t) -> u128 {
        let mut out = [0u8; 8];
        // SAFETY: `out` is 8 writable bytes, and `vst1_u8` writes 8 bytes with no alignment
        // requirement.
        unsafe { vst1_u8(out.as_mut_ptr(), v) };
        u64::from_le_bytes(out).into()
    }

    #[target_feature(enable = "neon")]
    fn bits16(v: uint16x8_t) -> u128 {
        bits8(vreinterpretq_u8_u16(v))
    }

    #[target_feature(enable = "neon")]
    fn bits16x4(v: uint16x4_t) -> u128 {
        bits8x8(vreinterpret_u8_u16(v))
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
    #[expect(unsafe_code, reason = "a NEON load reads through a pointer")]
    fn reg8x8(b: &[u8; 16]) -> uint8x8_t {
        // SAFETY: `b` is 16 readable bytes, and `vld1_u8` reads its first 8 with no alignment
        // requirement.
        unsafe { vld1_u8(b.as_ptr()) }
    }

    #[target_feature(enable = "neon")]
    fn reg16(b: &[u8; 16]) -> uint16x8_t {
        vreinterpretq_u16_u8(reg8(b))
    }

    #[target_feature(enable = "neon")]
    fn reg16x4(b: &[u8; 16]) -> uint16x4_t {
        vreinterpret_u16_u8(reg8x8(b))
    }

    #[target_feature(enable = "neon")]
    fn reg32(b: &[u8; 16]) -> uint32x4_t {
        vreinterpretq_u32_u8(reg8(b))
    }

    fn line(out: &mut String, name: &str, args: &str, r: u128) {
        writeln!(out, "{name} {args} r={r:032x}").expect("a String takes writes");
    }

    fn low64(b: &[u8; 16]) -> u64 {
        u64::from_le_bytes(core::array::from_fn(|i| b[i]))
    }

    #[target_feature(enable = "neon,crc")]
    pub(super) fn run(runs: usize, out: &mut String) {
        let mut seed = 0x9e37_79b9_7f4a_7c15_u64;
        for _ in 0..runs {
            let (a, b, c) = (bytes(&mut seed), bytes(&mut seed), bytes(&mut seed));
            #[expect(
                clippy::cast_possible_truncation,
                reason = "the scalar is the low 32 bits"
            )]
            let x = next(&mut seed) as u32;
            crc(x, &b, out);
            let operands = Operands { a, b, c, x };
            neon(&operands, out);
            widen(&operands, out);
        }
    }

    #[target_feature(enable = "crc")]
    fn crc(x: u32, b: &[u8; 16], out: &mut String) {
        let (byte, word) = (b[0], low64(b));
        line(
            out,
            "__crc32b",
            &format!("x={x:08x} y={byte:02x}"),
            __crc32b(x, byte).into(),
        );
        line(
            out,
            "__crc32d",
            &format!("x={x:08x} y={word:016x}"),
            __crc32d(x, word).into(),
        );
    }

    struct Operands {
        a: [u8; 16],
        b: [u8; 16],
        c: [u8; 16],
        x: u32,
    }

    impl Operands {
        fn hex(&self) -> (u128, u128, u128, u64, u64) {
            (
                u128::from_le_bytes(self.a),
                u128::from_le_bytes(self.b),
                u128::from_le_bytes(self.c),
                low64(&self.b),
                low64(&self.c),
            )
        }
    }

    #[target_feature(enable = "neon")]
    fn neon(ops: &Operands, out: &mut String) {
        let (va, vb, vc) = (&ops.a, &ops.b, &ops.c);
        let (hex_a, hex_b, hex_c, low_b, low_c) = ops.hex();
        let ra = format!("a={hex_a:032x}");
        let rab = format!("a={hex_a:032x} b={hex_b:032x}");
        let rabc = format!("a={hex_a:032x} b={hex_b:032x} c={hex_c:032x}");
        let raxy = format!("a={hex_a:032x} x={low_b:016x} y={low_c:016x}");
        let x = ops.x;
        line(
            out,
            "vaddq_u32",
            &rab,
            bits32(vaddq_u32(reg32(va), reg32(vb))),
        );
        line(out, "vaddvq_u32", &ra, vaddvq_u32(reg32(va)).into());
        #[expect(
            clippy::cast_possible_truncation,
            reason = "the scalar is the low 16 bits"
        )]
        let half = x as u16;
        line(
            out,
            "vdupq_n_u16",
            &format!("x={half:04x}"),
            bits16(vdupq_n_u16(half)),
        );
        line(
            out,
            "vdupq_n_u32",
            &format!("x={x:08x}"),
            bits32(vdupq_n_u32(x)),
        );
        line(out, "vld1q_u8", &format!("p={hex_a:032x}"), bits8(reg8(va)));
        line(
            out,
            "vmlal_u16",
            &raxy,
            bits32(vmlal_u16(reg32(va), reg16x4(vb), reg16x4(vc))),
        );
        line(
            out,
            "vmlal_high_u16",
            &rabc,
            bits32(vmlal_high_u16(reg32(va), reg16(vb), reg16(vc))),
        );
        line(
            out,
            "vshlq_n_u32",
            &format!("{ra} n=5"),
            bits32(vshlq_n_u32::<5>(reg32(va))),
        );
    }

    #[target_feature(enable = "neon")]
    fn widen(ops: &Operands, out: &mut String) {
        let (va, vb) = (&ops.a, &ops.b);
        let (hex_a, hex_b, _, low_b, _) = ops.hex();
        let ra = format!("a={hex_a:032x}");
        let rab = format!("a={hex_a:032x} b={hex_b:032x}");
        let rax = format!("a={hex_a:032x} x={low_b:016x}");
        line(
            out,
            "vaddw_u8",
            &rax,
            bits16(vaddw_u8(reg16(va), reg8x8(vb))),
        );
        line(
            out,
            "vaddw_high_u8",
            &rab,
            bits16(vaddw_high_u8(reg16(va), reg8(vb))),
        );
        line(out, "vget_low_u8", &ra, bits8x8(vget_low_u8(reg8(va))));
        line(out, "vget_low_u16", &ra, bits16x4(vget_low_u16(reg16(va))));
        line(
            out,
            "vmovl_u8",
            &format!("x={low_b:016x}"),
            bits16(vmovl_u8(reg8x8(vb))),
        );
        line(out, "vmovl_high_u8", &ra, bits16(vmovl_high_u8(reg8(va))));
        line(
            out,
            "vpadalq_u8",
            &rab,
            bits16(vpadalq_u8(reg16(va), reg8(vb))),
        );
        line(
            out,
            "vpadalq_u16",
            &rab,
            bits32(vpadalq_u16(reg32(va), reg16(vb))),
        );
        line(out, "vpaddlq_u8", &ra, bits16(vpaddlq_u8(reg8(va))));
    }

    pub(super) fn main() {
        assert!(
            std::arch::is_aarch64_feature_detected!("crc"),
            "the CPU has the CRC32 instructions"
        );
        let runs = std::env::args()
            .nth(1)
            .map_or(100_000, |n| n.parse().expect("a run count"));
        let mut out = String::new();
        #[expect(unsafe_code, reason = "calls a #[target_feature] function")]
        // SAFETY: the assertion above found `crc`, and `neon` is in every aarch64 build.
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
    eprintln!("inflate_arm_kat runs on aarch64 only");
}
