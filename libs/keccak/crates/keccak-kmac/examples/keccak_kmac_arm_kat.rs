#[cfg(target_arch = "aarch64")]
mod kat {
    use core::arch::aarch64::{
        uint64x1_t, uint64x2_t, vbcaxq_u64, vbicq_u64, vcombine_u64, vcreate_u64, vdupq_n_u64,
        veor3q_u64, veorq_u64, vgetq_lane_u64, vld1_u64, vld1q_u8, vrax1q_u64,
        vreinterpretq_u8_u64, vreinterpretq_u64_u8, vsetq_lane_u64, vshlq_n_u64, vsriq_n_u64,
        vst1_u64, vst1q_u8, vxarq_u64, vzip1q_u64, vzip2q_u64,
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
    fn bits(v: uint64x2_t) -> u128 {
        let mut out = [0u8; 16];
        // SAFETY: `out` is 16 writable bytes, and `vst1q_u8` writes 16 bytes with no alignment
        // requirement.
        unsafe { vst1q_u8(out.as_mut_ptr(), vreinterpretq_u8_u64(v)) };
        u128::from_le_bytes(out)
    }

    #[target_feature(enable = "neon")]
    #[expect(unsafe_code, reason = "a NEON load reads through a pointer")]
    fn reg(b: &[u8; 16]) -> uint64x2_t {
        // SAFETY: `b` is 16 readable bytes, and `vld1q_u8` reads 16 bytes with no alignment
        // requirement.
        vreinterpretq_u64_u8(unsafe { vld1q_u8(b.as_ptr()) })
    }

    #[target_feature(enable = "neon")]
    #[expect(unsafe_code, reason = "a NEON store writes through a pointer")]
    fn bits64(v: uint64x1_t) -> u64 {
        let mut out = 0u64;
        // SAFETY: `out` is one writable, aligned `u64`, and `vst1_u64` writes one `u64`.
        unsafe { vst1_u64(&raw mut out, v) };
        out
    }

    #[target_feature(enable = "neon")]
    #[expect(unsafe_code, reason = "a NEON load reads through a pointer")]
    fn reg64(x: u64) -> uint64x1_t {
        // SAFETY: `x` is one readable, aligned `u64`, and `vld1_u64` reads one `u64`.
        unsafe { vld1_u64(&raw const x) }
    }

    fn line(out: &mut String, name: &str, args: &str, r: u128) {
        writeln!(out, "{name} {args} r={r:032x}").expect("a String takes writes");
    }

    macro_rules! imm6 {
        ($f:ident, $offset:literal, $imm:expr, $($arg:expr),*) => {
            imm6!(@ $f, $offset, $imm, ($($arg),*);
                0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29 30
                31 32 33 34 35 36 37 38 39 40 41 42 43 44 45 46 47 48 49 50 51 52 53 54 55 56 57
                58 59 60 61 62 63)
        };
        (@ $f:ident, $offset:literal, $imm:expr, $args:tt; $($n:literal)*) => {
            match $imm {
                $($n => imm6!(@call $f, { $n + $offset }, $args),)*
                _ => unreachable!("the immediate is below 64"),
            }
        };
        (@call $f:ident, $n:block, ($($arg:expr),*)) => {
            $f::<$n>($($arg),*)
        };
    }

    struct Run {
        imm6: usize,
        a: uint64x2_t,
        b: uint64x2_t,
        c: uint64x2_t,
        hex_a: u128,
        hex_b: u128,
        hex_c: u128,
        scalar: u64,
    }

    impl Run {
        fn ab(&self) -> String {
            format!("a={:032x} b={:032x}", self.hex_a, self.hex_b)
        }

        fn abc(&self) -> String {
            format!("{} c={:032x}", self.ab(), self.hex_c)
        }
    }

    #[target_feature(enable = "neon,sha3")]
    fn sha3_lines(o: &Run, out: &mut String) {
        let (ab, abc) = (o.ab(), o.abc());
        line(out, "veor3q_u64", &abc, bits(veor3q_u64(o.a, o.b, o.c)));
        line(out, "vrax1q_u64", &ab, bits(vrax1q_u64(o.a, o.b)));
        let res = imm6!(vxarq_u64, 0, o.imm6, o.a, o.b);
        line(out, "vxarq_u64", &format!("n={} {ab}", o.imm6), bits(res));
        line(out, "vbcaxq_u64", &abc, bits(vbcaxq_u64(o.a, o.b, o.c)));
    }

    #[target_feature(enable = "neon")]
    fn bitwise_lines(o: &Run, out: &mut String) {
        let ab = o.ab();
        line(out, "veorq_u64", &ab, bits(veorq_u64(o.a, o.b)));
        line(out, "vbicq_u64", &ab, bits(vbicq_u64(o.a, o.b)));
        let res = bits(imm6!(vshlq_n_u64, 0, o.imm6, o.a));
        let args = format!("n={} a={:032x}", o.imm6, o.hex_a);
        line(out, "vshlq_n_u64", &args, res);
        let res = bits(imm6!(vsriq_n_u64, 1, o.imm6, o.a, o.b));
        line(out, "vsriq_n_u64", &format!("n={} {ab}", o.imm6 + 1), res);
    }

    #[target_feature(enable = "neon")]
    fn lane_lines(o: &Run, out: &mut String) {
        let (x, hex_a) = (o.scalar, o.hex_a);
        line(
            out,
            "vdupq_n_u64",
            &format!("x={x:016x}"),
            bits(vdupq_n_u64(x)),
        );
        let res = bits(vsetq_lane_u64::<0>(x, o.a));
        line(
            out,
            "vsetq_lane_u64",
            &format!("n=0 x={x:016x} a={hex_a:032x}"),
            res,
        );
        let res = bits(vsetq_lane_u64::<1>(x, o.a));
        line(
            out,
            "vsetq_lane_u64",
            &format!("n=1 x={x:016x} a={hex_a:032x}"),
            res,
        );
        let res = vgetq_lane_u64::<0>(o.a).into();
        line(out, "vgetq_lane_u64", &format!("n=0 a={hex_a:032x}"), res);
        let res = vgetq_lane_u64::<1>(o.a).into();
        line(out, "vgetq_lane_u64", &format!("n=1 a={hex_a:032x}"), res);
        let ab = o.ab();
        line(out, "vzip1q_u64", &ab, bits(vzip1q_u64(o.a, o.b)));
        line(out, "vzip2q_u64", &ab, bits(vzip2q_u64(o.a, o.b)));
        let res = bits64(vcreate_u64(x)).into();
        line(out, "vcreate_u64", &format!("x={x:016x}"), res);
        #[expect(clippy::cast_possible_truncation, reason = "takes lane 0 of `c`")]
        let y = o.hex_c as u64;
        let res = bits(vcombine_u64(reg64(x), reg64(y)));
        line(out, "vcombine_u64", &format!("x={x:016x} y={y:016x}"), res);
    }

    #[target_feature(enable = "neon,sha3")]
    pub(super) fn run(runs: usize, out: &mut String) {
        let mut seed = 0x6a09_e667_f3bc_c908_u64;
        for run in 0..runs {
            let (a, b, c) = (bytes(&mut seed), bytes(&mut seed), bytes(&mut seed));
            let o = Run {
                imm6: run % 64,
                a: reg(&a),
                b: reg(&b),
                c: reg(&c),
                hex_a: u128::from_le_bytes(a),
                hex_b: u128::from_le_bytes(b),
                hex_c: u128::from_le_bytes(c),
                scalar: next(&mut seed),
            };
            sha3_lines(&o, out);
            bitwise_lines(&o, out);
            lane_lines(&o, out);
        }
    }

    pub(super) fn main() {
        assert!(
            std::arch::is_aarch64_feature_detected!("sha3"),
            "the CPU has FEAT_SHA3"
        );
        let runs = std::env::args()
            .nth(1)
            .map_or(100_000, |n| n.parse().expect("a run count"));
        let mut out = String::new();
        #[expect(unsafe_code, reason = "calls a #[target_feature] function")]
        // SAFETY: the assertion above found `sha3`, and `neon` is in every aarch64 build.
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
    eprintln!("keccak_kmac_arm_kat runs on aarch64 only");
}
