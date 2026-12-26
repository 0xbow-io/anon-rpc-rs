#[cfg(target_arch = "aarch64")]
mod kat {
    use core::arch::aarch64::{
        uint8x16_t, vaddq_u8, vaesdq_u8, vaeseq_u8, vaesimcq_u8, vaesmcq_u8, vcopyq_laneq_u64,
        vdupq_laneq_u32, vdupq_n_u8, vdupq_n_u32, veorq_u8, veorq_u32, vextq_u32, vgetq_lane_u32,
        vld1q_u8, vmull_high_p64, vmull_p64, vreinterpretq_p64_u8, vreinterpretq_u8_u32,
        vreinterpretq_u8_u64, vreinterpretq_u32_u8, vreinterpretq_u64_u8, vsetq_lane_u32,
        vshlq_n_u32, vsriq_n_u32, vst1q_u8,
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
    fn bits(v: uint8x16_t) -> u128 {
        let mut out = [0u8; 16];
        // SAFETY: `out` is 16 writable bytes, and `vst1q_u8` writes 16 bytes with no alignment
        // requirement.
        unsafe { vst1q_u8(out.as_mut_ptr(), v) };
        u128::from_le_bytes(out)
    }

    #[target_feature(enable = "neon")]
    #[expect(unsafe_code, reason = "a NEON load reads through a pointer")]
    fn reg(b: &[u8; 16]) -> uint8x16_t {
        // SAFETY: `b` is 16 readable bytes, and `vld1q_u8` reads 16 bytes with no alignment
        // requirement.
        unsafe { vld1q_u8(b.as_ptr()) }
    }

    fn line(out: &mut String, name: &str, args: &str, r: u128) {
        writeln!(out, "{name} {args} r={r:032x}").expect("a String takes writes");
    }

    macro_rules! imm5 {
        ($f:ident, $offset:literal, $imm:expr, $($arg:expr),*) => {
            imm5!(@ $f, $offset, $imm, ($($arg),*);
                0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29 30
                31)
        };
        (@ $f:ident, $offset:literal, $imm:expr, $args:tt; $($n:literal)*) => {
            match $imm {
                $($n => imm5!(@call $f, { $n + $offset }, $args),)*
                _ => unreachable!("the immediate is below 32"),
            }
        };
        (@call $f:ident, $n:block, ($($arg:expr),*)) => {
            $f::<$n>($($arg),*)
        };
    }

    macro_rules! lane2 {
        ($f:ident, $lane:expr, $($arg:expr),*) => {
            match $lane {
                0 => $f::<0>($($arg),*),
                1 => $f::<1>($($arg),*),
                2 => $f::<2>($($arg),*),
                3 => $f::<3>($($arg),*),
                _ => unreachable!("the lane is below 4"),
            }
        };
    }

    struct Run {
        imm5: usize,
        lane: usize,
        a: uint8x16_t,
        b: uint8x16_t,
        hex_a: u128,
        hex_b: u128,
        scalar: u64,
    }

    impl Run {
        fn ab(&self) -> String {
            format!("a={:032x} b={:032x}", self.hex_a, self.hex_b)
        }
    }

    #[target_feature(enable = "neon,aes")]
    fn crypto_lines(o: &Run, out: &mut String) {
        let ab = o.ab();
        line(out, "vaeseq_u8", &ab, bits(vaeseq_u8(o.a, o.b)));
        let args = format!("a={:032x}", o.hex_a);
        line(out, "vaesmcq_u8", &args, bits(vaesmcq_u8(o.a)));
        line(out, "vaesdq_u8", &ab, bits(vaesdq_u8(o.a, o.b)));
        line(out, "vaesimcq_u8", &args, bits(vaesimcq_u8(o.a)));
        #[expect(clippy::cast_possible_truncation, reason = "takes lane 0 of `b`")]
        let (x, y) = (o.scalar, o.hex_b as u64);
        line(
            out,
            "vmull_p64",
            &format!("x={x:016x} y={y:016x}"),
            vmull_p64(x, y),
        );
        let (pa, pb) = (vreinterpretq_p64_u8(o.a), vreinterpretq_p64_u8(o.b));
        line(out, "vmull_high_p64", &ab, vmull_high_p64(pa, pb));
    }

    #[target_feature(enable = "neon")]
    fn word_lines(o: &Run, out: &mut String) {
        let ab = o.ab();
        let (a, b) = (vreinterpretq_u32_u8(o.a), vreinterpretq_u32_u8(o.b));
        line(out, "veorq_u8", &ab, bits(veorq_u8(o.a, o.b)));
        line(out, "vaddq_u8", &ab, bits(vaddq_u8(o.a, o.b)));
        let (wa, wb) = (vreinterpretq_u64_u8(o.a), vreinterpretq_u64_u8(o.b));
        let (to, from) = (o.lane % 2, o.lane / 2);
        let res = match (to, from) {
            (0, 0) => vcopyq_laneq_u64::<0, 0>(wa, wb),
            (0, _) => vcopyq_laneq_u64::<0, 1>(wa, wb),
            (_, 0) => vcopyq_laneq_u64::<1, 0>(wa, wb),
            _ => vcopyq_laneq_u64::<1, 1>(wa, wb),
        };
        line(
            out,
            "vcopyq_laneq_u64",
            &format!("n={to} m={from} {ab}"),
            bits(vreinterpretq_u8_u64(res)),
        );
        line(
            out,
            "veorq_u32",
            &ab,
            bits(vreinterpretq_u8_u32(veorq_u32(a, b))),
        );
        let res = vreinterpretq_u8_u32(lane2!(vextq_u32, o.lane, a, b));
        line(out, "vextq_u32", &format!("n={} {ab}", o.lane), bits(res));
        let res = vreinterpretq_u8_u32(imm5!(vshlq_n_u32, 0, o.imm5, a));
        let args = format!("n={} a={:032x}", o.imm5, o.hex_a);
        line(out, "vshlq_n_u32", &args, bits(res));
        let res = vreinterpretq_u8_u32(imm5!(vsriq_n_u32, 1, o.imm5, a, b));
        line(
            out,
            "vsriq_n_u32",
            &format!("n={} {ab}", o.imm5 + 1),
            bits(res),
        );
    }

    #[target_feature(enable = "neon")]
    fn lane_lines(o: &Run, out: &mut String) {
        let (a, hex_a, lane) = (vreinterpretq_u32_u8(o.a), o.hex_a, o.lane);
        let res = vreinterpretq_u8_u32(lane2!(vdupq_laneq_u32, lane, a));
        line(
            out,
            "vdupq_laneq_u32",
            &format!("n={lane} a={hex_a:032x}"),
            bits(res),
        );
        #[expect(
            clippy::cast_possible_truncation,
            reason = "takes the scalar's low bits"
        )]
        let (x8, x32) = (o.scalar as u8, o.scalar as u32);
        line(
            out,
            "vdupq_n_u8",
            &format!("x={x8:02x}"),
            bits(vdupq_n_u8(x8)),
        );
        let res = vreinterpretq_u8_u32(vdupq_n_u32(x32));
        line(out, "vdupq_n_u32", &format!("x={x32:08x}"), bits(res));
        let res = vreinterpretq_u8_u32(lane2!(vsetq_lane_u32, lane, x32, a));
        line(
            out,
            "vsetq_lane_u32",
            &format!("n={lane} x={x32:08x} a={hex_a:032x}"),
            bits(res),
        );
        let res = lane2!(vgetq_lane_u32, lane, a).into();
        line(
            out,
            "vgetq_lane_u32",
            &format!("n={lane} a={hex_a:032x}"),
            res,
        );
    }

    #[target_feature(enable = "neon,aes")]
    pub(super) fn run(runs: usize, out: &mut String) {
        let mut seed = 0x510e_527f_ade6_82d1_u64;
        for run in 0..runs {
            let (a, b) = (bytes(&mut seed), bytes(&mut seed));
            let o = Run {
                imm5: run % 32,
                lane: run % 4,
                a: reg(&a),
                b: reg(&b),
                hex_a: u128::from_le_bytes(a),
                hex_b: u128::from_le_bytes(b),
                scalar: next(&mut seed),
            };
            crypto_lines(&o, out);
            word_lines(&o, out);
            lane_lines(&o, out);
        }
    }

    pub(super) fn main() {
        assert!(
            std::arch::is_aarch64_feature_detected!("aes")
                && std::arch::is_aarch64_feature_detected!("pmull"),
            "the CPU has FEAT_AES and FEAT_PMULL"
        );
        let runs = std::env::args()
            .nth(1)
            .map_or(100_000, |n| n.parse().expect("a run count"));
        let mut out = String::new();
        #[expect(unsafe_code, reason = "calls a #[target_feature] function")]
        // SAFETY: the assertion above found `aes` and `pmull`, which the `aes` target feature
        // names together, and `neon` is in every aarch64 build.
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
    eprintln!("arm_kat_aes runs on aarch64 only");
}
