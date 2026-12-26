#[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
mod kat {
    use core::arch::wasm32::{
        u16x8, u16x8_add, u16x8_extadd_pairwise_u8x16, u16x8_extend_high_u8x16,
        u16x8_extend_low_u8x16, u16x8_splat, u32x4_extadd_pairwise_u16x8, u32x4_extmul_high_u16x8,
        u32x4_extmul_low_u16x8, u64x2, v128, v128_store,
    };
    use std::fmt::Write as _;
    use std::hint::black_box;
    use std::io::Write as _;

    fn next(seed: &mut u64) -> u64 {
        *seed ^= *seed << 13;
        *seed ^= *seed >> 7;
        *seed ^= *seed << 17;
        *seed
    }

    fn operand(seed: &mut u64) -> v128 {
        let (lo, hi) = (next(seed), next(seed));
        black_box(u64x2(lo, hi))
    }

    #[expect(unsafe_code, reason = "a SIMD store writes through a pointer")]
    fn bits(v: v128) -> u128 {
        let mut out = 0u128;
        // SAFETY: `out` is 16 writable octets, and `v128_store` writes 16.
        unsafe { v128_store((&raw mut out).cast(), v) };
        out
    }

    fn line(out: &mut String, name: &str, args: &str, r: v128) {
        writeln!(out, "{name} {args} r={:032x}", bits(r)).expect("a String takes writes");
    }

    pub fn run(runs: u32) {
        let mut seed = 0x9e37_79b9_7f4a_7c15;
        let stdout = std::io::stdout();
        let mut stdout = stdout.lock();
        // Bound: one pass per run.
        for _ in 0..runs {
            let mut out = String::new();
            let (a, b) = (operand(&mut seed), operand(&mut seed));
            let ab = format!("a={:032x} b={:032x}", bits(a), bits(b));
            let a1 = format!("a={:032x}", bits(a));
            line(&mut out, "i16x8_add", &ab, u16x8_add(a, b));
            line(
                &mut out,
                "i16x8_extadd_pairwise_u8x16",
                &a1,
                u16x8_extadd_pairwise_u8x16(a),
            );
            line(
                &mut out,
                "i16x8_extend_low_u8x16",
                &a1,
                u16x8_extend_low_u8x16(a),
            );
            line(
                &mut out,
                "i16x8_extend_high_u8x16",
                &a1,
                u16x8_extend_high_u8x16(a),
            );
            line(
                &mut out,
                "i32x4_extadd_pairwise_u16x8",
                &a1,
                u32x4_extadd_pairwise_u16x8(a),
            );
            line(
                &mut out,
                "i32x4_extmul_low_u16x8",
                &ab,
                u32x4_extmul_low_u16x8(a, b),
            );
            line(
                &mut out,
                "i32x4_extmul_high_u16x8",
                &ab,
                u32x4_extmul_high_u16x8(a, b),
            );
            let w = next(&mut seed);
            let x: [u16; 8] = core::array::from_fn(|k| {
                black_box((w.rotate_left(8 * k as u32) ^ (w >> 13)) as u16)
            });
            let mut xs = String::new();
            for (k, x) in x.iter().enumerate() {
                write!(xs, "x{k}={x:04x} ").expect("a String takes writes");
            }
            line(
                &mut out,
                "u16x8",
                xs.trim_end(),
                u16x8(x[0], x[1], x[2], x[3], x[4], x[5], x[6], x[7]),
            );
            line(
                &mut out,
                "u16x8_splat",
                &format!("x0={:04x}", x[0]),
                u16x8_splat(x[0]),
            );
            stdout
                .write_all(out.as_bytes())
                .expect("stdout takes writes");
        }
    }
}

#[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
fn main() {
    let runs = std::env::args().nth(1).map_or(100_000, |runs| {
        runs.parse().expect("the argument is a number of runs")
    });
    kat::run(runs);
}
