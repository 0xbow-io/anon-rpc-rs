#[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
mod kat {
    use core::arch::wasm32::{
        i8x16_shuffle, u32x4_shl, u32x4_shr, u64x2, u64x2_extract_lane, v128, v128_or, v128_store,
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

    macro_rules! shuffle {
        ($out:expr, $a:expr, $b:expr, $($i:literal)*) => {{
            let mut args = String::new();
            for (k, i) in [$($i),*].iter().enumerate() {
                write!(args, "i{k}={i} ").expect("a String takes writes");
            }
            write!(args, "a={:032x} b={:032x}", bits($a), bits($b)).expect("a String takes writes");
            line($out, "i8x16_shuffle", &args, i8x16_shuffle::<$($i),*>($a, $b));
        }};
    }

    pub fn run(runs: u32) {
        let mut seed = 0x9e37_79b9_7f4a_7c15;
        let mut halves = 0x510e_527f_ade6_82d1;
        let stdout = std::io::stdout();
        let mut stdout = stdout.lock();
        // Bound: one pass per run.
        for run in 0..runs {
            let mut out = String::new();
            let (a, b) = (operand(&mut seed), operand(&mut seed));
            let args = format!("a={:032x} b={:032x}", bits(a), bits(b));
            line(&mut out, "v128_or", &args, v128_or(a, b));

            shuffle!(&mut out, a, b, 2 3 0 1 6 7 4 5 10 11 8 9 14 15 12 13);
            shuffle!(&mut out, a, b, 3 0 1 2 7 4 5 6 11 8 9 10 15 12 13 14);
            shuffle!(&mut out, a, b, 31 0 29 2 27 4 25 6 23 8 21 10 19 12 17 14);
            shuffle!(&mut out, a, b, 1 30 3 28 5 26 7 24 9 22 11 20 13 18 15 16);

            let n = black_box(run % 66);
            let args = format!("n={n} a={:032x}", bits(a));
            line(&mut out, "u32x4_shl", &args, u32x4_shl(a, n));
            line(&mut out, "u32x4_shr", &args, u32x4_shr(a, n));

            let (x0, x1) = (black_box(next(&mut halves)), black_box(next(&mut halves)));
            let args = format!("x0={x0:016x} x1={x1:016x}");
            line(&mut out, "u64x2", &args, u64x2(x0, x1));
            for (n, lane) in [
                (0, u64x2_extract_lane::<0>(a)),
                (1, u64x2_extract_lane::<1>(a)),
            ] {
                writeln!(
                    out,
                    "u64x2_extract_lane n={n} a={:032x} r={lane:016x}",
                    bits(a)
                )
                .expect("a String takes writes");
            }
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

#[cfg(not(all(target_arch = "wasm32", target_feature = "simd128")))]
fn main() {
    eprintln!(
        "chacha20_poly1305_wasm_kat runs on wasm32 with simd128: use lean/wasm-simd128/kat.sh"
    );
}
