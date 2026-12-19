#[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
mod kat {
    use core::arch::wasm32::{
        i8x16_shuffle, i32x4_shuffle, i64x2_shuffle, u64x2, v128, v128_store,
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
        ($out:expr, $name:literal, $f:ident, $a:expr, $b:expr, $($i:literal)*) => {{
            let mut args = String::new();
            for (k, i) in [$($i),*].iter().enumerate() {
                write!(args, "i{k}={i} ").expect("a String takes writes");
            }
            write!(args, "a={:032x} b={:032x}", bits($a), bits($b)).expect("a String takes writes");
            line($out, $name, &args, $f::<$($i),*>($a, $b));
        }};
    }

    pub fn run(runs: u32) {
        let mut seed = 0x3c6e_f372_fe94_f82b;
        let stdout = std::io::stdout();
        let mut stdout = stdout.lock();
        // Bound: one pass per run.
        for _ in 0..runs {
            let mut out = String::new();
            let (a, b) = (operand(&mut seed), operand(&mut seed));

            shuffle!(&mut out, "i8x16_shuffle", i8x16_shuffle, a, b, 3 2 1 0 7 6 5 4 11 10 9 8 15 14 13 12);
            shuffle!(&mut out, "i8x16_shuffle", i8x16_shuffle, a, b, 7 6 5 4 3 2 1 0 15 14 13 12 11 10 9 8);

            shuffle!(&mut out, "i32x4_shuffle", i32x4_shuffle, a, b, 1 2 3 4);
            shuffle!(&mut out, "i32x4_shuffle", i32x4_shuffle, a, b, 2 2 3 3);
            shuffle!(&mut out, "i32x4_shuffle", i32x4_shuffle, a, b, 0 2 4 4);
            shuffle!(&mut out, "i32x4_shuffle", i32x4_shuffle, a, b, 0 0 1 1);
            shuffle!(&mut out, "i32x4_shuffle", i32x4_shuffle, a, b, 4 4 0 2);
            shuffle!(&mut out, "i64x2_shuffle", i64x2_shuffle, a, b, 1 2);
            shuffle!(&mut out, "i64x2_shuffle", i64x2_shuffle, a, b, 0 3);
            shuffle!(&mut out, "i64x2_shuffle", i64x2_shuffle, a, b, 2 1);
            shuffle!(&mut out, "i64x2_shuffle", i64x2_shuffle, a, b, 3 0);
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
    eprintln!("sha2_hmac_wasm_kat runs on wasm32 with simd128: use lean/wasm-simd128/kat.sh");
}
