#[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
mod kat {
    use core::arch::wasm32::{u64x2, u64x2_splat, v128, v128_andnot, v128_store};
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
        let mut seed = 0xbb67_ae85_84ca_a73b;
        let stdout = std::io::stdout();
        let mut stdout = stdout.lock();
        // Bound: one pass per run.
        for _ in 0..runs {
            let mut out = String::new();
            let (a, b) = (operand(&mut seed), operand(&mut seed));
            let args = format!("a={:032x} b={:032x}", bits(a), bits(b));
            line(&mut out, "v128_andnot", &args, v128_andnot(a, b));
            let x = black_box(next(&mut seed));
            line(
                &mut out,
                "u64x2_splat",
                &format!("x0={x:016x}"),
                u64x2_splat(x),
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

#[cfg(not(all(target_arch = "wasm32", target_feature = "simd128")))]
fn main() {
    eprintln!("keccak_kmac_wasm_kat runs on wasm32 with simd128: use lean/wasm-simd128/kat.sh");
}
