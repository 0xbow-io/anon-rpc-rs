#[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
mod kat {
    use core::arch::wasm32::{
        i32x4_add, i32x4_mul, i32x4_shuffle, i32x4_sub, i64x2_add, i64x2_shl, u32x4,
        u32x4_extract_lane, u32x4_splat, u64x2, u64x2_extmul_high_u32x4, u64x2_extmul_low_u32x4,
        u64x2_extract_lane, u64x2_shr, v128, v128_and, v128_xor,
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
        black_box(if lo.is_multiple_of(16) {
            u64x2(u64::MAX, hi | 0xffff_ffff)
        } else {
            u64x2(lo, hi)
        })
    }

    fn bits(v: v128) -> u128 {
        u128::from(u64x2_extract_lane::<1>(v)) << 64 | u128::from(u64x2_extract_lane::<0>(v))
    }

    fn line(out: &mut String, name: &str, args: &str, r: u128) {
        writeln!(out, "{name} {args} r={r:032x}").expect("a String takes writes");
    }

    fn binary(out: &mut String, name: &str, a: v128, b: v128, r: v128) {
        let args = format!("a={:032x} b={:032x}", bits(a), bits(b));
        line(out, name, &args, bits(r));
    }

    pub fn run(runs: u32) {
        let mut seed = 0x9e37_79b9_7f4a_7c15;
        let stdout = std::io::stdout();
        let mut stdout = stdout.lock();
        // Bound: one pass per run.
        for run in 0..runs {
            let mut out = String::new();
            let (a, b) = (operand(&mut seed), operand(&mut seed));
            binary(&mut out, "i32x4_add", a, b, i32x4_add(a, b));
            binary(&mut out, "i32x4_sub", a, b, i32x4_sub(a, b));
            binary(&mut out, "i32x4_mul", a, b, i32x4_mul(a, b));
            binary(&mut out, "i64x2_add", a, b, i64x2_add(a, b));
            binary(&mut out, "v128_and", a, b, v128_and(a, b));
            binary(&mut out, "v128_xor", a, b, v128_xor(a, b));
            let low = u64x2_extmul_low_u32x4(a, b);
            binary(&mut out, "u64x2_extmul_low_u32x4", a, b, low);
            let high = u64x2_extmul_high_u32x4(a, b);
            binary(&mut out, "u64x2_extmul_high_u32x4", a, b, high);

            let mut shuffle = |indices: &str, r: v128| {
                let args = format!("{indices} a={:032x} b={:032x}", bits(a), bits(b));
                line(&mut out, "i32x4_shuffle", &args, bits(r));
            };
            shuffle("i0=0 i1=2 i2=4 i3=6", i32x4_shuffle::<0, 2, 4, 6>(a, b));
            shuffle("i0=7 i1=1 i2=3 i3=5", i32x4_shuffle::<7, 1, 3, 5>(a, b));
            shuffle("i0=5 i1=0 i2=6 i3=3", i32x4_shuffle::<5, 0, 6, 3>(a, b));

            let n = black_box(run % 130);
            let args = format!("n={n} a={:032x}", bits(a));
            line(&mut out, "i64x2_shl", &args, bits(i64x2_shl(a, n)));
            line(&mut out, "u64x2_shr", &args, bits(u64x2_shr(a, n)));

            let mut extract = |n: u32, r: u32| {
                let args = format!("n={n} a={:032x}", bits(a));
                line(&mut out, "u32x4_extract_lane", &args, r.into());
            };
            extract(0, u32x4_extract_lane::<0>(a));
            extract(1, u32x4_extract_lane::<1>(a));
            extract(2, u32x4_extract_lane::<2>(a));
            extract(3, u32x4_extract_lane::<3>(a));

            let x = black_box([next(&mut seed), next(&mut seed)]);
            let [x0, x2] = x.map(|x| u32::try_from(x >> 32).expect("32 bits"));
            let [x1, x3] = x.map(|x| u32::try_from(x & 0xffff_ffff).expect("32 bits"));
            let args = format!("x0={x0:08x} x1={x1:08x} x2={x2:08x} x3={x3:08x}");
            line(&mut out, "u32x4", &args, bits(u32x4(x0, x1, x2, x3)));
            let args = format!("x0={x0:08x}");
            line(&mut out, "u32x4_splat", &args, bits(u32x4_splat(x0)));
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
    eprintln!("x25519_wasm_kat runs on wasm32 with simd128: use lean/wasm-simd128/kat.sh");
}
