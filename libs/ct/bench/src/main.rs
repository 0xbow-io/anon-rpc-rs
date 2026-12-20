mod base64;
mod counting;
mod hex;
mod replaced;

use std::hint::black_box;
use std::time::Instant;

use ct_choice::{CtEq, CtOrd, CtSelect as _};
use ct_wipe::Wipe as _;
use subtle::{ConditionallySelectable as _, ConstantTimeEq, ConstantTimeLess};
use zeroize::Zeroize as _;

const USAGE: &str =
    "usage: ops <ours|incumbent|ecc|base64ct|base64-0.22|base64-0.23> <op> <iterations>";
const MAX_LEN: usize = 1 << 21;
const LIMBS: usize = 6;
const ENTRIES: usize = 16;

type Fe = [u64; LIMBS];
type Point = [Fe; 3];

fn word(i: usize, salt: u64) -> u64 {
    (u64::try_from(i).expect("an index fits") ^ salt)
        .wrapping_mul(0x9e37_79b9_7f4a_7c15)
        .rotate_left(17)
}

fn state(key: &[u32; 8]) -> [u32; 16] {
    let mut s = [0x6170_7865u32; 16];
    s[4..12].copy_from_slice(key);
    s
}

fn mix(s: &[u32; 16]) -> u32 {
    s.iter().fold(0u32, |sum, &w| sum.rotate_left(7) ^ w)
}

#[inline(never)]
fn case_ours_wipe_chacha_state(key: &[u32; 8]) -> u32 {
    let mut s = state(key);
    let out = mix(&s);
    s.wipe();
    out
}

#[inline(never)]
fn case_incumbent_wipe_chacha_state(key: &[u32; 8]) -> u32 {
    let mut s = state(key);
    let out = mix(&s);
    s.zeroize();
    out
}

fn round_keys(key: &[u8; 16]) -> [[u8; 16]; 15] {
    let mut keys = [*key; 15];
    for (i, row) in keys.iter_mut().enumerate() {
        row[0] ^= u8::try_from(i).expect("15 rows");
    }
    keys
}

fn fold(keys: &[[u8; 16]; 15]) -> u8 {
    keys.as_flattened().iter().fold(0u8, |sum, &b| sum ^ b)
}

#[inline(never)]
fn case_ours_wipe_aes_keys(key: &[u8; 16]) -> u8 {
    let mut keys = round_keys(key);
    let out = fold(&keys);
    keys.wipe();
    out
}

#[inline(never)]
fn case_incumbent_wipe_aes_keys(key: &[u8; 16]) -> u8 {
    let mut keys = round_keys(key);
    let out = fold(&keys);
    keys.zeroize();
    out
}

#[inline(never)]
fn case_ours_wipe(buffer: &mut [u8]) {
    buffer.wipe();
}

#[inline(never)]
fn case_incumbent_wipe(buffer: &mut [u8]) {
    buffer.zeroize();
}

#[inline(never)]
fn case_ours_wipe_vec(buffer: &mut Vec<u8>, len: usize) {
    buffer.wipe();
    buffer.resize(len, 0x5a);
}

#[inline(never)]
fn case_incumbent_wipe_vec(buffer: &mut Vec<u8>, len: usize) {
    buffer.zeroize();
    buffer.resize(len, 0x5a);
}

#[inline(never)]
fn case_ours_eq_16(a: &[u8; 16], b: &[u8; 16]) -> bool {
    CtEq::ct_eq(a, b).to_bool()
}

#[inline(never)]
fn case_incumbent_eq_16(a: &[u8; 16], b: &[u8; 16]) -> bool {
    ConstantTimeEq::ct_eq(&a[..], &b[..]).into()
}

#[inline(never)]
fn case_ours_eq_32(a: &[u8; 32], b: &[u8; 32]) -> bool {
    CtEq::ct_eq(a, b).to_bool()
}

#[inline(never)]
fn case_incumbent_eq_32(a: &[u8; 32], b: &[u8; 32]) -> bool {
    ConstantTimeEq::ct_eq(&a[..], &b[..]).into()
}

#[inline(never)]
fn case_ours_select_p384(a: &Fe, b: &Fe, bit: u64) -> Fe {
    Fe::ct_select(a, b, ct_choice::Choice::from_bit(bit))
}

#[inline(never)]
fn case_incumbent_select_p384(a: &Fe, b: &Fe, bit: u64) -> Fe {
    let choice = subtle::Choice::from(u8::try_from(bit).expect("a bit"));
    Fe::conditional_select(a, b, choice)
}

#[inline(never)]
fn case_ecc_select_p384(a: &Fe, b: &Fe, bit: u64) -> Fe {
    let mask = ecc_field::Choice::from_bit(bit).mask();
    core::array::from_fn(|i| a[i] ^ (mask & (a[i] ^ b[i])))
}

#[inline(never)]
fn case_ours_lookup_p384(table: &[Point; ENTRIES], digit: u64) -> Point {
    let mut out = [[0; LIMBS]; 3];
    for (index, entry) in (1u64..).zip(table) {
        out.ct_assign(entry, ct_choice::Choice::from_eq(index, digit));
    }
    out
}

#[inline(never)]
fn case_incumbent_lookup_p384(table: &[Point; ENTRIES], digit: u64) -> Point {
    let mut out = [[0; LIMBS]; 3];
    for (index, entry) in (1u64..).zip(table) {
        out.conditional_assign(entry, ConstantTimeEq::ct_eq(&index, &digit));
    }
    out
}

#[inline(never)]
fn case_ecc_lookup_p384(table: &[Point; ENTRIES], digit: u64) -> Point {
    let mut out = [[0; LIMBS]; 3];
    for (index, entry) in (1u64..).zip(table) {
        let mask = ecc_field::Choice::from_eq(index, digit).mask();
        for (row, from) in out.iter_mut().zip(entry) {
            for (o, f) in row.iter_mut().zip(from) {
                *o ^= mask & (*o ^ f);
            }
        }
    }
    out
}

#[inline(never)]
fn case_ours_lt_p384(a: &Fe, b: &Fe) -> bool {
    let mut lt = ct_choice::Choice::FALSE;
    let mut eq = ct_choice::Choice::TRUE;
    for i in (0..LIMBS).rev() {
        lt |= eq & CtOrd::ct_lt(&a[i], &b[i]);
        eq &= CtEq::ct_eq(&a[i], &b[i]);
    }
    lt.to_bool()
}

#[inline(never)]
fn case_incumbent_lt_p384(a: &Fe, b: &Fe) -> bool {
    let mut lt = subtle::Choice::from(0);
    let mut eq = subtle::Choice::from(1);
    for i in (0..LIMBS).rev() {
        lt |= eq & ConstantTimeLess::ct_lt(&a[i], &b[i]);
        eq &= ConstantTimeEq::ct_eq(&a[i], &b[i]);
    }
    lt.into()
}

fn table() -> [Point; ENTRIES] {
    core::array::from_fn(|e| {
        core::array::from_fn(|r| core::array::from_fn(|l| word(e * 31 + r * 7 + l, 3)))
    })
}

fn element(salt: u64) -> Fe {
    core::array::from_fn(|i| word(i, salt))
}

fn wipe_len(op: &str, prefix: &str) -> Option<usize> {
    op.strip_prefix(prefix)?
        .parse()
        .ok()
        .filter(|&len| len <= MAX_LEN)
}

fn run(imp: &str, op: &str, iterations: u64) -> Option<()> {
    let ours = match imp {
        "ours" => true,
        "incumbent" => false,
        "ecc" => return run_ecc(op, iterations),
        "base64ct" | "base64-0.23" if op.starts_with("b64-") => {
            return base64::run_crate(imp, op, iterations);
        }
        "base64ct" => return replaced::run(replaced::Imp::Base64ct, op, iterations),
        "base64-0.22" => return replaced::run(replaced::Imp::Base64_0_22, op, iterations),
        "base64-0.23" => return replaced::run(replaced::Imp::Base64_0_23, op, iterations),
        _ => return None,
    };
    if ours && op.starts_with("r64-") {
        return replaced::run(replaced::Imp::Ours, op, iterations);
    }
    if op.starts_with("hex-") {
        hex::run(ours, op, iterations)
    } else if op.starts_with("b64-") {
        base64::run(ours, op, iterations)
    } else if op.starts_with("wipe") {
        run_wipe(ours, op, iterations)
    } else {
        run_choice(ours, op, iterations)
    }
}

fn run_wipe(ours: bool, op: &str, iterations: u64) -> Option<()> {
    match op {
        "wipe-chacha-state" => {
            let key: [u32; 8] =
                core::array::from_fn(|i| u32::try_from(word(i, 1) >> 32).expect("32 bits"));
            let f = if ours {
                case_ours_wipe_chacha_state
            } else {
                case_incumbent_wipe_chacha_state
            };
            for _ in 0..iterations {
                black_box(f(black_box(&key)));
            }
        }
        "wipe-aes-keys" => {
            let key = [0x2bu8; 16];
            let f = if ours {
                case_ours_wipe_aes_keys
            } else {
                case_incumbent_wipe_aes_keys
            };
            for _ in 0..iterations {
                black_box(f(black_box(&key)));
            }
        }
        _ => {
            if let Some(len) = wipe_len(op, "wipe-vec-") {
                let mut buffer = vec![0x5au8; len];
                let f = if ours {
                    case_ours_wipe_vec
                } else {
                    case_incumbent_wipe_vec
                };
                for _ in 0..iterations {
                    f(black_box(&mut buffer), len);
                }
                black_box(&buffer);
            } else {
                let len = wipe_len(op, "wipe-")?;
                let mut buffer = vec![0x5au8; len];
                let f = if ours {
                    case_ours_wipe
                } else {
                    case_incumbent_wipe
                };
                for _ in 0..iterations {
                    f(black_box(&mut buffer));
                }
                black_box(&buffer);
            }
        }
    }
    Some(())
}

fn run_choice(ours: bool, op: &str, iterations: u64) -> Option<()> {
    match op {
        "eq-16" => {
            let (a, b) = ([7u8; 16], [7u8; 16]);
            let f = if ours {
                case_ours_eq_16
            } else {
                case_incumbent_eq_16
            };
            for _ in 0..iterations {
                black_box(f(black_box(&a), black_box(&b)));
            }
        }
        "eq-32" => {
            let (a, b) = ([7u8; 32], [7u8; 32]);
            let f = if ours {
                case_ours_eq_32
            } else {
                case_incumbent_eq_32
            };
            for _ in 0..iterations {
                black_box(f(black_box(&a), black_box(&b)));
            }
        }
        "select-p384" => {
            let (a, b) = (element(5), element(9));
            let f = if ours {
                case_ours_select_p384
            } else {
                case_incumbent_select_p384
            };
            for i in 0..iterations {
                black_box(f(black_box(&a), black_box(&b), black_box(i & 1)));
            }
        }
        "lookup-p384" => {
            let table = table();
            let f = if ours {
                case_ours_lookup_p384
            } else {
                case_incumbent_lookup_p384
            };
            for i in 0..iterations {
                black_box(f(black_box(&table), black_box(i % 17)));
            }
        }
        "lt-p384" => {
            let (a, b) = (element(5), element(9));
            let f = if ours {
                case_ours_lt_p384
            } else {
                case_incumbent_lt_p384
            };
            for _ in 0..iterations {
                black_box(f(black_box(&a), black_box(&b)));
            }
        }
        _ => return None,
    }
    Some(())
}

fn run_ecc(op: &str, iterations: u64) -> Option<()> {
    match op {
        "select-p384" => {
            let (a, b) = (element(5), element(9));
            for i in 0..iterations {
                black_box(case_ecc_select_p384(
                    black_box(&a),
                    black_box(&b),
                    black_box(i & 1),
                ));
            }
        }
        "lookup-p384" => {
            let table = table();
            for i in 0..iterations {
                black_box(case_ecc_lookup_p384(black_box(&table), black_box(i % 17)));
            }
        }
        _ => return None,
    }
    Some(())
}

fn main() -> std::process::ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [imp, op, iterations] = args.as_slice() else {
        eprintln!("{USAGE}");
        return std::process::ExitCode::FAILURE;
    };
    let Ok(iterations) = iterations.parse::<u64>() else {
        eprintln!("{USAGE}");
        return std::process::ExitCode::FAILURE;
    };
    #[expect(clippy::disallowed_methods, reason = "the bench times the operation")]
    let start = Instant::now();
    let (ran, allocations, bytes) = counting::count(|| run(imp, op, iterations));
    let elapsed = start.elapsed().as_nanos();
    if ran.is_none() {
        eprintln!("ops: {imp} has no operation {op}");
        return std::process::ExitCode::FAILURE;
    }
    println!("wall_ns_per_op {}", elapsed / u128::from(iterations.max(1)));
    println!("heap_allocations {allocations}");
    println!("heap_bytes {bytes}");
    std::process::ExitCode::SUCCESS
}
