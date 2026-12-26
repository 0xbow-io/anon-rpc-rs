#![allow(clippy::print_stdout, reason = "the example's output is its report")]
#![cfg_attr(
    all(target_arch = "wasm32", target_os = "unknown"),
    expect(unsafe_code, reason = "the example's two imports from the host")
)]

const TOTAL_BYTES: u32 = 4 << 20;
const TOTAL: usize = TOTAL_BYTES as usize;
const SHAPES: [usize; 8] = [1, 31, 255, 256, 257, 4_096, 65_536, 65_537];
const DRAWS: usize = 1_000;
const CHI_LOW: f64 = 120.0;
const CHI_HIGH: f64 = 390.0;

fn main() {
    install();
    let mut lines = Vec::new();
    let passed = check(&mut lines);
    for line in &lines {
        emit(line);
    }
    if !passed {
        std::process::exit(1);
    }
}

fn check(lines: &mut Vec<String>) -> bool {
    let mut counts = [0_u32; 256];
    let mut buffer = vec![0_u8; *SHAPES.iter().max().unwrap_or(&1)];
    let mut drawn = 0;
    let mut passed = true;
    let mut shape = 0;
    // Bound: each pass adds at least one byte to `drawn`, up to `TOTAL`.
    while drawn < TOTAL {
        let length = SHAPES[shape % SHAPES.len()].min(TOTAL - drawn);
        shape += 1;
        let chunk = &mut buffer[..length];
        chunk.fill(0);
        if let Err(error) = os_entropy::fill_entropy(chunk) {
            lines.push(format!("FAIL: a fill of {length} bytes failed: {error}"));
            return false;
        }
        if length >= 64 && chunk.iter().all(|byte| *byte == chunk[0]) {
            lines.push(format!("FAIL: a fill of {length} bytes is constant"));
            passed = false;
        }
        for byte in chunk.iter() {
            counts[usize::from(*byte)] += 1;
        }
        drawn += length;
    }
    let expected = f64::from(TOTAL_BYTES) / 256.0;
    let chi = counts
        .iter()
        .map(|count| (f64::from(*count) - expected).powi(2) / expected)
        .sum::<f64>();
    if !(CHI_LOW..=CHI_HIGH).contains(&chi) {
        lines.push(format!(
            "FAIL: chi-square {chi:.1} outside {CHI_LOW}..{CHI_HIGH}"
        ));
        passed = false;
    }
    let mut seen = std::collections::BTreeSet::new();
    let mut first = [0_u8; 32];
    for index in 0..DRAWS {
        let mut draw = [0_u8; 32];
        if os_entropy::fill_entropy(&mut draw).is_err() {
            lines.push(String::from("FAIL: a 32-byte draw failed"));
            return false;
        }
        if index == 0 {
            first = draw;
        }
        seen.insert(draw);
    }
    if seen.len() != DRAWS {
        lines.push(format!(
            "FAIL: {} of {DRAWS} draws repeat",
            DRAWS - seen.len()
        ));
        passed = false;
    }
    let mut fingerprint = [0_u8; 8];
    fingerprint.copy_from_slice(&first[..8]);
    let fingerprint = u64::from_be_bytes(fingerprint);
    lines.push(format!(
        "os-entropy sanity {}: {TOTAL} bytes, chi-square {chi:.1} (255 df), {} distinct of {DRAWS} draws, fingerprint {fingerprint:016x}",
        if passed { "ok" } else { "FAILED" },
        seen.len(),
    ));
    passed
}

#[cfg(all(target_arch = "wasm32", target_os = "unknown"))]
mod host {
    #[link(wasm_import_module = "env")]
    unsafe extern "C" {
        pub(super) fn fill_random(ptr: *mut u8, len: usize) -> u32;
        pub(super) fn report(ptr: *const u8, len: usize);
    }
}

#[cfg(all(target_arch = "wasm32", target_os = "unknown"))]
fn install() {
    // SAFETY: the host writes at most `chunk.len()` bytes at `chunk`'s address.
    os_entropy::install_host_entropy(|chunk| unsafe {
        host::fill_random(chunk.as_mut_ptr(), chunk.len()) == 0
    });
}

#[cfg(not(all(target_arch = "wasm32", target_os = "unknown")))]
const fn install() {}

#[cfg(all(target_arch = "wasm32", target_os = "unknown"))]
fn emit(line: &str) {
    // SAFETY: the host reads `line.len()` bytes at `line`'s address.
    unsafe { host::report(line.as_ptr(), line.len()) };
}

#[cfg(not(all(target_arch = "wasm32", target_os = "unknown")))]
fn emit(line: &str) {
    println!("{line}");
}
