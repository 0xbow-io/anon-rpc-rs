#![no_main]

use libfuzzer_sys::fuzz_target;
use xtask_fuzz::{Verdict, compare_toml};

fuzz_target!(|data: &[u8]| {
    let Ok(text) = std::str::from_utf8(data) else {
        return;
    };
    let (verdict, detail) = compare_toml(text);
    assert!(verdict != Verdict::Bad, "{detail}\n{text}");
});
