#![no_main]

use libfuzzer_sys::fuzz_target;
use xtask_fuzz::check_semver;

fuzz_target!(|data: &[u8]| {
    let Ok(text) = std::str::from_utf8(data) else {
        return;
    };
    let (left, right) = text.split_once('\n').unwrap_or((text, ""));
    if let Err(difference) = check_semver(left, right) {
        panic!("{difference}");
    }
});
