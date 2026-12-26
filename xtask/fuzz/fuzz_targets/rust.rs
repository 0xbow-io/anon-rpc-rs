#![no_main]

use libfuzzer_sys::fuzz_target;
use xtask_fuzz::{Outcome, compare_rust};

fuzz_target!(|data: &[u8]| {
    let Ok(text) = std::str::from_utf8(data) else {
        return;
    };
    match compare_rust(text) {
        Outcome::BothRefuse | Outcome::Equal | Outcome::OursRefusesOnly(_) => {}
        Outcome::TheirsRefusesOnly(error) => {
            panic!("ours accepts what syn refuses ({error}):\n{text}")
        }
        Outcome::Differ(difference) => panic!("{difference}\n{text}"),
    }
});
