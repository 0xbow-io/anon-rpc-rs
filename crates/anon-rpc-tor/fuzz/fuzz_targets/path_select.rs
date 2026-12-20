#![no_main]

#[path = "path_bytes.rs"]
mod bytes;
#[path = "path_checks.rs"]
mod checks;
#[path = "path_net.rs"]
mod net;

use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| checks::run(data));
