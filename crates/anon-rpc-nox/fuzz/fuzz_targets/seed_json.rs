#![no_main]

use anon_rpc_nox::json::{self, JsonError};
use anon_rpc_nox::topology::parse_seed;

libfuzzer_sys::fuzz_target!(|data: &[u8]| {
    let ours = json::parse(data).map(drop);
    let theirs = match serde_json::from_slice::<serde_json::Value>(data) {
        Ok(_) => true,
        Err(error) if error.to_string().starts_with("number out of range") => return,
        Err(_) => false,
    };
    let text = String::from_utf8_lossy(data);
    match (ours, theirs) {
        (Ok(()), false) => panic!("we read JSON serde_json refuses: {text}"),
        (Err(JsonError::Syntax), true) => panic!("we refuse JSON serde_json reads: {text}"),
        _ => {}
    }
    let _ = parse_seed(data);
});
