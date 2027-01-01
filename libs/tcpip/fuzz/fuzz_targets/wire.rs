#![no_main]

use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    if let Err(failure) = tcpip_fuzz::wire::compare(data) {
        panic!("{failure}");
    }
    if let Err(failure) = tcpip_fuzz::wire::compare(&tcpip_fuzz::wire::repair(data)) {
        panic!("after repairing checksums: {failure}");
    }
});
