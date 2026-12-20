#![no_main]

libfuzzer_sys::fuzz_target!(|data: &[u8]| {
    anon_rpc_wire_fuzz::check(data, &mut anon_rpc_wire_fuzz::Counts::default());
});
