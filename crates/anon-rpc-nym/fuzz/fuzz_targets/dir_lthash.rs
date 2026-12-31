#![no_main]

use anon_rpc_nym::dir::lthash::{LTHASH_LANES, LtHash16};
use libfuzzer_sys::fuzz_target;

const LTHASH_BYTES: usize = LTHASH_LANES * 2;

fn upstream_lanes(element: &[u8], lanes: &mut [u16; LTHASH_LANES]) {
    let mut expanded = [0u8; LTHASH_BYTES];
    let mut hasher = blake3_upstream::Hasher::new();
    hasher.update(element);
    hasher.finalize_xof().fill(&mut expanded);
    for (lane, pair) in lanes.iter_mut().zip(expanded.as_chunks::<2>().0) {
        *lane = lane.wrapping_add(u16::from_le_bytes(*pair));
    }
}

fuzz_target!(|input: &[u8]| {
    let mut ours = LtHash16::new();
    let mut scratch = [0u8; LTHASH_BYTES];
    let mut lanes = [0u16; LTHASH_LANES];
    let mut rest = input;
    // Bound: each turn consumes the length byte of `rest`.
    while let Some((&len, tail)) = rest.split_first() {
        let (element, tail) = tail.split_at(usize::from(len).min(tail.len()));
        ours.add(element, &mut scratch);
        upstream_lanes(element, &mut lanes);
        rest = tail;
    }
    let mut expected = [0u8; LTHASH_BYTES];
    for (pair, lane) in expected.as_chunks_mut::<2>().0.iter_mut().zip(lanes) {
        *pair = lane.to_le_bytes();
    }
    assert_eq!(ours.to_bytes(), expected);
    assert_eq!(LtHash16::from_bytes(&expected).to_bytes(), expected);
    assert_eq!(ours.digest(), *blake3_upstream::hash(&expected).as_bytes());
});
