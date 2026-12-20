#![no_main]

use anon_rpc_tor::order::{sort_by_key, sort_by_prefix};
use libfuzzer_sys::fuzz_target;

const KEY_LEN: usize = 3;

type Item = ([u8; KEY_LEN], usize);

fuzz_target!(|data: &[u8]| {
    let Some((&shift, rest)) = data.split_first() else {
        return;
    };
    let items: Vec<Item> = rest
        .as_chunks::<KEY_LEN>()
        .0
        .iter()
        .enumerate()
        .map(|(at, &key)| (key, at))
        .collect();
    let mut expected = items.clone();
    expected.sort_by_key(|&(key, _)| key);
    let mut heap = items.clone();
    sort_by_key(&mut heap, |&item| item);
    assert_eq!(heap, expected, "heapsort orders as core's stable sort");
    let prefix = |&(key, _): &Item| {
        let mut wide = [0u8; 8];
        wide[..KEY_LEN].copy_from_slice(&key);
        u64::from_be_bytes(wide) >> (shift % 64)
    };
    let mut buckets = items;
    sort_by_prefix(&mut buckets, prefix, |&item| item);
    assert_eq!(
        buckets, expected,
        "the bucket sort orders as core's stable sort"
    );
});
