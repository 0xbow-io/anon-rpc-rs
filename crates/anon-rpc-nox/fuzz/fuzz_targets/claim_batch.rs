#![no_main]

use anon_rpc_nox::claim::{read_batch, write_batch, Item};

libfuzzer_sys::fuzz_target!(|data: &[u8]| {
    let Ok(mut batch) = read_batch(data) else {
        return;
    };
    let mut items: Vec<Item<'_>> = Vec::new();
    // Bound: the batch reader refuses more items than its header names.
    loop {
        match batch.next_item() {
            Ok(Some(item)) => items.push(item),
            Ok(None) => break,
            Err(_) => return,
        }
    }
    let mut again = Vec::new();
    write_batch(&items, &mut again);
    assert_eq!(&again[..], data);
});
