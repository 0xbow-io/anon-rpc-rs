#![no_main]

use libfuzzer_sys::fuzz_target;
use oracle::Digest;

const SPLITS_MAX: usize = 8;

fuzz_target!(|data: &[u8]| {
    let Some((&splits, message)) = data.split_first() else {
        return;
    };
    let mut kernel = ours::Sha1::new();
    let mut portable = ours::Sha1::new_portable();
    let mut oracle = oracle::Sha1::new();
    let mut rest = message;
    for split in 0..usize::from(splits) % SPLITS_MAX {
        let at = (usize::from(splits) * 37 + split * 131) % (rest.len() + 1);
        let (head, tail) = rest.split_at(at);
        kernel.update(head);
        portable.update(head);
        oracle.update(head);
        rest = tail;
    }
    kernel.update(rest);
    portable.update(rest);
    oracle.update(rest);
    let expected: [u8; 20] = oracle.finalize().into();
    assert_eq!(kernel.finalize(), expected);
    assert_eq!(portable.finalize(), expected);
});
