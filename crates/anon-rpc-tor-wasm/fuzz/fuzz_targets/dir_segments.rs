#![no_main]

use anon_rpc_tor_wasm::dirstore::{
    self, Header, MD_KEYS, MD_TEXT_LEN_MAX, NO_SEGMENT, SEGMENT_HEADER_LEN, SEGMENTS_MAX,
};
use libfuzzer_sys::fuzz_target;

const LEN_FIELD: usize = 2;

fn split(data: &[u8]) -> (u8, Vec<&[u8]>) {
    let Some((&mask, mut rest)) = data.split_first() else {
        return (0, Vec::new());
    };
    let mut pieces = Vec::new();
    while pieces.len() < SEGMENTS_MAX && rest.len() >= LEN_FIELD {
        let len = usize::from(u16::from_le_bytes([rest[0], rest[1]]));
        rest = &rest[LEN_FIELD..];
        let len = len.min(rest.len());
        pieces.push(&rest[..len]);
        rest = &rest[len..];
    }
    (mask, pieces)
}

fn as_values(pieces: &[Vec<u8>], mask: u8) -> [Option<Vec<u8>>; SEGMENTS_MAX] {
    core::array::from_fn(|index| {
        let present = mask & (1 << index) == 0;
        pieces.get(index).filter(|_| present).cloned()
    })
}

fn raw(pieces: &[&[u8]], mask: u8) {
    let values: Vec<Vec<u8>> = pieces.iter().map(|piece| piece.to_vec()).collect();
    let Some(assembled) = dirstore::assemble(as_values(&values, mask)) else {
        return;
    };
    assert_eq!(assembled.ids.len(), assembled.chain.count);
    assert!(assembled.chain.count <= SEGMENTS_MAX);
    assert_eq!(assembled.text.len() as u64, assembled.chain.len_bytes);
    assert!(assembled.text.len() <= MD_TEXT_LEN_MAX);
    let mut expected = Vec::new();
    let mut prev = NO_SEGMENT;
    for (index, value) in values.iter().take(assembled.chain.count).enumerate() {
        let header = dirstore::header(value).expect("an accepted segment has a header");
        assert_eq!(
            header.prev, prev,
            "segment {index} follows the one before it"
        );
        assert_eq!(header.offset, expected.len() as u64);
        assert_eq!(header.id, assembled.ids[index]);
        prev = header.id;
        expected.extend_from_slice(&value[SEGMENT_HEADER_LEN..]);
    }
    assert_eq!(assembled.text, expected);
}

fn written(pieces: &[&[u8]], mask: u8) {
    let mut values = Vec::new();
    let mut prev = NO_SEGMENT;
    let mut offset = 0u64;
    for (index, body) in pieces.iter().enumerate() {
        let id = (index as u64 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1;
        values.push(dirstore::segment(Header { id, prev, offset }, body));
        prev = id;
        offset += body.len() as u64;
    }
    let cut = mask.trailing_ones() as usize;
    let forged = usize::from(mask >> 4) % SEGMENTS_MAX;
    if mask & 0x08 != 0
        && forged > 0
        && let Some(value) = values.get_mut(forged)
    {
        value[12] ^= 1;
    }
    let absent: u8 = if cut < SEGMENTS_MAX { 1 << cut } else { 0 };
    let mut fits = 0;
    let mut total = 0;
    for body in pieces {
        if total + body.len() > MD_TEXT_LEN_MAX {
            break;
        }
        total += body.len();
        fits += 1;
    }
    let Some(assembled) = dirstore::assemble(as_values(&values, absent)) else {
        assert!(
            values.is_empty() || cut == 0 || fits == 0,
            "an intact first segment within the bound loads"
        );
        return;
    };
    let mut count = values.len().min(cut.max(1)).min(fits);
    if mask & 0x08 != 0 && forged > 0 {
        count = count.min(forged);
    }
    assert_eq!(assembled.chain.count, count.min(values.len()));
    let expected: Vec<u8> = pieces[..assembled.chain.count].concat();
    assert_eq!(assembled.text, expected);
    assert!(assembled.chain.count <= MD_KEYS.len());
}

fuzz_target!(|data: &[u8]| {
    let (mask, pieces) = split(data);
    raw(&pieces, mask);
    written(&pieces, mask);
});
