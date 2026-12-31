const WORD: usize = 8;

fn word_of(mask: [u8; 4]) -> u64 {
    u64::from_ne_bytes([
        mask[0], mask[1], mask[2], mask[3], mask[0], mask[1], mask[2], mask[3],
    ])
}

pub fn mask_in_place(payload: &mut [u8], mask: [u8; 4]) {
    let key = word_of(mask);
    let (words, rest) = payload.as_chunks_mut::<WORD>();
    // Bound: one iteration for each 8-byte word of the payload.
    for word in words {
        *word = (u64::from_ne_bytes(*word) ^ key).to_ne_bytes();
    }
    // Bound: at most 7 trailing bytes, which start at a multiple of 4.
    for (byte, key) in rest.iter_mut().zip(mask.iter().cycle()) {
        *byte ^= key;
    }
}

pub fn mask_into(payload: &[u8], out: &mut [u8], mask: [u8; 4]) {
    assert!(
        out.len() == payload.len(),
        "the masked copy is as long as the payload"
    );
    let key = word_of(mask);
    let (words, rest) = payload.as_chunks::<WORD>();
    let (out_words, out_rest) = out.as_chunks_mut::<WORD>();
    // Bound: one iteration for each 8-byte word of the payload.
    for (to, from) in out_words.iter_mut().zip(words) {
        *to = (u64::from_ne_bytes(*from) ^ key).to_ne_bytes();
    }
    // Bound: at most 7 trailing bytes, which start at a multiple of 4.
    for ((to, from), key) in out_rest.iter_mut().zip(rest).zip(mask.iter().cycle()) {
        *to = from ^ key;
    }
}
