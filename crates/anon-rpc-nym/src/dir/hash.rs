pub const LTHASH_BYTES: usize = 2048;

pub fn blake3_32(data: &[u8]) -> [u8; 32] {
    blake3::hash(data)
}

pub fn blake3_xof_lanes(element: &[u8], out: &mut [u8; LTHASH_BYTES]) {
    blake3::hash_xof(element, out);
}

pub fn sha256(parts: &[&[u8]]) -> [u8; 32] {
    let mut hasher = sha2_hmac::Sha256::new();
    for part in parts {
        hasher.update_unwiped(part);
    }
    hasher.finalize_unwiped()
}
