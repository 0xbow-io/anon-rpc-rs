use chacha20_poly1305::chacha20;
use ct_wipe::Wipe;

const LEFT_LEN: usize = 32;
const HASH_KEY_LEN: usize = 64;
pub const KEY_LEN: usize = 2 * (LEFT_LEN + HASH_KEY_LEN);

pub struct Key([u8; KEY_LEN]);

impl Key {
    pub fn zero() -> Self {
        Self([0; KEY_LEN])
    }

    fn split(&self) -> ([&[u8; LEFT_LEN]; 2], [&[u8; HASH_KEY_LEN]; 2]) {
        const EMPTY: ([&[u8; LEFT_LEN]; 2], [&[u8; HASH_KEY_LEN]; 2]) =
            ([&[0; LEFT_LEN]; 2], [&[0; HASH_KEY_LEN]; 2]);
        let split = || {
            let (first, rest) = self.0.split_first_chunk::<LEFT_LEN>()?;
            let (second, rest) = rest.split_first_chunk::<HASH_KEY_LEN>()?;
            let (third, rest) = rest.split_first_chunk::<LEFT_LEN>()?;
            let (fourth, _) = rest.split_first_chunk::<HASH_KEY_LEN>()?;
            Some(([first, third], [second, fourth]))
        };
        let parts = split();
        assert!(parts.is_some(), "the key holds exactly its four parts");
        parts.unwrap_or(EMPTY)
    }
}

impl AsMut<[u8]> for Key {
    fn as_mut(&mut self) -> &mut [u8] {
        &mut self.0
    }
}

impl Drop for Key {
    fn drop(&mut self) {
        self.0.wipe();
    }
}

fn mask(key: &[u8; LEFT_LEN], left: &[u8; LEFT_LEN], right: &mut [u8]) {
    let mut mixed = *key;
    for (to, from) in mixed.iter_mut().zip(left) {
        *to ^= *from;
    }
    let fits = chacha20::apply_keystream(&mixed, 0, &[0; 12], right).is_ok();
    assert!(fits, "a payload is far below the cipher's limit");
    mixed.wipe();
}

fn absorb(key: &[u8; HASH_KEY_LEN], left: &mut [u8; LEFT_LEN], right: &[u8]) {
    let digest = blake2::blake2b_mac_256(key, right);
    for (to, from) in left.iter_mut().zip(&digest) {
        *to ^= *from;
    }
}

pub fn encrypt(key: &Key, block: &mut [u8]) {
    let Some((left, right)) = block.split_first_chunk_mut::<LEFT_LEN>() else {
        return;
    };
    let ([k1, k3], [k2, k4]) = key.split();
    mask(k1, left, right);
    absorb(k2, left, right);
    mask(k3, left, right);
    absorb(k4, left, right);
}

pub fn decrypt(key: &Key, block: &mut [u8]) {
    let Some((left, right)) = block.split_first_chunk_mut::<LEFT_LEN>() else {
        return;
    };
    let ([k1, k3], [k2, k4]) = key.split();
    absorb(k4, left, right);
    mask(k3, left, right);
    absorb(k2, left, right);
    mask(k1, left, right);
}
