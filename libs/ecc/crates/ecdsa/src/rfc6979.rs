pub const MAX_CANDIDATES: usize = 64;

pub const OCTETS: usize = 32;

use ct_wipe::Wipe;
use sha2_hmac::{Hmac, Sha256};

use crate::wipe::wipe_frames;

fn hmac(key: &[u8; OCTETS], value: &[u8; OCTETS]) -> [u8; OCTETS] {
    let mut mac = Hmac::<Sha256>::new_unwiped(key);
    mac.update_unwiped(value);
    mac.finalize_unwiped()
}

fn hmac_separated(key: &[u8; OCTETS], value: &[u8; OCTETS], separator: u8) -> [u8; OCTETS] {
    let mut mac = Hmac::<Sha256>::new_unwiped(key);
    mac.update_unwiped(value);
    mac.update_unwiped(&[separator]);
    mac.finalize_unwiped()
}

fn hmac_seeded(
    key: &[u8; OCTETS],
    value: &[u8; OCTETS],
    separator: u8,
    x: &[u8; OCTETS],
    h1: &[u8; OCTETS],
) -> [u8; OCTETS] {
    let mut mac = Hmac::<Sha256>::new_unwiped(key);
    mac.update_unwiped(value);
    mac.update_unwiped(&[separator]);
    mac.update_unwiped(x);
    mac.update_unwiped(h1);
    mac.finalize_unwiped()
}

pub struct Nonces {
    key: [u8; OCTETS],
    value: [u8; OCTETS],
}

impl core::fmt::Debug for Nonces {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("Nonces(..)")
    }
}

impl Drop for Nonces {
    fn drop(&mut self) {
        self.key.wipe();
        self.value.wipe();
    }
}

impl Nonces {
    #[must_use]
    pub fn new(x: &[u8; OCTETS], h1: &[u8; OCTETS]) -> Self {
        let value = [0x01; OCTETS];
        let key = hmac_seeded(&[0x00; OCTETS], &value, 0x00, x, h1);
        let value = hmac(&key, &value);
        let key = hmac_seeded(&key, &value, 0x01, x, h1);
        let value = hmac(&key, &value);
        wipe_frames();
        Self { key, value }
    }

    #[must_use]
    pub fn candidate(&mut self) -> [u8; OCTETS] {
        self.value = hmac(&self.key, &self.value);
        wipe_frames();
        self.value
    }

    pub fn reject(&mut self) {
        self.key = hmac_separated(&self.key, &self.value, 0x00);
        self.value = hmac(&self.key, &self.value);
        wipe_frames();
    }
}
