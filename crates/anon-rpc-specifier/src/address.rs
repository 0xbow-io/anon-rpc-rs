use core::fmt;

use ct_hex::Case;

pub const ADDRESS_BYTES: usize = 20;
const DIGITS: usize = 2 * ADDRESS_BYTES;
pub const CHECKSUMMED_BYTES: usize = 2 + DIGITS;
const PUBLIC_KEY_BYTES: usize = 65;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct Address(pub [u8; ADDRESS_BYTES]);

impl Address {
    pub const ZERO: Address = Address([0; ADDRESS_BYTES]);

    pub fn parse(text: &str) -> Option<Address> {
        crate::hex::decode_array(text).map(Address)
    }

    pub fn from_public_key(uncompressed: &[u8; PUBLIC_KEY_BYTES]) -> Address {
        assert_eq!(uncompressed[0], 0x04, "an uncompressed SEC 1 point");
        let digest = crate::keccak256(uncompressed.get(1..).unwrap_or_default());
        let mut address = [0_u8; ADDRESS_BYTES];
        address.copy_from_slice(digest.get(32 - ADDRESS_BYTES..).unwrap_or_default());
        Address(address)
    }

    pub fn checksummed(&self) -> [u8; CHECKSUMMED_BYTES] {
        let mut out = [0_u8; CHECKSUMMED_BYTES];
        out[0] = b'0';
        out[1] = b'x';
        let (_, digits) = out.split_at_mut(2);
        if ct_hex::encode_to_str(&self.0, digits, Case::Lower).is_err() {
            return out;
        }
        let digest = crate::keccak256(digits);
        for (index, digit) in digits.iter_mut().enumerate() {
            let byte = digest.get(index / 2).copied().unwrap_or_default();
            let nibble = if index % 2 == 0 {
                byte >> 4
            } else {
                byte & 0x0f
            };
            if nibble >= 8 {
                digit.make_ascii_uppercase();
            }
        }
        out
    }

    pub fn push_lower(&self, out: &mut String) {
        crate::hex::push_prefixed(out, &self.0);
    }
}

impl fmt::Display for Address {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let text = self.checksummed();
        f.write_str(core::str::from_utf8(&text).map_err(|_| fmt::Error)?)
    }
}
