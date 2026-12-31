const BASE58_DIGITS: &[u8; 58] = b"123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";

const BASE58_GROUP_DIGITS: usize = 5;

const BASE58_TABLE: [u8; 128] = base58_table();

#[expect(
    clippy::indexing_slicing,
    reason = "an index out of range fails const evaluation and so the build"
)]
const fn base58_table() -> [u8; 128] {
    let mut table = [0xff; 128];
    let mut index = 0u8;
    // Bound: the 58 symbols of the alphabet.
    while index < 58 {
        let symbol = BASE58_DIGITS[index as usize];
        table[symbol as usize] = index;
        index += 1;
    }
    table
}

fn base58_digit(symbol: u8) -> Option<u64> {
    let value = *BASE58_TABLE.get(usize::from(symbol))?;
    (value < 58).then_some(u64::from(value))
}

fn mul_add<const L: usize>(limbs: &mut [u32; L], factor: u64, addend: u64) -> Option<()> {
    let mut carry = addend;
    for limb in limbs.iter_mut() {
        let wide = u64::from(*limb) * factor + carry;
        *limb = u32::try_from(wide & u64::from(u32::MAX)).unwrap_or(0);
        carry = wide >> 32;
    }
    (carry == 0).then_some(())
}

pub fn base58_32(text: &[u8]) -> Option<[u8; 32]> {
    base58::<32, 8>(text)
}

pub fn base58_64(text: &[u8]) -> Option<[u8; 64]> {
    base58::<64, 16>(text)
}

fn base58<const N: usize, const L: usize>(text: &[u8]) -> Option<[u8; N]> {
    if text.is_empty() || text.len() > 2 * N {
        return None;
    }
    let zeros = text.iter().take_while(|&&s| s == b'1').count();
    let mut limbs = [0u32; L];
    for group in text.chunks(BASE58_GROUP_DIGITS) {
        let mut factor = 1u64;
        let mut value = 0u64;
        for &symbol in group {
            value = value * 58 + base58_digit(symbol)?;
            factor *= 58;
        }
        mul_add(&mut limbs, factor, value)?;
    }
    let mut out = [0u8; N];
    for (index, limb) in limbs.iter().enumerate() {
        let at = N.checked_sub(4 * (index + 1))?;
        out.get_mut(at..at + 4)?
            .copy_from_slice(&limb.to_be_bytes());
    }
    let significant = N - out.iter().take_while(|&&b| b == 0).count();
    (zeros + significant == N).then_some(out)
}

pub fn hex_32(text: &[u8]) -> Option<[u8; 32]> {
    if text.len() != 64 {
        return None;
    }
    let mut out = [0u8; 32];
    for (byte, [high, low]) in out.iter_mut().zip(text.as_chunks::<2>().0) {
        let (high, low) = (hex_nibble(*high)?, hex_nibble(*low)?);
        *byte = (high << 4) | low;
    }
    Some(out)
}

fn hex_nibble(symbol: u8) -> Option<u8> {
    match symbol {
        b'0'..=b'9' => Some(symbol - b'0'),
        b'a'..=b'f' => Some(symbol - b'a' + 10),
        b'A'..=b'F' => Some(symbol - b'A' + 10),
        _ => None,
    }
}

pub fn hex_lower(bytes: &[u8], out: &mut alloc::string::String) {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    for &byte in bytes {
        for nibble in [byte >> 4, byte & 0xf] {
            out.push(char::from(
                *DIGITS.get(usize::from(nibble)).unwrap_or(&b'0'),
            ));
        }
    }
}
