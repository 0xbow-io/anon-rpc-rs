use crate::hash_id::{HashId, Hashes, MAX_DIGEST_LEN};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum EncodeError {
    MessageTooLong,
    EmLenTooShort,
}

const MIN_OVERHEAD: usize = 11;

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `emsa_pkcs1v15_matches_spec` proves every index in range"
)]
pub(crate) fn emsa_pkcs1v15_matches<H: Hashes>(
    hashes: &H,
    hash: HashId,
    message: &[u8],
    em: &[u8],
) -> Result<bool, EncodeError> {
    let em_len = em.len();
    if hash.too_long(message.len()) {
        return Err(EncodeError::MessageTooLong);
    }
    let h_len = hash.output_len();
    let mut digest = [0u8; MAX_DIGEST_LEN];
    hashes.digest(hash, [message, &[], &[]], &mut digest[..h_len]);
    let prefix = hash.digest_info_prefix();
    let t_len = prefix.len() + h_len;
    if em_len < t_len + MIN_OVERHEAD {
        return Err(EncodeError::EmLenTooShort);
    }
    let ps_len = em_len - t_len - 3;
    let head = em[0] == 0x00 && em[1] == 0x01 && em[2 + ps_len] == 0x00;
    let mut padding = true;
    let mut i = 0;
    // Bound: `i` rises by one to `ps_len`, below `em.len()`.
    while i < ps_len {
        padding &= em[2 + i] == 0xff;
        i += 1;
    }
    let t = &em[3 + ps_len..];
    Ok(head && padding && &t[..prefix.len()] == prefix && t[prefix.len()..] == digest[..h_len])
}

#[expect(
    clippy::indexing_slicing,
    reason = "every index is below `em.len()`, checked against `data.len() + MIN_OVERHEAD` first"
)]
pub(crate) fn emsa_pkcs1v15_unprefixed_matches(
    data: &[u8],
    em: &[u8],
) -> Result<bool, EncodeError> {
    let em_len = em.len();
    if em_len < data.len() + MIN_OVERHEAD {
        return Err(EncodeError::EmLenTooShort);
    }
    let ps_len = em_len - data.len() - 3;
    let head = em[0] == 0x00 && em[1] == 0x01 && em[2 + ps_len] == 0x00;
    let mut padding = true;
    let mut i = 0;
    // Bound: `i` rises by one to `ps_len`, below `em.len()`.
    while i < ps_len {
        padding &= em[2 + i] == 0xff;
        i += 1;
    }
    Ok(head && padding && &em[3 + ps_len..] == data)
}
