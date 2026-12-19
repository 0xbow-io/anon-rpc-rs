use core::fmt;

use crate::hash_id::{HashId, Hashes, MAX_DIGEST_LEN};
use crate::integer::MAX_MODULUS_OCTETS;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PssParams {
    pub hash: HashId,
    pub mgf_hash: HashId,
    pub salt_len: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Inconsistent {
    MessageTooLong,
    EmLenTooShort,
    Trailer,
    MaskedDbTopBits,
    MaskTooLong,
    PaddingNonzero,
    Separator,
    HashMismatch,
}

impl fmt::Display for Inconsistent {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::MessageTooLong => "message longer than the hash's input limit",
            Self::EmLenTooShort => "encoded message shorter than hLen + sLen + 2",
            Self::Trailer => "encoded message does not end in 0xbc",
            Self::MaskedDbTopBits => "maskedDB's leftmost bits are not zero",
            Self::MaskTooLong => "MGF1 mask too long",
            Self::PaddingNonzero => "DB's padding is not zero",
            Self::Separator => "DB's separator is not 0x01",
            Self::HashMismatch => "H differs from H'",
        })
    }
}

const MGF1_MAX_BLOCKS: u64 = 1 << 32;

const M_PRIME_ZEROS: [u8; 8] = [0; 8];

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `emsa_pss_verify_spec` proves every index in range"
)]
pub(crate) fn emsa_pss_verify<H: Hashes>(
    hashes: &H,
    params: &PssParams,
    message: &[u8],
    em: &[u8],
    em_bits: usize,
) -> Result<(), Inconsistent> {
    let h_len = params.hash.output_len();
    let em_len = em_bits.div_ceil(8);
    assert!(em.len() == em_len, "EM is emLen octets");
    assert!(
        em_len <= MAX_MODULUS_OCTETS,
        "EM is no longer than a modulus"
    );
    if params.hash.too_long(message.len()) {
        return Err(Inconsistent::MessageTooLong);
    }
    let mut m_hash = [0u8; MAX_DIGEST_LEN];
    hashes.digest(params.hash, [message, &[], &[]], &mut m_hash[..h_len]);
    check_encoding(params, em, em_bits)?;
    let db_len = em_len - h_len - 1;
    let (masked_db, rest) = em.split_at(db_len);
    let h = &rest[..h_len];
    let mut db_buffer = [0u8; MAX_MODULUS_OCTETS];
    let db = &mut db_buffer[..db_len];
    db.copy_from_slice(masked_db);
    unmask(hashes, params, h, db, 8 * em_len - em_bits)?;
    let salt = &db[db_len - params.salt_len..];
    let mut h_prime = [0u8; MAX_DIGEST_LEN];
    hashes.digest(
        params.hash,
        [&M_PRIME_ZEROS, &m_hash[..h_len], salt],
        &mut h_prime[..h_len],
    );
    if h == &h_prime[..h_len] {
        Ok(())
    } else {
        Err(Inconsistent::HashMismatch)
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `check_encoding_spec` proves every index in range"
)]
fn check_encoding(params: &PssParams, em: &[u8], em_bits: usize) -> Result<(), Inconsistent> {
    let em_len = em.len();
    let h_len = params.hash.output_len();
    if em_len < h_len.saturating_add(params.salt_len).saturating_add(2) {
        return Err(Inconsistent::EmLenTooShort);
    }
    if em[em_len - 1] != 0xbc {
        return Err(Inconsistent::Trailer);
    }
    let t = 8 * em_len - em_bits;
    assert!(t < 8, "emLen is emBits rounded up to whole octets");
    if u32::from(em[0]) >> (8 - t) != 0 {
        return Err(Inconsistent::MaskedDbTopBits);
    }
    Ok(())
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `unmask_spec` proves every index in range"
)]
fn unmask<H: Hashes>(
    hashes: &H,
    params: &PssParams,
    h: &[u8],
    db: &mut [u8],
    t: usize,
) -> Result<(), Inconsistent> {
    mgf1_xor(hashes, params.mgf_hash, h, db)?;
    db[0] &= (0xffu32 >> t).to_le_bytes()[0];
    let padding_len = db.len() - params.salt_len - 1;
    let mut i = 0;
    // Bound: `i` rises by one to `padding_len`, below `db.len()`, or the loop returns.
    while i < padding_len {
        if db[i] != 0 {
            return Err(Inconsistent::PaddingNonzero);
        }
        i += 1;
    }
    if db[padding_len] != 0x01 {
        return Err(Inconsistent::Separator);
    }
    Ok(())
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `mgf1_xor_spec` proves every index in range"
)]
fn mgf1_xor<H: Hashes>(
    hashes: &H,
    id: HashId,
    seed: &[u8],
    data: &mut [u8],
) -> Result<(), Inconsistent> {
    let h_len = id.output_len();
    if data.len() as u64 > MGF1_MAX_BLOCKS * h_len as u64 {
        return Err(Inconsistent::MaskTooLong);
    }
    let mut block = [0u8; MAX_DIGEST_LEN];
    let mut counter: u64 = 0;
    let mut offset = 0;
    // Bound: each turn but the last adds `h_len` to `offset`, at most `MGF1_MAX_BLOCKS` turns.
    while offset < data.len() {
        assert!(
            counter < MGF1_MAX_BLOCKS,
            "the length bound keeps the counter in four octets"
        );
        #[expect(
            clippy::cast_possible_truncation,
            reason = "the assertion above keeps the counter below 2^32"
        )]
        let c = counter as u32;
        hashes.digest(id, [seed, &c.to_be_bytes(), &[]], &mut block[..h_len]);
        let take = h_len.min(data.len() - offset);
        let mut i = 0;
        // Bound: `i` rises by one to `take`, at most `h_len`.
        while i < take {
            data[offset + i] ^= block[i];
            i += 1;
        }
        offset += take;
        counter += 1;
    }
    Ok(())
}
