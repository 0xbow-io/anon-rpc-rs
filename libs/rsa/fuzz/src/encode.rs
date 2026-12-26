use rsa_verify::HashId;

pub fn digest(id: HashId, parts: &[&[u8]]) -> Vec<u8> {
    fn run<D: sha2::Digest>(parts: &[&[u8]]) -> Vec<u8> {
        let mut hasher = D::new();
        for part in parts {
            hasher.update(part);
        }
        hasher.finalize().to_vec()
    }
    match id {
        HashId::Sha1 => run::<sha1::Sha1>(parts),
        HashId::Sha224 => run::<sha2::Sha224>(parts),
        HashId::Sha256 => run::<sha2::Sha256>(parts),
        HashId::Sha384 => run::<sha2::Sha384>(parts),
        HashId::Sha512 => run::<sha2::Sha512>(parts),
        HashId::Sha512_224 => run::<sha2::Sha512_224>(parts),
        HashId::Sha512_256 => run::<sha2::Sha512_256>(parts),
    }
}

fn mgf1(hash: HashId, seed: &[u8], len: usize) -> Vec<u8> {
    #[expect(
        clippy::disallowed_methods,
        reason = "at most a modulus, which the fuzzer builds"
    )]
    let mut mask = Vec::with_capacity(len + hash.output_len());
    let mut counter = 0u32;
    while mask.len() < len {
        mask.extend(digest(hash, &[seed, &counter.to_be_bytes()]));
        counter += 1;
    }
    mask.truncate(len);
    mask
}

pub fn salt(seed: u8, salt_len: usize) -> Vec<u8> {
    let mut state = u64::from(seed);
    #[expect(clippy::disallowed_methods, reason = "a salt length the fuzzer chose")]
    let mut out = Vec::with_capacity(salt_len);
    while out.len() < salt_len {
        state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        out.push((z ^ (z >> 31)).to_le_bytes()[0]);
    }
    out
}

pub fn pss(hash: HashId, message: &[u8], salt: &[u8], em_bits: usize) -> Option<Vec<u8>> {
    let em_len = em_bits.div_ceil(8);
    let h_len = hash.output_len();
    if em_len < h_len + salt.len() + 2 {
        return None;
    }
    let m_hash = digest(hash, &[message]);
    let h = digest(hash, &[&[0u8; 8], &m_hash, salt]);
    let mut db = vec![0u8; em_len - salt.len() - h_len - 2];
    db.push(0x01);
    db.extend_from_slice(salt);
    let mask = mgf1(hash, &h, db.len());
    for (octet, pad) in db.iter_mut().zip(mask) {
        *octet ^= pad;
    }
    db[0] &= 0xff >> (8 * em_len - em_bits);
    db.extend_from_slice(&h);
    db.push(0xbc);
    Some(db)
}

pub fn pkcs1(hash: HashId, message: &[u8], em_len: usize) -> Option<Vec<u8>> {
    let prefix = hash.digest_info_prefix();
    let t_len = prefix.len() + hash.output_len();
    if em_len < t_len + 11 {
        return None;
    }
    let mut em = vec![0x00, 0x01];
    em.resize(em_len - t_len - 1, 0xff);
    em.push(0x00);
    em.extend_from_slice(prefix);
    em.extend(digest(hash, &[message]));
    Some(em)
}

pub fn pkcs1_unprefixed(hash: HashId, message: &[u8], em_len: usize) -> Vec<u8> {
    let h_len = hash.output_len();
    let mut em = vec![0x00, 0x01];
    em.resize(em_len - h_len - 1, 0xff);
    em.push(0x00);
    em.extend(digest(hash, &[message]));
    em
}
