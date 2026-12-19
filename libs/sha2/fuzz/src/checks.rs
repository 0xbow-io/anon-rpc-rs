#[cfg(feature = "oracle")]
use core::num::NonZeroU32;

use sha2_hmac as ours;
use sha2_hmac::HashFunction;

#[cfg(feature = "oracle")]
use crate::oracle::ring_expand;
use crate::oracle::{FromPrk, Oracle, S224, S256, S384, S512, S512_224, S512_256};
use crate::{Counts, Input, OUT_MAX, agree, outcome};

const SHA256_COMPRESS: usize = 0;
const SHA512_COMPRESS: usize = 1;
const RESUME: usize = 8;
const HMAC: usize = 9;
const HMAC_TRUNCATED: usize = 10;
const HKDF_EXTRACT: usize = 11;
const HKDF_EXPAND: usize = 12;
const HKDF_FROM_PRK: usize = 13;
const MGF1: usize = 14;
const PBKDF2: usize = 15;
const SCRYPT: usize = 16;

pub(crate) fn chunked(data: &[u8], chunk: usize, mut update: impl FnMut(&[u8])) {
    for piece in data.chunks(chunk) {
        update(piece);
    }
}

fn words<const N: usize>(bytes: &[u8], salt: u8) -> [[u8; N]; 8] {
    let mut out = [[salt; N]; 8];
    for (i, word) in out.iter_mut().enumerate() {
        for (k, byte) in word.iter_mut().enumerate() {
            if !bytes.is_empty() {
                *byte ^= bytes[(N * i + k) % bytes.len()];
            }
        }
    }
    out
}

pub(crate) fn compressions(input: &Input<'_>, counts: &mut Counts) {
    let m = input.message;

    let state = words::<4>(m, 0x5a).map(u32::from_be_bytes);
    let (blocks, _) = m.as_chunks::<{ ours::SHA256_BLOCK_LEN }>();
    let (mut dispatched, mut portable) = (state, state);
    ours::sha256_compress(&mut dispatched, blocks);
    ours::sha256_compress_portable(&mut portable, blocks);
    let theirs = oracle_or!(
        {
            let mut theirs = state;
            sha2::block_api::compress256(&mut theirs, blocks);
            theirs
        },
        portable
    );
    let bytes = |s: [u32; 8]| s.iter().flat_map(|w| w.to_be_bytes()).collect::<Vec<_>>();
    agree(
        SHA256_COMPRESS,
        "the portable compression",
        &bytes(dispatched),
        &bytes(portable),
    );
    agree(SHA256_COMPRESS, "sha2", &bytes(dispatched), &bytes(theirs));
    counts.evaluate(SHA256_COMPRESS);
    counts.absorb(&bytes(dispatched));

    let state = words::<8>(m, 0xa5).map(u64::from_be_bytes);
    let (blocks, _) = m.as_chunks::<{ ours::SHA512_BLOCK_LEN }>();
    let (mut dispatched, mut portable) = (state, state);
    ours::sha512_compress(&mut dispatched, blocks);
    ours::sha512_compress_portable(&mut portable, blocks);
    let theirs = oracle_or!(
        {
            let mut theirs = state;
            sha2::block_api::compress512(&mut theirs, blocks);
            theirs
        },
        portable
    );
    let bytes = |s: [u64; 8]| s.iter().flat_map(|w| w.to_be_bytes()).collect::<Vec<_>>();
    agree(
        SHA512_COMPRESS,
        "the portable compression",
        &bytes(dispatched),
        &bytes(portable),
    );
    agree(SHA512_COMPRESS, "sha2", &bytes(dispatched), &bytes(theirs));
    counts.evaluate(SHA512_COMPRESS);
    counts.absorb(&bytes(dispatched));
}

pub(crate) fn all_hashes(input: &Input<'_>, counts: &mut Counts) {
    hash::<S224>(input, counts);
    hash::<S256>(input, counts);
    hash::<S384>(input, counts);
    hash::<S512>(input, counts);
    hash::<S512_224>(input, counts);
    hash::<S512_256>(input, counts);
}

fn hash<O: Oracle>(input: &Input<'_>, counts: &mut Counts) {
    digests::<O>(input, counts);
    macs::<O>(input, counts);
    hkdfs::<O>(input, counts);
    from_prks::<O>(input, counts);
    masks::<O>(input, counts);
    pbkdf2s::<O>(input, counts);
}

fn digests<O: Oracle>(input: &Input<'_>, counts: &mut Counts) {
    let m = input.message;
    let one = O::oneshot(m);
    let mut hasher = O::Ours::new();
    hasher.update(&m[..input.split]);
    chunked(&m[input.split..], input.chunk, |piece| hasher.update(piece));
    agree(
        O::CHECK,
        "chunked updates",
        hasher.finalize().as_ref(),
        &one,
    );
    agree(O::CHECK, "sha2", &one, &O::digest(m));
    #[cfg(feature = "oracle")]
    if let Some(algorithm) = O::ring_digest() {
        agree(
            O::CHECK,
            "ring",
            &one,
            ring::digest::digest(algorithm, m).as_ref(),
        );
    }
    counts.evaluate(O::CHECK);
    counts.absorb(&one);

    agree(RESUME, O::NAME, &O::resume(m), &one);
    counts.evaluate(RESUME);
}

fn macs<O: Oracle>(input: &Input<'_>, counts: &mut Counts) {
    let (key, m) = (input.key, input.message);
    let len = O::Ours::OUTPUT_LEN;
    let one = ours::hmac::<O::Ours>(key, m);
    let mut mac = ours::Hmac::<O::Ours>::new(key);
    mac.update(&m[..input.split]);
    chunked(&m[input.split..], input.chunk, |piece| mac.update(piece));
    agree(
        HMAC,
        "chunked updates",
        mac.clone().finalize().as_ref(),
        one.as_ref(),
    );
    agree(HMAC, "hmac", one.as_ref(), &O::hmac(key, m));
    #[cfg(feature = "oracle")]
    if let Some(algorithm) = O::ring_hmac() {
        let tag = ring::hmac::sign(&ring::hmac::Key::new(algorithm, key), m);
        agree(HMAC, "ring", one.as_ref(), tag.as_ref());
    }
    let accepted = |tag: &[u8]| outcome(mac.clone().verify(tag).ok().map(|()| &[][..]));
    agree(
        HMAC,
        "verify of the tag",
        &accepted(one.as_ref()),
        &outcome(Some(&[])),
    );
    let mut flipped = one;
    flipped.as_mut()[input.split % len] ^= 1 << (input.chunk % 8);
    agree(
        HMAC,
        "verify of a flipped tag",
        &accepted(flipped.as_ref()),
        &outcome(None),
    );
    agree(
        HMAC,
        "verify of a short tag",
        &accepted(&one.as_ref()[1..]),
        &outcome(None),
    );
    counts.evaluate(HMAC);
    counts.absorb(one.as_ref());
    truncated_macs::<O>(input, mac, one.as_ref(), counts);
}

fn truncated_macs<O: Oracle>(
    input: &Input<'_>,
    mac: ours::Hmac<O::Ours>,
    one: &[u8],
    counts: &mut Counts,
) {
    let (key, m) = (input.key, input.message);
    let len = O::Ours::OUTPUT_LEN;
    let t = input.tag_len;
    let mut tag = vec![0u8; t];
    let n = t.min(len);
    tag[..n].copy_from_slice(&one[..n]);
    let verdict = |ok: bool| outcome(ok.then_some(&[][..]));
    let ours_ok = mac.clone().verify_truncated(&tag).is_ok();
    let theirs_ok = O::hmac_verify_truncated(key, m, &tag);
    agree(
        HMAC_TRUNCATED,
        "hmac",
        &verdict(ours_ok),
        &verdict(theirs_ok),
    );
    agree(
        HMAC_TRUNCATED,
        "a tag of 1 to the output's length",
        &verdict(ours_ok),
        &verdict((1..=len).contains(&t)),
    );
    if let Some(last) = tag.last_mut() {
        *last ^= 0x80;
        let ours_ok = mac.verify_truncated(&tag).is_ok();
        agree(
            HMAC_TRUNCATED,
            "a flipped tag's refusal",
            &verdict(ours_ok),
            &verdict(false),
        );
        agree(
            HMAC_TRUNCATED,
            "hmac",
            &verdict(ours_ok),
            &verdict(O::hmac_verify_truncated(key, m, &tag)),
        );
    }
    counts.evaluate(HMAC_TRUNCATED);
}

fn hkdfs<O: Oracle>(input: &Input<'_>, counts: &mut Counts) {
    let (salt, ikm, info) = (input.salt, input.key, input.info);
    let hash_len = O::Ours::OUTPUT_LEN;
    let (prk, hkdf) = provisional_hkdf::Hkdf::<O::Ours>::extract(salt, ikm);
    agree(
        HKDF_EXTRACT,
        "hkdf",
        prk.as_ref(),
        &O::hkdf_extract(salt, ikm),
    );
    if salt.is_none() {
        let zeros = [0u8; 64];
        let (with_zeros, _) =
            provisional_hkdf::Hkdf::<O::Ours>::extract(Some(&zeros[..hash_len]), ikm);
        agree(
            HKDF_EXTRACT,
            "a salt of HashLen zeros",
            prk.as_ref(),
            with_zeros.as_ref(),
        );
    }
    counts.evaluate(HKDF_EXTRACT);
    counts.absorb(prk.as_ref());

    let len = input.okm_len(hash_len);
    let mut okm = vec![0u8; len];
    let ours_okm = hkdf.expand(info, &mut okm).ok().map(|()| okm);
    let ours_outcome = outcome(ours_okm.as_deref());
    let theirs = O::hkdf_expand(salt, ikm, info, len);
    agree(
        HKDF_EXPAND,
        "hkdf",
        &ours_outcome,
        &outcome(theirs.as_deref()),
    );
    #[cfg(feature = "oracle")]
    if let Some(algorithm) = O::ring_hkdf() {
        let prk = ring::hkdf::Salt::new(algorithm, salt.unwrap_or_default()).extract(ikm);
        agree(
            HKDF_EXPAND,
            "ring",
            &ours_outcome,
            &outcome(ring_expand(&prk, info, len).as_deref()),
        );
    }
    let within = len <= 255 * hash_len;
    agree(
        HKDF_EXPAND,
        "RFC 5869's bound",
        &outcome(ours_okm.as_ref().map(|_| &[][..])),
        &outcome(within.then_some(&[][..])),
    );
    if !within {
        counts.bound_refusals += 1;
    }
    counts.evaluate(HKDF_EXPAND);
    counts.absorb(&ours_outcome);
}

fn from_prks<O: Oracle>(input: &Input<'_>, counts: &mut Counts) {
    let (ikm, info) = (input.key, input.info);
    let hash_len = O::Ours::OUTPUT_LEN;
    let len = input.okm_len(hash_len);
    let from_prk = |prk: &[u8]| -> FromPrk {
        let Ok(hkdf) = provisional_hkdf::Hkdf::<O::Ours>::from_prk(prk) else {
            return FromPrk::PrkRefused;
        };
        let mut okm = vec![0u8; len];
        match hkdf.expand(info, &mut okm) {
            Ok(()) => FromPrk::Okm(okm),
            Err(_) => FromPrk::LengthRefused,
        }
    };
    let ours_from_prk = from_prk(ikm);
    let theirs = O::hkdf_from_prk(ikm, info, len);
    let encode = |answer: &FromPrk| match answer {
        FromPrk::PrkRefused => vec![2],
        FromPrk::LengthRefused => vec![3],
        FromPrk::Okm(okm) => outcome(Some(okm)),
    };
    agree(
        HKDF_FROM_PRK,
        "hkdf",
        &encode(&ours_from_prk),
        &encode(&theirs),
    );
    let short = ikm.len() < hash_len;
    agree(
        HKDF_FROM_PRK,
        "a PRK of HashLen bytes or more",
        &outcome((!matches!(ours_from_prk, FromPrk::PrkRefused)).then_some(&[][..])),
        &outcome((!short).then_some(&[][..])),
    );
    #[cfg(feature = "oracle")]
    assert_eq!(O::ring_hkdf().is_some(), O::RING_KDF, "{}", O::NAME);
    #[cfg(not(feature = "oracle"))]
    if O::RING_KDF && short {
        counts.short_prk_refusals += 1;
    }
    #[cfg(feature = "oracle")]
    if let Some(algorithm) = O::ring_hkdf() {
        let prk = ring::hkdf::Prk::new_less_safe(algorithm, ikm);
        let ring_okm = ring_expand(&prk, info, len);
        if short {
            counts.short_prk_refusals += 1;
        } else {
            let ours_okm = match &ours_from_prk {
                FromPrk::Okm(okm) => Some(&okm[..]),
                _ => None,
            };
            agree(
                HKDF_FROM_PRK,
                "ring",
                &outcome(ours_okm),
                &outcome(ring_okm.as_deref()),
            );
        }
    }
    counts.evaluate(HKDF_FROM_PRK);
    counts.absorb(&encode(&ours_from_prk));
}

fn masks<O: Oracle>(input: &Input<'_>, counts: &mut Counts) {
    let (seed, m) = (input.key, input.message);
    let mut mask = vec![0u8; input.out_len];
    ours::mgf1::<O::Ours>(seed, &mut mask).expect("an output below OUT_MAX");
    agree(MGF1, "MGF1 over sha2", &mask, &O::mgf1(seed, input.out_len));
    let m = &m[..m.len().min(OUT_MAX)];
    let mut data = m.to_vec();
    ours::mgf1_xor::<O::Ours>(seed, &mut data).expect("an output below OUT_MAX");
    let expected: Vec<u8> = m
        .iter()
        .zip(O::mgf1(seed, m.len()))
        .map(|(byte, mask)| byte ^ mask)
        .collect();
    agree(MGF1, "the message XOR MGF1 over sha2", &data, &expected);
    counts.evaluate(MGF1);
    counts.absorb(&mask);
}

fn pbkdf2s<O: Oracle>(input: &Input<'_>, counts: &mut Counts) {
    let (password, salt) = (input.key, input.salt.unwrap_or(input.info));
    let iterations = input.iterations();
    let mut out = vec![0u8; input.out_len];
    let ours_out = provisional_pbkdf2::pbkdf2::<O::Ours>(password, salt, iterations, &mut out)
        .ok()
        .map(|()| out);
    agree(
        PBKDF2,
        "RFC 8018's positive iteration count",
        &outcome(ours_out.as_ref().map(|_| &[][..])),
        &outcome((iterations > 0).then_some(&[][..])),
    );
    if let (Some(ours_out), true) = (&ours_out, iterations > 0) {
        agree(
            PBKDF2,
            "pbkdf2",
            ours_out,
            &O::pbkdf2(password, salt, iterations, input.out_len),
        );
        #[cfg(feature = "oracle")]
        if let (Some(algorithm), Some(rounds)) = (O::ring_pbkdf2(), NonZeroU32::new(iterations)) {
            let mut theirs = vec![0u8; input.out_len];
            ring::pbkdf2::derive(algorithm, rounds, salt, password, &mut theirs);
            agree(PBKDF2, "ring", ours_out, &theirs);
        }
    }
    counts.evaluate(PBKDF2);
    counts.absorb(&outcome(ours_out.as_deref()));
}

pub(crate) fn scrypts(input: &Input<'_>, counts: &mut Counts) {
    let (password, salt) = (input.key, input.salt.unwrap_or(input.info));
    let (log_n, r, p) = input.scrypt_cost();
    let cost = provisional_scrypt::ScryptCost { log_n, r, p };
    let len = 1 + input.out_len % 96;
    let blocks = cost.scratch_blocks().expect("a small cost");
    let mut scratch = vec![provisional_scrypt::ScryptBlock::default(); blocks];
    let mut out = vec![0u8; len];
    provisional_scrypt::scrypt(password, salt, cost, &mut scratch, &mut out).expect("a small cost");
    let theirs = oracle_or!(
        {
            let params = scrypt::Params::new(
                u8::try_from(log_n).expect("below 5"),
                u32::try_from(r).expect("below 4"),
                u32::try_from(p).expect("below 3"),
            )
            .expect("a small cost");
            let mut theirs = vec![0u8; len];
            scrypt::scrypt(password, salt, &params, &mut theirs).expect("a nonempty output");
            theirs
        },
        out.clone()
    );
    agree(SCRYPT, "scrypt", &out, &theirs);
    let wiped = scratch
        .iter()
        .all(|block| *block == provisional_scrypt::ScryptBlock::default());
    agree(
        SCRYPT,
        "a wiped scratch",
        &outcome(wiped.then_some(&[][..])),
        &outcome(Some(&[])),
    );
    let mut short = vec![provisional_scrypt::ScryptBlock::default(); blocks - 1];
    agree(
        SCRYPT,
        "a scratch one block short",
        &outcome(
            provisional_scrypt::scrypt(password, salt, cost, &mut short, &mut out)
                .ok()
                .map(|()| &[][..]),
        ),
        &outcome(None),
    );
    counts.evaluate(SCRYPT);
    counts.absorb(&theirs);
}
