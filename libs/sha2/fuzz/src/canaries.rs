#[cfg(feature = "oracle")]
use hmac::{KeyInit as _, Mac as _};
#[cfg(feature = "oracle")]
use sha2::Digest as _;
use sha2_hmac as ours;

use crate::checks::chunked;
use crate::oracle::{MGF1_MAX_COUNTERS, Oracle, S256};
use crate::{CANARIES, Counts, Input, same};

const SHA224_AS_TRUNCATED_SHA256: usize = 0;
const SHA384_AS_TRUNCATED_SHA512: usize = 1;
const UPDATE_DROPS_A_BYTE: usize = 2;
const HMAC_PADS_SWAPPED: usize = 3;
const HMAC_LONG_KEY_UNHASHED: usize = 4;
const HKDF_COUNTER_FROM_ZERO: usize = 5;
const MGF1_COUNTER_LITTLE_ENDIAN: usize = 6;
const TAG_FROM_THE_RIGHT: usize = 7;
const PBKDF2_LAST_U_ONLY: usize = 8;
const MIN_COMPARED: usize = 8;

fn canary(counts: &mut Counts, index: usize, armed: bool, planted: &[u8], oracle: &[u8]) {
    if !armed {
        return;
    }
    counts.armed[index] += 1;
    if !same(planted, oracle) {
        counts.fired[index] += 1;
    }
    assert_eq!(
        counts.armed[index], counts.fired[index],
        "canary {} was armed and the comparison passed its bug",
        CANARIES[index]
    );
}

pub(crate) fn run(input: &Input<'_>, counts: &mut Counts) {
    let m = input.message;

    canary(
        counts,
        SHA224_AS_TRUNCATED_SHA256,
        true,
        &ours::sha256(m)[..ours::SHA224_LEN],
        &oracle_or!(sha2::Sha224::digest(m), ours::sha224(m)),
    );
    canary(
        counts,
        SHA384_AS_TRUNCATED_SHA512,
        true,
        &ours::sha512(m)[..ours::SHA384_LEN],
        &oracle_or!(sha2::Sha384::digest(m), ours::sha384(m)),
    );

    let mut dropped = ours::Sha256::new();
    dropped.update(&m[..input.split]);
    chunked(
        m.get(input.split + 1..).unwrap_or_default(),
        input.chunk,
        |piece| {
            dropped.update(piece);
        },
    );
    canary(
        counts,
        UPDATE_DROPS_A_BYTE,
        input.split < m.len(),
        &dropped.finalize(),
        &oracle_or!(sha2::Sha256::digest(m), ours::sha256(m)),
    );

    hmac_canaries(input, counts);
    hkdf_counter_from_zero(input, counts);
    mgf1_counter_little_endian(input, counts);
    pbkdf2_last_u_only(input, counts);
}

#[cfg(feature = "oracle")]
fn rustcrypto_hmac256(key: &[u8], message: &[u8]) -> Vec<u8> {
    let mut mac = hmac::Hmac::<sha2::Sha256>::new_from_slice(key).expect("any key");
    mac.update(message);
    mac.finalize().into_bytes().to_vec()
}

fn hmac_canaries(input: &Input<'_>, counts: &mut Counts) {
    let (key, m) = (input.key, input.message);
    let expected = oracle_or!(
        rustcrypto_hmac256(key, m),
        ours::hmac::<ours::Sha256>(key, m).as_ref().to_vec()
    );

    let mut k0 = [0u8; ours::SHA256_BLOCK_LEN];
    if key.len() > k0.len() {
        k0[..ours::SHA256_LEN].copy_from_slice(&ours::sha256(key));
    } else {
        k0[..key.len()].copy_from_slice(key);
    }
    let padded = |pad: u8| k0.map(|byte| byte ^ pad);
    let mut inner = ours::Sha256::new();
    inner.update(&padded(0x5c));
    inner.update(m);
    let mut outer = ours::Sha256::new();
    outer.update(&padded(0x36));
    outer.update(&inner.finalize());
    canary(
        counts,
        HMAC_PADS_SWAPPED,
        true,
        &outer.finalize(),
        &expected,
    );

    let cut = &key[..key.len().min(ours::SHA256_BLOCK_LEN)];
    canary(
        counts,
        HMAC_LONG_KEY_UNHASHED,
        key.len() > ours::SHA256_BLOCK_LEN,
        &ours::hmac::<ours::Sha256>(cut, m),
        &expected,
    );

    let full = ours::hmac::<ours::Sha256>(key, m);
    let t = input.tag_len.min(ours::SHA256_LEN);
    canary(
        counts,
        TAG_FROM_THE_RIGHT,
        (MIN_COMPARED..ours::SHA256_LEN).contains(&t),
        &full[ours::SHA256_LEN - t..],
        &expected[..t],
    );
}

fn hkdf_counter_from_zero(input: &Input<'_>, counts: &mut Counts) {
    let (prk, _) = provisional_hkdf::Hkdf::<ours::Sha256>::extract(input.salt, input.key);
    let mut planted = ours::Hmac::<ours::Sha256>::new(&prk);
    planted.update(input.info);
    planted.update(&[0]);
    let planted = planted.finalize();
    let len = input.out_len.min(ours::SHA256_LEN);
    let expected = S256::hkdf_expand(input.salt, input.key, input.info, len)
        .expect("a length below the bound");
    canary(
        counts,
        HKDF_COUNTER_FROM_ZERO,
        len >= MIN_COMPARED,
        &planted[..len],
        &expected,
    );
}

fn mgf1_counter_little_endian(input: &Input<'_>, counts: &mut Counts) {
    let len = input.out_len;
    let mut planted = Vec::with_capacity(len + ours::SHA256_LEN);
    let mut counter: u32 = 0;
    while planted.len() < len {
        assert!(
            usize::try_from(counter).is_ok_and(|c| c < MGF1_MAX_COUNTERS),
            "an output below OUT_MAX"
        );
        let mut hasher = ours::Sha256::new();
        hasher.update(input.key);
        hasher.update(&counter.to_le_bytes());
        planted.extend_from_slice(&hasher.finalize());
        counter += 1;
    }
    planted.truncate(len);
    canary(
        counts,
        MGF1_COUNTER_LITTLE_ENDIAN,
        len >= ours::SHA256_LEN + MIN_COMPARED,
        &planted,
        &S256::mgf1(input.key, len),
    );
}

fn pbkdf2_last_u_only(input: &Input<'_>, counts: &mut Counts) {
    let (password, salt) = (input.key, input.salt.unwrap_or(input.info));
    let iterations = input.iterations();
    let mut u = ours::Hmac::<ours::Sha256>::new(password);
    u.update(salt);
    u.update(&1_u32.to_be_bytes());
    let mut u = u.finalize();
    for _ in 1..iterations {
        u = ours::hmac::<ours::Sha256>(password, &u);
    }
    let len = input.out_len.min(ours::SHA256_LEN);
    canary(
        counts,
        PBKDF2_LAST_U_ONLY,
        iterations >= 2 && len >= MIN_COMPARED,
        &u[..len],
        &S256::pbkdf2(password, salt, iterations, len),
    );
}
