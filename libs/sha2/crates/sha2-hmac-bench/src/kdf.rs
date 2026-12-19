use std::hint::black_box;

use crate::{Op, message};

const PASSWORD: &[u8] = b"correct horse battery staple";
const SALT: [u8; 16] = [0x5a; 16];
const KEY_BYTES: usize = 32;
const HMAC_KEY: [u8; 32] = [0x0b; 32];
const SCRYPT_R: u32 = 8;
const SCRYPT_P: u32 = 1;

pub fn is_kdf(op: &str) -> bool {
    op.starts_with("pbkdf2-") || op.starts_with("scrypt-") || op.starts_with("hmac256k-")
}

pub fn select(imp: &str, op: &str) -> Option<Op> {
    let (name, arg) = op.rsplit_once('-')?;
    let arg: u32 = arg.parse().ok()?;
    match name {
        "pbkdf2" => pbkdf2_op(imp, arg),
        "scrypt" => scrypt_op(imp, arg),
        "hmac256k" => keyed_hmac_op(imp, message(arg as usize)),
        _ => None,
    }
}

fn pbkdf2_op(imp: &str, iterations: u32) -> Option<Op> {
    Some(match imp {
        "ours" => Box::new(move || {
            let mut key = [0u8; KEY_BYTES];
            pbkdf2::pbkdf2::<sha2_hmac::Sha256>(black_box(PASSWORD), &SALT, iterations, &mut key)
                .expect("a positive count");
            black_box(key);
        }),
        "sha2" => Box::new(move || {
            let mut key = [0u8; KEY_BYTES];
            rc_pbkdf2::pbkdf2_hmac::<sha2::Sha256>(
                black_box(PASSWORD),
                &SALT,
                iterations,
                &mut key,
            );
            black_box(key);
        }),
        #[cfg(not(target_arch = "wasm32"))]
        "ring" => {
            let iterations = core::num::NonZeroU32::new(iterations)?;
            Box::new(move || {
                let mut key = [0u8; KEY_BYTES];
                ring::pbkdf2::derive(
                    ring::pbkdf2::PBKDF2_HMAC_SHA256,
                    iterations,
                    &SALT,
                    black_box(PASSWORD),
                    &mut key,
                );
                black_box(key);
            })
        }
        #[cfg(not(target_arch = "wasm32"))]
        "awslc" => {
            let iterations = core::num::NonZeroU32::new(iterations)?;
            Box::new(move || {
                let mut key = [0u8; KEY_BYTES];
                aws_lc_rs::pbkdf2::derive(
                    aws_lc_rs::pbkdf2::PBKDF2_HMAC_SHA256,
                    iterations,
                    &SALT,
                    black_box(PASSWORD),
                    &mut key,
                );
                black_box(key);
            })
        }
        _ => return None,
    })
}

fn scrypt_op(imp: &str, log_n: u32) -> Option<Op> {
    Some(match imp {
        "ours" => {
            let cost = scrypt::ScryptCost {
                log_n,
                r: SCRYPT_R as usize,
                p: SCRYPT_P as usize,
            };
            let blocks = cost.scratch_blocks().ok()?;
            Box::new(move || {
                let mut scratch = vec![scrypt::ScryptBlock::default(); blocks];
                let mut key = [0u8; KEY_BYTES];
                scrypt::scrypt(black_box(PASSWORD), &SALT, cost, &mut scratch, &mut key)
                    .expect("a valid cost");
                black_box(key);
            })
        }
        "sha2" => {
            let params =
                rc_scrypt::Params::new(u8::try_from(log_n).ok()?, SCRYPT_R, SCRYPT_P).ok()?;
            Box::new(move || {
                let mut key = [0u8; KEY_BYTES];
                rc_scrypt::scrypt(black_box(PASSWORD), &SALT, &params, &mut key)
                    .expect("a valid length");
                black_box(key);
            })
        }
        #[cfg(not(target_arch = "wasm32"))]
        "awslc" => Box::new(move || {
            let mut key = [0u8; KEY_BYTES];
            aws_lc_scrypt(log_n, &mut key);
            black_box(key);
        }),
        _ => return None,
    })
}

fn keyed_hmac_op(imp: &str, m: Vec<u8>) -> Option<Op> {
    Some(match imp {
        "ours" => {
            let keyed = sha2_hmac::Hmac::<sha2_hmac::Sha256>::new(&HMAC_KEY);
            Box::new(move || {
                let mut mac = black_box(&keyed).clone();
                mac.update(black_box(&m));
                black_box(mac.finalize());
            })
        }
        "sha2" => {
            use hmac::{KeyInit as _, Mac as _};
            let keyed = hmac::Hmac::<sha2::Sha256>::new_from_slice(&HMAC_KEY).ok()?;
            Box::new(move || {
                let mut mac = black_box(&keyed).clone();
                mac.update(black_box(&m));
                black_box(mac.finalize().into_bytes());
            })
        }
        #[cfg(not(target_arch = "wasm32"))]
        "ring" => {
            let keyed = ring::hmac::Key::new(ring::hmac::HMAC_SHA256, &HMAC_KEY);
            Box::new(move || {
                black_box(ring::hmac::sign(black_box(&keyed), black_box(&m)));
            })
        }
        #[cfg(not(target_arch = "wasm32"))]
        "awslc" => {
            let keyed = aws_lc_rs::hmac::Key::new(aws_lc_rs::hmac::HMAC_SHA256, &HMAC_KEY);
            Box::new(move || {
                black_box(aws_lc_rs::hmac::sign(black_box(&keyed), black_box(&m)));
            })
        }
        _ => return None,
    })
}

#[cfg(not(target_arch = "wasm32"))]
#[expect(
    unsafe_code,
    reason = "aws-lc-rs exposes no scrypt, so the bench calls aws-lc's C"
)]
fn aws_lc_scrypt(log_n: u32, key: &mut [u8; KEY_BYTES]) {
    let memory = 129 * 2 * 64 * (SCRYPT_R as usize) * ((1_usize << log_n) + SCRYPT_P as usize + 2);
    // SAFETY: every pointer and length names a live slice or constant of that length, and
    // `EVP_PBE_scrypt` writes `key.len()` bytes to `key` only.
    let status = unsafe {
        aws_lc_sys::EVP_PBE_scrypt(
            black_box(PASSWORD).as_ptr().cast(),
            PASSWORD.len(),
            SALT.as_ptr(),
            SALT.len(),
            1_u64 << log_n,
            u64::from(SCRYPT_R),
            u64::from(SCRYPT_P),
            memory,
            key.as_mut_ptr(),
            key.len(),
        )
    };
    assert_eq!(status, 1, "aws-lc derived the key");
}
