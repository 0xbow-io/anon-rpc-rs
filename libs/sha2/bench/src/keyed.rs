use std::hint::black_box;

use crate::{Op, message};

const HMAC_KEY: [u8; 32] = [0x0b; 32];

pub fn is_keyed(op: &str) -> bool {
    op.starts_with("hmac256k-")
}

pub fn select(imp: &str, op: &str) -> Option<Op> {
    let len: usize = op.strip_prefix("hmac256k-")?.parse().ok()?;
    keyed_hmac_op(imp, message(len))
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
