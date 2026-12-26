use std::fmt::Write as _;
use std::hint::black_box;

use anon_rpc_tor::crypt::{Body, ClientCrypt, TOR1_MATERIAL_LEN, Tor1Layer};
use anon_rpc_tor::dir::{Consensus, microdesc_digest, microdescs};

const CONSENSUS_ZST: &[u8] = include_bytes!(
    "../../../../../crates/anon-rpc-tor/fixtures/dir-2026-12-19/consensus-microdesc.zst"
);
const MICRODESCS_ZST: &[u8] =
    include_bytes!("../../../../../crates/anon-rpc-tor/fixtures/dir-2026-12-19/microdescs.zst");
const CONSENSUS_LEN: usize = 3_594_933;
const MICRODESCS_LEN: usize = 4_795_243;
const WINDOW_MAX: u64 = 1 << 23;
const MESSAGE_BYTES: usize = 16 * 1024;
const JSON_ROWS: u64 = 64;
const HOPS: usize = 3;

pub type Run = Box<dyn FnMut() -> usize>;

pub const KERNELS: &[&str] = &[
    "base64-encode",
    "base64-decode",
    "base64-decode-vartime",
    "sha1",
    "sha256",
    "sha512",
    "sha3-256",
    "shake128",
    "chacha20-poly1305-seal",
    "aes128-gcm-seal",
    "aes128-ctr",
    "aes128-ctr-100",
    "x25519",
    "ed25519-verify",
    "p256-ecdh",
    "mlkem768-encaps",
    "mlkem768-decaps",
    "zstd-consensus",
    "inflate-consensus",
    "json-read",
    "json-write",
    "http-head",
    "relay-encrypt",
    "relay-decrypt",
    "consensus-parse",
    "microdesc-parse",
];

fn message(len: usize) -> Vec<u8> {
    (0..len)
        .map(|i| u8::try_from((i * 31 + 7) % 251).expect("below 251"))
        .collect()
}

fn array<const N: usize>(salt: usize) -> [u8; N] {
    core::array::from_fn(|i| u8::try_from((i * 131 + salt) % 251).expect("below 251"))
}

pub fn consensus_text() -> Vec<u8> {
    zstd_decoder::decode(CONSENSUS_ZST, CONSENSUS_LEN, WINDOW_MAX)
        .expect("fixture decodes")
        .0
}

fn microdescs_text() -> String {
    let text = zstd_decoder::decode(MICRODESCS_ZST, MICRODESCS_LEN, WINDOW_MAX)
        .expect("fixture decodes")
        .0;
    String::from_utf8(text).expect("fixture is UTF-8")
}

fn json_rows() -> String {
    let mut text = String::from("[");
    for row in 0..JSON_ROWS {
        let comma = if row == 0 { "" } else { ",\n " };
        let digest = row.wrapping_mul(0x9e37_79b9_7f4a_7c15);
        let _ = write!(
            text,
            "{comma}{{\"id\": {row}, \"commitment\": \"0x{digest:016x}{digest:016x}{digest:016x}{digest:016x}\", \
             \"amount\": \"{}\", \"block\": {}, \"spent\": false, \"parents\": [null, {{\"depth\": {}, \
             \"rate\": 0.5}}]}}",
            digest / 3,
            19_000_000 + row,
            row % 7
        );
    }
    text.push(']');
    text
}

fn relay_crypt() -> ClientCrypt {
    let mut crypt = ClientCrypt::new();
    for hop in 0..HOPS {
        crypt
            .push(Tor1Layer::new(&array::<TOR1_MATERIAL_LEN>(hop)).0)
            .expect("three hops fit");
    }
    crypt
}

fn codec(name: &str) -> Option<Run> {
    let data = message(MESSAGE_BYTES);
    let text = ct_base64::encode(&data, ct_base64::Alphabet::Standard);
    Some(match name {
        "base64-encode" => Box::new(move || {
            ct_base64::encode(black_box(&data), ct_base64::Alphabet::Standard).len()
        }),
        "base64-decode" => Box::new(move || {
            ct_base64::decode(black_box(text.as_bytes()), ct_base64::Alphabet::Standard)
                .expect("valid")
                .len()
        }),
        "base64-decode-vartime" => Box::new(move || {
            let bytes = black_box(text.as_bytes()).to_vec();
            ct_base64::vartime_decode_in_place(bytes, ct_base64::Alphabet::Standard)
                .expect("valid")
                .len()
        }),
        "json-read" => {
            let rows = json_rows();
            Box::new(move || {
                drop(json::from_str::<json::Value>(black_box(&rows)).expect("rows"));
                rows.len()
            })
        }
        "json-write" => {
            let value: json::Value = json::from_str(&json_rows()).expect("rows");
            Box::new(move || json::encode_string(black_box(&value)).len())
        }
        "http-head" => {
            let head = b"HTTP/1.1 200 OK\r\nDate: Tue, 22 Dec 2026 12:00:00 GMT\r\nContent-Type: application/json\r\nContent-Length: 1234\r\nConnection: keep-alive\r\nVary: Origin\r\nAccess-Control-Allow-Origin: *\r\nCache-Control: no-cache\r\nServer: nginx\r\nX-Request-Id: 2f1c9a7e-5b8d-4c3e-9f21-7a6b5c4d3e2f\r\nStrict-Transport-Security: max-age=31536000\r\n\r\n";
            Box::new(move || {
                http1::parse_head(black_box(head))
                    .expect("valid")
                    .expect("whole")
                    .1
            })
        }
        _ => return None,
    })
}

fn hashes(name: &str) -> Option<Run> {
    let data = message(MESSAGE_BYTES);
    Some(match name {
        "sha1" => Box::new(move || usize::from(sha1::sha1(black_box(&data))[0])),
        "sha256" => Box::new(move || {
            let mut hash = sha2_hmac::Sha256::new();
            hash.update(black_box(&data));
            usize::from(hash.finalize()[0])
        }),
        "sha512" => Box::new(move || {
            let mut hash = sha2_hmac::Sha512::new();
            hash.update(black_box(&data));
            usize::from(hash.finalize()[0])
        }),
        "sha3-256" => Box::new(move || usize::from(keccak_kmac::sha3_256(black_box(&data))[0])),
        "shake128" => Box::new(move || {
            let mut xof = keccak_kmac::Shake128::new();
            xof.update(black_box(&data[..32]));
            let mut out = [0u8; 168 * 3];
            xof.finalize().squeeze(&mut out);
            usize::from(out[0])
        }),
        _ => return None,
    })
}

fn ciphers(name: &str) -> Option<Run> {
    let mut data = message(MESSAGE_BYTES);
    let aad = [5u8; 13];
    let nonce: [u8; 12] = array(3);
    Some(match name {
        "chacha20-poly1305-seal" => {
            let cipher = chacha20_poly1305::chacha20poly1305::ChaCha20Poly1305::new(&array(1));
            Box::new(move || {
                let tag = cipher
                    .seal_in_place_detached(&nonce, &aad, black_box(&mut data))
                    .expect("fits");
                usize::from(tag.as_slice()[0])
            })
        }
        "aes128-gcm-seal" => {
            let cipher = aes_gcm::gcm::Aes128Gcm::new(&array(1));
            Box::new(move || {
                let tag = cipher
                    .seal_in_place_detached(&nonce, &aad, black_box(&mut data))
                    .expect("fits");
                usize::from(tag.as_slice()[0])
            })
        }
        "aes128-ctr" => {
            let mut ctr = aes_gcm::ctr::Aes128Ctr::new(&array(1), &array(2));
            Box::new(move || {
                ctr.apply(black_box(&mut data));
                usize::from(data[0])
            })
        }
        "aes128-ctr-100" => {
            let mut ctr = aes_gcm::ctr::Aes128Ctr::new(&array(1), &array(2));
            Box::new(move || {
                for piece in data[..100 * 64].chunks_mut(100) {
                    ctr.apply(black_box(piece));
                }
                usize::from(data[0])
            })
        }
        _ => return None,
    })
}

fn public_key(name: &str) -> Option<Run> {
    Some(match name {
        "x25519" => {
            let scalar: [u8; 32] = array(1);
            let point = x25519::x25519_base(&array(2));
            Box::new(move || usize::from(x25519::x25519(black_box(&scalar), &point)[0]))
        }
        "ed25519-verify" => {
            let key = ed25519::SigningKey::from_seed(&array(1));
            let data = message(256);
            let signature = key.sign(&data).expect("signs");
            let public = *key.public_key();
            Box::new(move || {
                ed25519::verify(&public, black_box(&data), &signature).expect("verifies");
                1
            })
        }
        "p256-ecdh" => {
            let mut bytes: [u8; 32] = array(1);
            bytes[0] = 1;
            let secret = ecc_p256::SecretKey::from_bytes(&bytes).expect("in range");
            bytes[0] = 2;
            let peer = ecc_p256::SecretKey::from_bytes(&bytes)
                .expect("in range")
                .public_key();
            Box::new(move || {
                let shared = secret.diffie_hellman(black_box(&peer)).expect("valid");
                usize::from(shared.as_bytes()[0])
            })
        }
        _ => return kem(name),
    })
}

fn kem(name: &str) -> Option<Run> {
    use ml_kem::mlkem768 as mlkem;
    let dk = mlkem::DecapsulationKey::from_seed(&array(1));
    let ek = *dk.encapsulation_key().as_bytes();
    let m: [u8; 32] = array(2);
    Some(match name {
        "mlkem768-encaps" => Box::new(move || {
            let key = mlkem::EncapsulationKey::from_bytes(black_box(&ek)).expect("valid");
            let (ct, _) = key.encapsulate_derand(&m);
            usize::from(ct.as_ref()[0])
        }),
        "mlkem768-decaps" => {
            let (ct, _) = dk.encapsulation_key().encapsulate_derand(&m);
            Box::new(move || {
                let shared = dk.decapsulate(black_box(&ct));
                usize::from(shared.as_bytes()[0])
            })
        }
        _ => return None,
    })
}

fn decoders(name: &str, zlib: &[u8]) -> Option<Run> {
    Some(match name {
        "zstd-consensus" => Box::new(|| {
            zstd_decoder::decode(black_box(CONSENSUS_ZST), CONSENSUS_LEN, WINDOW_MAX)
                .expect("decodes")
                .0
                .len()
        }),
        "inflate-consensus" => {
            let zlib = zlib.to_vec();
            Box::new(move || {
                inflate_decoder::decompress(
                    inflate_decoder::Wrapper::Zlib,
                    black_box(&zlib),
                    CONSENSUS_LEN,
                )
                .expect("inflates")
                .0
                .len()
            })
        }
        _ => return None,
    })
}

fn tor(name: &str) -> Option<Run> {
    Some(match name {
        "relay-encrypt" => {
            let mut crypt = relay_crypt();
            let mut body: Body = [7; 509];
            Box::new(move || {
                let tag = crypt.encrypt(HOPS - 1, 3, black_box(&mut body)).expect("hop");
                usize::from(tag.as_slice()[0])
            })
        }
        "relay-decrypt" => {
            let mut crypt = relay_crypt();
            let mut body: Body = [7; 509];
            Box::new(move || usize::from(crypt.decrypt(3, black_box(&mut body)).is_some()))
        }
        "consensus-parse" => {
            let text = String::from_utf8(consensus_text()).expect("UTF-8");
            Box::new(move || {
                Consensus::parse(black_box(&text))
                    .expect("parses")
                    .relays
                    .len()
            })
        }
        "microdesc-parse" => {
            let text = microdescs_text();
            Box::new(move || {
                microdescs(black_box(&text))
                    .map(|document| {
                        let digest = microdesc_digest(document.text);
                        drop(document.parsed.expect("parses"));
                        usize::from(digest[0])
                    })
                    .sum()
            })
        }
        _ => return None,
    })
}

pub fn prepare(name: &str, zlib: &[u8]) -> Option<Run> {
    codec(name)
        .or_else(|| hashes(name))
        .or_else(|| ciphers(name))
        .or_else(|| public_key(name))
        .or_else(|| decoders(name, zlib))
        .or_else(|| tor(name))
}
