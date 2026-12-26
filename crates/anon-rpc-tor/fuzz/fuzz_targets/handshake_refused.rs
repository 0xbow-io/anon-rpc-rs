#![no_main]

use anon_rpc_tor::handshake::{
    FAST_KEY_LEN, FastClient, NTOR3_CIRCUIT_VERIFICATION, Ntor3Client, Ntor3Key, NtorClient,
    NtorKey, kdf_tor,
};
use libfuzzer_sys::fuzz_target;

const KEY_LEN: usize = 32;
const KEY_MATERIAL_MAX: usize = 128;

fn edit(reply: &mut [u8], edits: &[u8]) {
    if reply.is_empty() {
        return;
    }
    for (index, &mask) in edits.iter().enumerate() {
        let at = index % reply.len();
        reply[at] ^= mask;
    }
}

fn fast(seed: &[u8; 32], out_len: usize, fill: u8, edits: &[u8]) {
    let mut entropy = [0u8; FAST_KEY_LEN];
    entropy.copy_from_slice(&seed[..FAST_KEY_LEN]);
    let (client, x) = FastClient::start(entropy);
    let mut y = [0u8; FAST_KEY_LEN];
    y.copy_from_slice(&seed[32 - FAST_KEY_LEN..]);
    let mut kdf_seed = [0u8; 2 * FAST_KEY_LEN];
    kdf_seed[..FAST_KEY_LEN].copy_from_slice(&x);
    kdf_seed[FAST_KEY_LEN..].copy_from_slice(&y);
    let mut material = vec![0u8; FAST_KEY_LEN + out_len];
    kdf_tor(&kdf_seed, &mut material);
    let mut reply = [0u8; 2 * FAST_KEY_LEN];
    reply[..FAST_KEY_LEN].copy_from_slice(&y);
    reply[FAST_KEY_LEN..].copy_from_slice(&material[..FAST_KEY_LEN]);
    edit(&mut reply, edits);
    let mut out = vec![fill; out_len];
    let result = client.finish(&reply, &mut out);
    if edits.iter().all(|&mask| mask == 0) {
        assert!(result.is_ok(), "{result:?}");
        assert_eq!(out, material[FAST_KEY_LEN..]);
    } else if result.is_err() {
        assert!(out.iter().all(|&octet| octet == fill), "{result:?}");
    }
}

fn ntor(seed: &[u8; 32], out_len: usize, fill: u8, reply: &[u8]) {
    let relay = NtorKey {
        rsa_id: [seed[1]; 20],
        onion_key: [seed[2]; KEY_LEN],
    };
    let (client, _) = NtorClient::start(relay, *seed);
    let mut out = vec![fill; out_len];
    let result = client.finish(reply, &mut out);
    if result.is_err() {
        assert!(out.iter().all(|&octet| octet == fill), "{result:?}");
    }
}

fn ntor3(seed: &[u8; 32], fill: u8, reply: &[u8]) {
    let relay = Ntor3Key {
        ed_id: [seed[1]; KEY_LEN],
        onion_key: [seed[2]; KEY_LEN],
    };
    let mut onionskin = Vec::new();
    let Ok(client) = Ntor3Client::start(
        relay,
        *seed,
        &[],
        NTOR3_CIRCUIT_VERIFICATION,
        &mut onionskin,
    ) else {
        return;
    };
    let mut message = vec![fill; usize::from(fill) % 4];
    let before = message.clone();
    let result = client.finish(reply, NTOR3_CIRCUIT_VERIFICATION, &mut message);
    if result.is_err() {
        assert_eq!(message, before);
    }
}

fuzz_target!(|data: &[u8]| {
    let Some((seed, rest)) = data.split_first_chunk::<32>() else {
        return;
    };
    let Some((&shape, rest)) = rest.split_first() else {
        return;
    };
    let out_len = usize::from(shape) % (KEY_MATERIAL_MAX + 1);
    let fill = seed[0];
    fast(seed, out_len, fill, rest);
    ntor(seed, out_len, fill, rest);
    ntor3(seed, fill, rest);
});
