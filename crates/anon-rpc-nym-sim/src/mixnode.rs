use anon_rpc_nym::lioness;
use anon_rpc_nym::sphinx::{ADDRESS_LEN, HEADER_LEN, open_payload};
use hkdf::Hkdf;
use sha2_hmac::{Hmac, Sha256};

const HOP_LEN: usize = 60;
const ROUTING_LEN: usize = 300;
const EXPAND: &[u8] =
    b"Dwste mou enan moxlo arketa makru kai ena upomoxlio gia na ton topothetisw kai tha kinisw thn gh.";
const PAYLOAD_SALT: &[u8] = b"sphinx-payload-key-V01-CS01-HKDF:SHA256-SALT";
const PAYLOAD_INFO: &[u8] = b"sphinx-payload-key-V01-CS01-HKDF:SHA256-INFO";

pub enum Peeled {
    Forward {
        next: [u8; ADDRESS_LEN],
        delay_nanos: u64,
        packet: Vec<u8>,
    },
    Final {
        destination: [u8; ADDRESS_LEN],
        plaintext: Vec<u8>,
    },
}

pub fn payload_key(seed: &[u8]) -> lioness::Key {
    let mut key = lioness::Key::zero();
    Hkdf::<Sha256>::new(Some(PAYLOAD_SALT), seed)
        .expand(PAYLOAD_INFO, key.as_mut())
        .expect("the key is short");
    key
}

pub fn peel(private: &[u8; 32], packet: &[u8]) -> Option<Peeled> {
    let (header, payload) = packet.split_at_checked(HEADER_LEN)?;
    let (alpha, rest) = header.split_first_chunk::<32>()?;
    let (tag, routing) = rest.split_first_chunk::<16>()?;
    let shared = x25519::x25519(private, alpha);
    let mut keys = [0u8; 288];
    Hkdf::<Sha256>::new(None, &shared)
        .expand(EXPAND, &mut keys)
        .ok()?;
    let mut hmac = Hmac::<Sha256>::new(&keys[16..32]);
    hmac.update(routing);
    if hmac.finalize()[..16] != tag[..] {
        return None;
    }
    let mut open = [0u8; ROUTING_LEN + HOP_LEN];
    open[..ROUTING_LEN].copy_from_slice(routing);
    let stream: &[u8; 16] = keys[..16].try_into().ok()?;
    aes_gcm::ctr::Aes128Ctr::new(stream, &[0; 16]).apply(&mut open);
    let mut payload = payload.to_vec();
    lioness::decrypt(&payload_key(&keys[32..48]), &mut payload);
    let address = open[4..36].try_into().ok()?;
    if open[0] == 2 {
        return Some(Peeled::Final {
            destination: address,
            plaintext: open_payload(&payload).ok()?.to_vec(),
        });
    }
    let blinding: &[u8; 32] = keys[224..256].try_into().ok()?;
    let mut packet = x25519::x25519(blinding, alpha).to_vec();
    packet.extend_from_slice(&open[44..60]);
    packet.extend_from_slice(&open[HOP_LEN..]);
    packet.extend_from_slice(&payload);
    Some(Peeled::Forward {
        next: address,
        delay_nanos: u64::from_be_bytes(open[36..44].try_into().ok()?),
        packet,
    })
}
