use std::collections::BTreeMap;

use anon_rpc_tor::handshake::{FastClient, Ntor3Client, Ntor3Key, NtorClient, NtorKey};
use cipher::{KeyIvInit, StreamCipher};
use digest::{Digest, ExtendableOutput, KeyInit, Mac, Update, XofReader};
use subtle::ConstantTimeEq;
use tor_bytes::{SecretBuf, Writer};
use tor_llcrypto::cipher::aes::Aes256Ctr;
use tor_llcrypto::d::{Sha1, Sha3_256, Sha256, Shake256};
use tor_llcrypto::pk::curve25519::{PublicKey, SharedSecret, StaticSecret};

use crate::meter::{Meter, keep};

type Fields = BTreeMap<String, Vec<u8>>;

fn array<const N: usize>(fields: &Fields, key: &str) -> [u8; N] {
    fields[key].clone().try_into().expect("length")
}

const NTOR_PROTOID: &[u8] = b"ntor-curve25519-sha256-1";

fn arti_ntor(x: [u8; 32], id: [u8; 20], b: [u8; 32], reply: &[u8], keys: usize) -> SecretBuf {
    let my_sk = StaticSecret::from(x);
    let my_public = PublicKey::from(&my_sk);
    let relay_pk = PublicKey::from(b);
    let mut onionskin: Vec<u8> = Vec::new();
    onionskin.write(&id).expect("fits");
    onionskin.write(&relay_pk).expect("fits");
    onionskin.write(&my_public).expect("fits");
    keep(onionskin);
    let their_pk = PublicKey::from(<[u8; 32]>::try_from(&reply[..32]).expect("32"));
    let auth = &reply[32..64];
    let xy = my_sk.diffie_hellman(&their_pk);
    let xb = my_sk.diffie_hellman(&relay_pk);
    let mut secret_input = SecretBuf::new();
    for part in [
        xy.as_bytes(),
        xb.as_bytes(),
        &id[..],
        relay_pk.as_bytes(),
        my_public.as_bytes(),
        their_pk.as_bytes(),
        NTOR_PROTOID,
    ] {
        secret_input.write(part).expect("fits");
    }
    let verify = {
        let mut m =
            <hmac::Hmac<Sha256> as KeyInit>::new_from_slice(b"ntor-curve25519-sha256-1:verify")
                .expect("any key");
        Mac::update(&mut m, &secret_input[..]);
        m.finalize()
    };
    let mut auth_input = Vec::new();
    auth_input.write_and_consume(verify).expect("fits");
    for part in [
        &id[..],
        relay_pk.as_bytes(),
        their_pk.as_bytes(),
        my_public.as_bytes(),
        NTOR_PROTOID,
        b"Server",
    ] {
        auth_input.write(part).expect("fits");
    }
    let auth_mac = {
        let mut m =
            <hmac::Hmac<Sha256> as KeyInit>::new_from_slice(b"ntor-curve25519-sha256-1:mac")
                .expect("any key");
        Mac::update(&mut m, &auth_input[..]);
        m.finalize().into_bytes()
    };
    let okay = auth_mac.as_slice().ct_eq(auth)
        & subtle::Choice::from(u8::from(xy.was_contributory()))
        & subtle::Choice::from(u8::from(xb.was_contributory()));
    assert!(bool::from(okay));
    let hkdf = hkdf::Hkdf::<Sha256>::new(
        Some(b"ntor-curve25519-sha256-1:key_extract"),
        &secret_input[..],
    );
    let mut result: SecretBuf = vec![0; keys].into();
    hkdf.expand(b"ntor-curve25519-sha256-1:key_expand", result.as_mut())
        .expect("short");
    result
}

fn legacy_kdf(seed: &[u8], first: u8, n_bytes: usize) -> SecretBuf {
    let mut result = SecretBuf::with_capacity(n_bytes + 20);
    let mut k = first;
    while result.len() < n_bytes {
        let mut d = <Sha1 as Digest>::new();
        Digest::update(&mut d, seed);
        Digest::update(&mut d, [k]);
        result.extend_from_slice(&d.finalize());
        k += 1;
    }
    result.truncate(n_bytes);
    result
}

fn arti_fast(x: [u8; 20], reply: &[u8], keys: usize) -> SecretBuf {
    let mut inp = SecretBuf::with_capacity(40);
    inp.extend_from_slice(&x);
    inp.extend_from_slice(&reply[..20]);
    let kh = legacy_kdf(&inp[..], 0, 20);
    assert!(bool::from(kh[..].ct_eq(&reply[20..40])));
    legacy_kdf(&inp[..], 1, keys)
}

fn encap(w: &mut impl Writer, data: &[u8]) {
    w.write_u64(data.len() as u64);
    w.write_all(data);
}

struct Hasher<U>(U);
impl<U: Update> Writer for Hasher<U> {
    fn write_all(&mut self, bytes: &[u8]) {
        self.0.update(bytes);
    }
}

const T3: &str = "ntor3-curve25519-sha3_256-1";

fn tweak(suffix: &str) -> Vec<u8> {
    format!("{T3}:{suffix}").into_bytes()
}

fn sha3_tweaked(suffix: &str, data: &[u8]) -> [u8; 32] {
    let t = tweak(suffix);
    let mut d = <Sha3_256 as Digest>::new();
    Digest::update(&mut d, (t.len() as u64).to_be_bytes());
    Digest::update(&mut d, &t);
    Digest::update(&mut d, data);
    d.finalize().into()
}

struct Ntor3Hello {
    my_sk: StaticSecret,
    my_public: PublicKey,
    relay_pk: PublicKey,
    bx: SharedSecret,
    msg_mac: [u8; 32],
}

fn arti_ntor3_hello(
    x: [u8; 32],
    id: &[u8; 32],
    b: [u8; 32],
    message: &[u8],
    ver: &[u8],
) -> Ntor3Hello {
    let my_sk = StaticSecret::from(x);
    let my_public = PublicKey::from(&my_sk);
    let relay_pk = PublicKey::from(b);
    let bx = my_sk.diffie_hellman(&relay_pk);
    let mut kdf = Hasher(Shake256::default());
    encap(&mut kdf, &tweak("kdf_phase1"));
    for part in [
        bx.as_bytes(),
        &id[..],
        my_public.as_bytes(),
        relay_pk.as_bytes(),
        T3.as_bytes(),
    ] {
        kdf.write_all(part);
    }
    encap(&mut kdf, ver);
    let mut r = kdf.0.finalize_xof();
    let (mut enc_key, mut mac_key) = ([0u8; 32], [0u8; 32]);
    r.read(&mut enc_key);
    r.read(&mut mac_key);
    let mut mac = Hasher(<Sha3_256 as Digest>::new());
    encap(&mut mac, &tweak("msg_mac"));
    encap(&mut mac, &mac_key);
    for part in [&id[..], relay_pk.as_bytes(), my_public.as_bytes()] {
        mac.write_all(part);
    }
    let mut encrypted = message.to_vec();
    Aes256Ctr::new(&enc_key.into(), &cipher::Array::default()).apply_keystream(&mut encrypted);
    mac.write_all(&encrypted);
    let msg_mac: [u8; 32] = mac.0.finalize().into();
    let mut onionskin = Vec::new();
    for part in [
        &id[..],
        relay_pk.as_bytes(),
        my_public.as_bytes(),
        &encrypted,
        &msg_mac,
    ] {
        onionskin.write_all(part);
    }
    keep(onionskin);
    Ntor3Hello {
        my_sk,
        my_public,
        relay_pk,
        bx,
        msg_mac,
    }
}

fn arti_ntor3(
    x: [u8; 32],
    id: [u8; 32],
    b: [u8; 32],
    message: &[u8],
    ver: &[u8],
    reply: &[u8],
    keys: usize,
) -> (Vec<u8>, SecretBuf) {
    let Ntor3Hello {
        my_sk,
        my_public,
        relay_pk,
        bx,
        msg_mac,
    } = arti_ntor3_hello(x, &id, b, message, ver);
    let y_pk = PublicKey::from(<[u8; 32]>::try_from(&reply[..32]).expect("32"));
    let auth = &reply[32..64];
    let encrypted_reply = &reply[64..];
    let yx = my_sk.diffie_hellman(&y_pk);
    let mut si = SecretBuf::new();
    for part in [
        yx.as_bytes(),
        bx.as_bytes(),
        &id[..],
        relay_pk.as_bytes(),
        my_public.as_bytes(),
        y_pk.as_bytes(),
        T3.as_bytes(),
    ] {
        si.write_all(part);
    }
    encap(&mut si, ver);
    let key_seed = sha3_tweaked("key_seed", &si);
    let verify = sha3_tweaked("verify", &si);
    let mut auth_hash = Hasher(<Sha3_256 as Digest>::new());
    encap(&mut auth_hash, &tweak("auth_final"));
    for part in [
        &verify[..],
        &id[..],
        relay_pk.as_bytes(),
        y_pk.as_bytes(),
        my_public.as_bytes(),
        &msg_mac,
    ] {
        auth_hash.write_all(part);
    }
    encap(&mut auth_hash, encrypted_reply);
    auth_hash.write_all(T3.as_bytes());
    auth_hash.write_all(b"Server");
    let computed: [u8; 32] = auth_hash.0.finalize().into();
    let okay = computed.ct_eq(auth)
        & subtle::Choice::from(u8::from(yx.was_contributory()))
        & subtle::Choice::from(u8::from(bx.was_contributory()));
    let mut xof = Hasher(Shake256::default());
    encap(&mut xof, &tweak("kdf_final"));
    xof.write_all(&key_seed);
    let mut r = xof.0.finalize_xof();
    let mut enc_key = [0u8; 32];
    r.read(&mut enc_key);
    let mut server_reply = encrypted_reply.to_vec();
    Aes256Ctr::new(&enc_key.into(), &cipher::Array::default()).apply_keystream(&mut server_reply);
    assert!(bool::from(okay));
    let mut material: SecretBuf = vec![0; keys].into();
    r.read(material.as_mut());
    (server_reply, material)
}

pub fn run(meter: &Meter) {
    let mut fast_done = false;
    for (kind, fields) in crate::vectors::handshakes() {
        match kind.as_str() {
            "ntor" => ntor(meter, &fields),
            "ntor3" => ntor3(meter, &fields),
            "fast" if !fast_done => {
                fast(meter, &fields);
                fast_done = true;
            }
            _ => {}
        }
    }
}

fn ntor(meter: &Meter, f: &Fields) {
    let key = NtorKey {
        rsa_id: array(f, "id"),
        onion_key: array(f, "b"),
    };
    let (server, expected) = (&f["server"], &f["keys"]);
    let mut out = vec![0u8; expected.len()];
    let x = array(f, "x");
    NtorClient::start(key, x)
        .0
        .finish(server, &mut out)
        .expect("valid");
    assert_eq!(&out, expected);
    assert_eq!(
        arti_ntor(x, key.rsa_id, key.onion_key, server, expected.len())[..],
        expected[..]
    );
    meter.compare(
        "ntor client start + finish",
        1,
        &mut [
            ("ours", &mut || {
                let (client, onionskin) = NtorClient::start(key, keep(x));
                keep(onionskin);
                client.finish(keep(server), &mut out).expect("valid");
            }),
            ("arti", &mut || {
                keep(arti_ntor(
                    keep(x),
                    key.rsa_id,
                    key.onion_key,
                    server,
                    expected.len(),
                ));
            }),
        ],
    );
}

fn ntor3(meter: &Meter, f: &Fields) {
    let key = Ntor3Key {
        ed_id: array(f, "id"),
        onion_key: x25519::x25519_base(&array(f, "b_secret")),
    };
    let (message, ver, server, expected) =
        (&f["message"], &f["verification"], &f["server"], &f["keys"]);
    let x = array(f, "x");
    let (reply, keys) = arti_ntor3(
        x,
        key.ed_id,
        key.onion_key,
        message,
        ver,
        server,
        expected.len(),
    );
    assert_eq!((&reply, &keys[..]), (&f["reply"], &expected[..]));
    let mut onionskin = Vec::new();
    let mut plain = Vec::new();
    let mut out = vec![0u8; expected.len()];
    let client = Ntor3Client::start(key, x, message, ver, &mut onionskin).expect("short");
    client
        .finish(server, ver, &mut plain)
        .expect("valid")
        .squeeze(&mut out);
    assert_eq!((&plain, &out), (&f["reply"], expected));
    meter.compare(
        "ntor3 client start + finish",
        1,
        &mut [
            ("ours", &mut || {
                onionskin.clear();
                plain.clear();
                let client =
                    Ntor3Client::start(key, keep(x), message, ver, &mut onionskin).expect("short");
                let mut stream = client.finish(keep(server), ver, &mut plain).expect("valid");
                stream.squeeze(&mut out);
            }),
            ("arti", &mut || {
                keep(arti_ntor3(
                    keep(x),
                    key.ed_id,
                    key.onion_key,
                    message,
                    ver,
                    server,
                    expected.len(),
                ));
            }),
        ],
    );
}

fn fast(meter: &Meter, f: &Fields) {
    let (server, expected) = (&f["server"], &f["keys"]);
    let x = array(f, "x");
    assert_eq!(arti_fast(x, server, expected.len())[..], expected[..]);
    let mut out = vec![0u8; expected.len()];
    FastClient::start(x)
        .0
        .finish(server, &mut out)
        .expect("valid");
    assert_eq!(&out, expected);
    meter.compare(
        "CREATE_FAST client start + finish",
        1,
        &mut [
            ("ours", &mut || {
                let (client, onionskin) = FastClient::start(keep(x));
                keep(onionskin);
                client.finish(keep(server), &mut out).expect("valid");
            }),
            ("arti", &mut || {
                keep(arti_fast(keep(x), server, expected.len()));
            }),
        ],
    );
}
