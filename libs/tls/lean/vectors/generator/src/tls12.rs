use std::fmt::Write as _;
use std::sync::Arc;

use ring::{aead, digest};
use rustls::crypto::{CryptoProvider, SupportedKxGroup};
use rustls::pki_types::ServerName;
use rustls::{
    ClientConfig, ClientConnection, ConnectionTrafficSecrets, ServerConfig, ServerConnection,
    SupportedCipherSuite,
};

use crate::kx::{self, Group};
use crate::{cert, hex, rand, FixedTime, Secrets, DETERMINISTIC};

#[derive(Clone, Copy)]
struct Suite12 {
    code: u16,
    rustls: SupportedCipherSuite,
    aead: &'static aead::Algorithm,
    hash: &'static digest::Algorithm,
    hash_name: &'static str,
}

fn suites() -> [Suite12; 3] {
    use rustls::crypto::ring::cipher_suite as cs;
    [
        Suite12 {
            code: 0xc02b,
            rustls: cs::TLS_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256,
            aead: &aead::AES_128_GCM,
            hash: &digest::SHA256,
            hash_name: "sha256",
        },
        Suite12 {
            code: 0xc02c,
            rustls: cs::TLS_ECDHE_ECDSA_WITH_AES_256_GCM_SHA384,
            aead: &aead::AES_256_GCM,
            hash: &digest::SHA384,
            hash_name: "sha384",
        },
        Suite12 {
            code: 0xcca9,
            rustls: cs::TLS_ECDHE_ECDSA_WITH_CHACHA20_POLY1305_SHA256,
            aead: &aead::CHACHA20_POLY1305,
            hash: &digest::SHA256,
            hash_name: "sha256",
        },
    ]
}

const GROUPS: [&Group; 3] = [&kx::X25519, &kx::SECP256R1, &kx::SECP384R1];

fn provider(group: &'static Group, suite: Suite12) -> Arc<CryptoProvider> {
    Arc::new(CryptoProvider {
        cipher_suites: vec![suite.rustls],
        kx_groups: vec![group as &'static dyn SupportedKxGroup],
        secure_random: &DETERMINISTIC,
        ..rustls::crypto::ring::default_provider()
    })
}

fn configs(
    id: &cert::Identity,
    group: &'static Group,
    suite: Suite12,
    secrets: Arc<Secrets>,
) -> (Arc<ClientConfig>, Arc<ServerConfig>) {
    let verifier = Arc::new(cert::Verifier {
        cert: id.cert.clone(),
        public_key: id.public_key().to_vec(),
    });
    let mut c = ClientConfig::builder_with_details(provider(group, suite), Arc::new(FixedTime))
        .with_protocol_versions(&[&rustls::version::TLS12])
        .expect("TLS 1.2")
        .dangerous()
        .with_custom_certificate_verifier(verifier)
        .with_no_client_auth();
    c.key_log = secrets.clone();
    c.enable_secret_extraction = true;
    let mut s = ServerConfig::builder_with_details(provider(group, suite), Arc::new(FixedTime))
        .with_protocol_versions(&[&rustls::version::TLS12])
        .expect("TLS 1.2")
        .with_no_client_auth()
        .with_cert_resolver(Arc::new(cert::Resolver(id.certified_key())));
    s.key_log = secrets;
    s.enable_secret_extraction = true;
    (Arc::new(c), Arc::new(s))
}

const MAX_FLIGHTS: usize = 8;

fn handshake(client: &mut ClientConnection, server: &mut ServerConnection) -> (Vec<u8>, Vec<u8>) {
    let mut to_server = Vec::new();
    let mut to_client = Vec::new();
    for _ in 0..MAX_FLIGHTS {
        let mut c = Vec::new();
        while client.wants_write() {
            client.write_tls(&mut c).expect("write to a Vec");
        }
        let mut s = Vec::new();
        while server.wants_write() {
            server.write_tls(&mut s).expect("write to a Vec");
        }
        if c.is_empty() && s.is_empty() {
            assert!(
                !client.is_handshaking() && !server.is_handshaking(),
                "handshake done"
            );
            return (to_server, to_client);
        }
        let mut rd = &c[..];
        while !rd.is_empty() {
            server.read_tls(&mut rd).expect("read from a slice");
            server.process_new_packets().expect("the server accepts");
        }
        let mut rd = &s[..];
        while !rd.is_empty() {
            client.read_tls(&mut rd).expect("read from a slice");
            client.process_new_packets().expect("the client accepts");
        }
        to_server.extend(c);
        to_client.extend(s);
    }
    panic!("no quiescence after {MAX_FLIGHTS} flights");
}

struct Side {
    messages: Vec<Vec<u8>>,
    finished_record: Vec<u8>,
}

fn split(stream: &[u8]) -> Side {
    let mut at = 0;
    let mut plain = Vec::new();
    let mut after_ccs = Vec::new();
    let mut ccs = false;
    while at < stream.len() {
        let len = usize::from(u16::from_be_bytes([stream[at + 3], stream[at + 4]]));
        let rec = &stream[at..at + 5 + len];
        match (rec[0], ccs) {
            (20, false) => ccs = true,
            (22, false) => plain.extend_from_slice(&rec[5..]),
            (22, true) => after_ccs.push(rec.to_vec()),
            (t, c) => panic!("record type {t} after change_cipher_spec {c}"),
        }
        at += 5 + len;
    }
    assert_eq!(after_ccs.len(), 1, "one Finished record");
    let mut messages = Vec::new();
    let mut i = 0;
    while i < plain.len() {
        let len = usize::from(plain[i + 1]) << 16
            | usize::from(plain[i + 2]) << 8
            | usize::from(plain[i + 3]);
        messages.push(plain[i..i + 4 + len].to_vec());
        i += 4 + len;
    }
    Side {
        messages,
        finished_record: after_ccs.remove(0),
    }
}

fn keys(s: &ConnectionTrafficSecrets) -> (&[u8], &[u8]) {
    match s {
        ConnectionTrafficSecrets::Aes128Gcm { key, iv }
        | ConnectionTrafficSecrets::Aes256Gcm { key, iv }
        | ConnectionTrafficSecrets::Chacha20Poly1305 { key, iv } => (key.as_ref(), iv.as_ref()),
        _ => panic!("unexpected suite"),
    }
}

fn open_finished(suite: Suite12, key: &[u8], iv: &[u8], record: &[u8]) -> Vec<u8> {
    let gcm = suite.aead != &aead::CHACHA20_POLY1305;
    let (nonce, body) = if gcm {
        let mut n = [0u8; 12];
        n[..4].copy_from_slice(&iv[..4]);
        n[4..].copy_from_slice(&record[5..13]);
        (n, &record[13..])
    } else {
        (iv.try_into().expect("a 12-octet IV"), &record[5..])
    };
    let plain_len = body.len() - suite.aead.tag_len();
    let mut aad = [0u8; 13];
    aad[8..11].copy_from_slice(&[22, 3, 3]);
    aad[11..].copy_from_slice(&u16::try_from(plain_len).expect("short").to_be_bytes());
    let k = aead::LessSafeKey::new(aead::UnboundKey::new(suite.aead, key).expect("key"));
    let mut buf = body.to_vec();
    let plain = k
        .open_in_place(
            aead::Nonce::assume_unique_for_key(nonce),
            aead::Aad::from(aad),
            &mut buf,
        )
        .expect("the Finished record opens");
    plain.to_vec()
}

fn connection(id: &cert::Identity, group: &'static Group, suite: Suite12) -> String {
    let name = format!("tls12-{:04x}-{}", suite.code, group.name);
    rand::reset(&name);
    let secrets = Arc::new(Secrets::default());
    let (cc, sc) = configs(id, group, suite, secrets.clone());
    let sni = ServerName::try_from("tls-vectors.test").expect("server name");
    let mut client = ClientConnection::new(cc, sni).expect("client");
    let mut server = ServerConnection::new(sc).expect("server");
    let (to_server, to_client) = handshake(&mut client, &mut server);
    let c = split(&to_server);
    let s = split(&to_client);
    assert_eq!(c.messages.len(), 2, "ClientHello and ClientKeyExchange");
    let mut messages = vec![c.messages[0].clone()];
    messages.extend(s.messages.iter().cloned());
    messages.push(c.messages[1].clone());
    let session = messages.concat();
    let client_random = &c.messages[0][6..38];
    let server_random = &s.messages[0][6..38];
    let keys_used = rand::take_keys();
    assert_eq!(keys_used.len(), 2, "one key share each");
    let pms = kx::ecdh(group, &keys_used[0].ec_private, &keys_used[1].share);
    assert_eq!(
        pms,
        kx::ecdh(group, &keys_used[1].ec_private, &keys_used[0].share)
    );
    let master = secrets.get("CLIENT_RANDOM").expect("the master secret");
    let ex = client.dangerous_extract_secrets().expect("client secrets");
    let (client_key, client_iv) = keys(&ex.tx.1);
    let (server_key, server_iv) = keys(&ex.rx.1);
    let fixed = if suite.aead == &aead::CHACHA20_POLY1305 {
        12
    } else {
        4
    };
    let key_block = [
        client_key,
        server_key,
        &client_iv[..fixed],
        &server_iv[..fixed],
    ]
    .concat();
    let client_finished = open_finished(suite, client_key, client_iv, &c.finished_record);
    let server_finished = open_finished(suite, server_key, server_iv, &s.finished_record);
    assert_eq!(
        client_finished[..4],
        [20, 0, 0, 12],
        "the client's Finished"
    );
    assert_eq!(
        server_finished[..4],
        [20, 0, 0, 12],
        "the server's Finished"
    );
    assert_eq!(
        digest::digest(suite.hash, &session).as_ref().len(),
        suite.hash.output_len(),
        "the session hash"
    );
    format!(
        "tls12 suite={:04x} group={} hash={} client_random={} server_random={} pms={} \
         messages={} client_finished={} master={} key_block={} client_verify={} server_verify={}",
        suite.code,
        group.name,
        suite.hash_name,
        hex(client_random),
        hex(server_random),
        hex(&pms),
        hex(&session),
        hex(&client_finished),
        hex(&master),
        hex(&key_block),
        hex(&client_finished[4..]),
        hex(&server_finished[4..]),
    )
}

pub fn write(path: &std::path::Path) {
    let id = cert::Identity::new();
    let mut out = String::from(
        "# TLS 1.2 key schedules (RFC 5246 sections 5, 6.3 and 7.4.9; RFC 7627 section 4) from\n\
         # in-memory rustls 0.23.46 handshakes on ring 0.17.14, Ed25519 certificate, one line per\n\
         # suite and group. `messages` is ClientHello through ClientKeyExchange as sent; `pms` is\n\
         # the ECDHE shared secret from the recorded private keys; `master` is rustls's\n\
         # CLIENT_RANDOM key log entry; `key_block` is the client and server write keys and IVs\n\
         # rustls hands out (the GCM IV is its 4-octet salt); the verify_data values are read by\n\
         # opening each side's Finished record with those keys.\n\
         # Written by vectors/generator. To regenerate:\n\
         # cargo run --release --locked --offline --manifest-path vectors/generator/Cargo.toml -- tls12 vectors/tls12/key-schedule.txt\n",
    );
    for suite in suites() {
        for group in GROUPS {
            let _ = writeln!(out, "{}", connection(&id, group, suite));
        }
    }
    std::fs::create_dir_all(path.parent().expect("a directory")).expect("output directory");
    std::fs::write(path, out).expect("write the key schedules");
    println!("{}", path.display());
}
