use std::hint::black_box;

use tls_client::codec::Writer;
use tls_client::messages::{self, ClientHelloFields, KeyShareEntry};
use tls_client::record::{ContentType, HEADER_LEN, MAX_RECORD, Protection};
use tls_client::schedule::{self, Secret};
use tls_client::suite::HashAlg;
use tls_client::{CipherSuite, NamedGroup, Provider};

const RECORD: usize = 16_384;
const RFC8448_SIMPLE: &str = include_str!("../../lean/vectors/rfc8448/sec3-simple-1rtt.txt");
const FLIGHT: [&str; 5] = [
    "ServerHello",
    "EncryptedExtensions",
    "Certificate",
    "CertificateVerify",
    "Finished",
];

fn hex(s: &str) -> Vec<u8> {
    ct_hex::decode(s.as_bytes(), ct_hex::Alphabet::Either).expect("hex")
}

fn server_message(name: &str) -> Vec<u8> {
    let key = format!("construct side=server message={name} msg=");
    let line = RFC8448_SIMPLE
        .lines()
        .find(|l| l.starts_with(&key))
        .expect("the trace holds the message");
    hex(line[key.len()..].split(' ').next().expect("a value"))
}

pub fn run<P: Provider>(p: &P, op: &str, iterations: u64) -> bool {
    match op {
        "schedule-sha256" => schedule_once_loop(p, CipherSuite::Aes128GcmSha256, iterations),
        "schedule-sha384" => schedule_once_loop(p, CipherSuite::Aes256GcmSha384, iterations),
        "seal-aes128gcm" => seal(p, CipherSuite::Aes128GcmSha256, iterations),
        "seal-chacha20poly1305" => seal(p, CipherSuite::ChaCha20Poly1305Sha256, iterations),
        "open-aes128gcm" => open(p, CipherSuite::Aes128GcmSha256, iterations),
        "open-chacha20poly1305" => open(p, CipherSuite::ChaCha20Poly1305Sha256, iterations),
        "codec-hello" => hello(iterations),
        "codec-flight" => flight(iterations),
        _ => return false,
    }
    true
}

fn schedule_once_loop<P: Provider>(p: &P, suite: CipherSuite, iterations: u64) {
    let alg = suite.hash();
    let ecdhe = [0x42u8; 32];
    let h = [0x17u8; 48];
    let h = &h[..alg.len()];
    for _ in 0..iterations {
        black_box(schedule_once(
            p,
            suite,
            alg,
            black_box(&ecdhe),
            black_box(h),
        ));
    }
}

fn schedule_once<P: Provider>(
    p: &P,
    suite: CipherSuite,
    alg: HashAlg,
    ecdhe: &[u8],
    h: &[u8],
) -> (Secret, Secret) {
    let early = schedule::early_secret(p, alg, None);
    let hs = schedule::handshake_secret(p, alg, &early, ecdhe);
    let c_hs = schedule::derive_secret_from_hash(p, alg, &hs, b"c hs traffic", h);
    let s_hs = schedule::derive_secret_from_hash(p, alg, &hs, b"s hs traffic", h);
    black_box(schedule::traffic_keys(p, suite, &c_hs));
    black_box(schedule::traffic_keys(p, suite, &s_hs));
    let server_finished = schedule::verify_data_from_hash(p, alg, &s_hs, h);
    let master = schedule::master_secret(p, alg, &hs);
    let c_ap = schedule::derive_secret_from_hash(p, alg, &master, b"c ap traffic", h);
    let s_ap = schedule::derive_secret_from_hash(p, alg, &master, b"s ap traffic", h);
    black_box(schedule::derive_secret_from_hash(
        p,
        alg,
        &master,
        b"exp master",
        h,
    ));
    black_box(schedule::traffic_keys(p, suite, &c_ap));
    black_box(schedule::traffic_keys(p, suite, &s_ap));
    let client_finished = schedule::verify_data_from_hash(p, alg, &c_hs, h);
    (server_finished, client_finished)
}

fn protection<P: Provider>(p: &P, suite: CipherSuite) -> Protection<P::RecordKey> {
    let secret = Secret::from_slice(&[0x33; 48][..suite.hash().len()]);
    let keys = schedule::traffic_keys(p, suite, &secret);
    Protection::new(p, suite, &keys).expect("the provider takes the key")
}

fn seal<P: Provider>(p: &P, suite: CipherSuite, iterations: u64) {
    let mut prot = protection(p, suite);
    let mut buf = vec![0x5au8; MAX_RECORD];
    for _ in 0..iterations {
        prot = prot.at_sequence(0);
        let n = prot
            .seal(ContentType::ApplicationData, black_box(&mut buf), RECORD, 0)
            .expect("seals");
        black_box(&buf[..n]);
    }
}

fn open<P: Provider>(p: &P, suite: CipherSuite, iterations: u64) {
    let mut sealed = vec![0x5au8; MAX_RECORD];
    let len = protection(p, suite)
        .seal(ContentType::ApplicationData, &mut sealed, RECORD, 0)
        .expect("seals");
    sealed.truncate(len);
    let mut prot = protection(p, suite);
    let mut buf = sealed.clone();
    for _ in 0..iterations {
        prot = prot.at_sequence(0);
        buf.copy_from_slice(&sealed);
        let (t, len) = prot.open(black_box(&mut buf)).expect("opens");
        assert!(t == ContentType::ApplicationData && len == RECORD);
        black_box(&buf[HEADER_LEN..HEADER_LEN + len]);
    }
}

fn hello(iterations: u64) {
    let shares: Vec<(u16, Vec<u8>)> = NamedGroup::DEFAULT_SHARES
        .iter()
        .map(|g| (g.code(), vec![0x11u8; g.client_share_len()]))
        .collect();
    let entries: Vec<KeyShareEntry<'_>> = shares
        .iter()
        .map(|(group, key_exchange)| KeyShareEntry {
            group: *group,
            key_exchange,
        })
        .collect();
    let groups: Vec<u16> = NamedGroup::DEFAULT.iter().map(|g| g.code()).collect();
    let suites = [0x1301u16, 0x1303];
    let schemes = [0x0403u16, 0x0503, 0x0804, 0x0805, 0x0807, 0x0904];
    let fields = ClientHelloFields {
        random: &[7; 32],
        session_id: &[9; 32],
        cipher_suites: &suites,
        server_name: Some(&b"server.tls-testkit.example"[..]),
        groups: &groups,
        key_shares: &entries,
        signature_schemes: &schemes,
        alpn: &[&b"h2"[..], &b"http/1.1"[..]],
        cookie: None,
    };
    let mut buf = vec![0u8; 4096];
    for _ in 0..iterations {
        let mut w = Writer::new(black_box(&mut buf));
        let at = messages::encode_client_hello(&mut w, black_box(&fields)).expect("fits");
        black_box((at, w.len()));
    }
}

fn flight(iterations: u64) {
    let msgs: Vec<Vec<u8>> = FLIGHT.iter().map(|m| server_message(m)).collect();
    for _ in 0..iterations {
        let sh = messages::decode_server_hello(black_box(&msgs[0][4..])).expect("decodes");
        black_box(sh.cipher_suite);
        let ee = messages::decode_encrypted_extensions(black_box(&msgs[1][4..])).expect("decodes");
        black_box(ee.len());
        let c = messages::decode_certificate(black_box(&msgs[2][4..]), &[]).expect("decodes");
        black_box(c.chain.len());
        let cv = messages::decode_certificate_verify(black_box(&msgs[3][4..])).expect("decodes");
        black_box(cv.scheme);
        let f = messages::decode_finished(black_box(&msgs[4][4..]), 32).expect("decodes");
        black_box(f);
    }
}
