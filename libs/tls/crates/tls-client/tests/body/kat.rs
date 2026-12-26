use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use tls_client::NamedGroup;
use tls_client::checks::{self, Offer};
use tls_client::codec::Reader;
use tls_client::error::{AlertDescription, Error, Reason};
use tls_client::group::{self, KeyShare, MAX_SHARED_SECRET, MlKem};
use tls_client::messages;
use tls_client::provider::KemSecret;
use tls_client::record::{self, ContentType, HEADER_LEN, Header, Protection};
use tls_client::schedule::{self, MAX_HKDF_LABEL, Secret, TrafficKeys};
use tls_client::suite::{CipherSuite, HashAlg, IV_LEN, MAX_KEY_LEN, TAG_LEN};
use tls_client::transcript;

fn vectors() -> PathBuf {
    PathBuf::from(LIBRARY).join("lean/vectors")
}

struct Line {
    kind: String,
    fields: Vec<(String, String)>,
}

impl Line {
    fn opt(&self, k: &str) -> Option<&str> {
        self.fields
            .iter()
            .find(|(n, _)| n == k)
            .map(|(_, v)| v.as_str())
    }

    fn str(&self, k: &str) -> &str {
        self.opt(k)
            .unwrap_or_else(|| panic!("a {} line has {k}", self.kind))
    }

    fn hex(&self, k: &str) -> Vec<u8> {
        unhex(self.str(k))
    }
}

fn unhex(s: &str) -> Vec<u8> {
    if s == "0" {
        return Vec::new();
    }
    ct_hex::decode(s.as_bytes(), ct_hex::Alphabet::Either).expect("hex digits")
}

fn read(path: &Path) -> Vec<Line> {
    let text = std::fs::read_to_string(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    text.lines()
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
        .map(|l| {
            let mut words = l.split(' ');
            let kind = words.next().expect("a kind").to_owned();
            let fields = words
                .map(|w| {
                    let (k, v) = w.split_once('=').expect("key=value");
                    (k.to_owned(), v.to_owned())
                })
                .collect();
            Line { kind, fields }
        })
        .collect()
}

fn verdict<T>(r: &Result<T, Error>) -> String {
    match r {
        Ok(_) => "ok".into(),
        Err(e) => e
            .alert()
            .map_or_else(|| format!("{e:?}"), |a| a.name().to_owned()),
    }
}

fn group_named(name: &str) -> NamedGroup {
    match name {
        "x25519" => NamedGroup::X25519,
        "secp256r1" => NamedGroup::Secp256r1,
        "secp384r1" => NamedGroup::Secp384r1,
        "X25519MLKEM768" => NamedGroup::X25519MlKem768,
        "SecP256r1MLKEM768" => NamedGroup::SecP256r1MlKem768,
        "SecP384r1MLKEM1024" => NamedGroup::SecP384r1MlKem1024,
        _ => panic!("unknown group {name}"),
    }
}

fn content_type(name: &str) -> ContentType {
    match name {
        "handshake" => ContentType::Handshake,
        "application_data" => ContentType::ApplicationData,
        "alert" => ContentType::Alert,
        "change_cipher_spec" => ContentType::ChangeCipherSpec,
        _ => panic!("unknown content type {name}"),
    }
}

fn traffic(key: &[u8], iv: &[u8]) -> TrafficKeys {
    let mut k = TrafficKeys {
        key: [0; MAX_KEY_LEN],
        key_len: key.len(),
        iv: [0; IV_LEN],
    };
    k.key[..key.len()].copy_from_slice(key);
    k.iv.copy_from_slice(iv);
    k
}

fn hkdf_label(len: usize, label: &[u8], context: &[u8]) -> Vec<u8> {
    let mut out = [0u8; MAX_HKDF_LABEL];
    let n = schedule::hkdf_label(len, label, context, &mut out).expect("an encodable label");
    out[..n].to_vec()
}

#[derive(Default)]
struct Sender {
    keys: Option<(Vec<u8>, Vec<u8>)>,
    seq: u64,
}

impl Sender {
    fn install(&mut self, key: &[u8], iv: &[u8]) {
        if self.keys.as_ref().is_some_and(|(k, i)| k == key && i == iv) {
            return;
        }
        self.keys = Some((key.to_vec(), iv.to_vec()));
        self.seq = 0;
    }

    fn install_secret(&mut self, suite: CipherSuite, secret: &Secret) {
        let k = schedule::traffic_keys(&P, suite, secret);
        self.install(&k.key[..k.key_len], &k.iv);
    }
}

fn check_record(suite: CipherSuite, sender: &mut Sender, l: &Line) {
    let ty = content_type(l.str("content"));
    let payload = l.hex("payload");
    let rec = l.hex("record");
    let header = Header::read(&rec);
    if rec[0] != ContentType::ApplicationData.code() {
        assert_eq!(
            record::check_plaintext_record(&header).expect("a valid plaintext record"),
            ty
        );
        assert_eq!(usize::from(header.len), rec.len() - HEADER_LEN);
        assert_eq!(rec[HEADER_LEN..], payload[..]);
        return;
    }
    let (key, iv) = sender.keys.clone().expect("a protected record has keys");
    let keys = traffic(&key, &iv);
    let mut buf = vec![0u8; HEADER_LEN + payload.len() + 1 + TAG_LEN];
    buf[HEADER_LEN..HEADER_LEN + payload.len()].copy_from_slice(&payload);
    let mut sealer = Protection::new(&P, suite, &keys)
        .expect("keys")
        .at_sequence(sender.seq);
    let n = sealer.seal(ty, &mut buf, payload.len(), 0).expect("seals");
    assert_eq!(
        buf[..n],
        rec[..],
        "sealed record at sequence {}",
        sender.seq
    );
    let mut opened = rec.clone();
    let mut reader = Protection::new(&P, suite, &keys)
        .expect("keys")
        .at_sequence(sender.seq);
    let (got, len) = reader.open(&mut opened).expect("opens");
    assert_eq!(got, ty);
    assert_eq!(opened[HEADER_LEN..HEADER_LEN + len], payload[..]);
    sender.seq += 1;
}

fn transcript_hash(alg: HashAlg, msgs: &[Vec<u8>]) -> Vec<u8> {
    let retry = msgs.len() >= 2 && transcript::is_hello_retry_request(&msgs[1][4..]);
    let (mut t, rest) = if retry {
        (
            transcript::after_retry(&P, alg, &msgs[0], &msgs[1]),
            &msgs[2..],
        )
    } else {
        (transcript::start(&P, alg, &msgs[0]), &msgs[1..])
    };
    for m in rest {
        t.update(m);
    }
    t.current().as_bytes().to_vec()
}

fn other(side: &str) -> &'static str {
    if side == "client" { "server" } else { "client" }
}

const TRANSCRIPT_LABELS: [&str; 8] = [
    "tls13_c_e_traffic",
    "tls13_e_exp_master",
    "tls13_c_hs_traffic",
    "tls13_s_hs_traffic",
    "tls13_c_ap_traffic",
    "tls13_s_ap_traffic",
    "tls13_exp_master",
    "tls13_res_master",
];

#[test]
fn rfc8448_traces() {
    let suite = CipherSuite::Aes128GcmSha256;
    let alg = suite.hash();
    let mut checked = 0;
    for name in [
        "sec3-simple-1rtt",
        "sec4-resumed-0rtt",
        "sec5-hello-retry-request",
        "sec6-client-authentication",
        "sec7-compatibility-mode",
    ] {
        let mut senders: BTreeMap<&str, Sender> = BTreeMap::new();
        let mut msgs: Vec<Vec<u8>> = Vec::new();
        for l in read(&vectors().join(format!("rfc8448/{name}.txt"))) {
            rfc8448_line(suite, alg, &l, &mut senders, &mut msgs);
            checked += 1;
        }
        println!("rfc8448 {name}: ok");
    }
    assert_eq!(checked, 187, "every step of the five traces was checked");
}

fn rfc8448_line(
    suite: CipherSuite,
    alg: HashAlg,
    l: &Line,
    senders: &mut BTreeMap<&'static str, Sender>,
    msgs: &mut Vec<Vec<u8>>,
) {
    match l.kind.as_str() {
        "keypair" => {
            let ecdh = group_named(l.str("group")).parts().ecdh;
            let key = EcdhKey::from_private(ecdh, &l.hex("private")).expect("key");
            let mut public = vec![0u8; ecdh.share_len()];
            key.public(&mut public).expect("public");
            assert_eq!(public, l.hex("public"));
        }
        "construct" => {
            let msg = l.hex("msg");
            if msg[0] != messages::handshake_type::NEW_SESSION_TICKET {
                msgs.push(msg);
            }
        }
        "extract" => {
            let secret = schedule::extract(&P, alg, &l.hex("salt"), &l.hex("ikm"));
            let label = l.str("label");
            assert_eq!(secret.as_bytes(), &l.hex("secret")[..], "extract {label}");
        }
        "derive" | "resumption" => rfc8448_derive(alg, l, msgs),
        "keys" => rfc8448_keys(suite, l, senders),
        "finished" | "binder" => rfc8448_finished(alg, l, msgs),
        "record" => {
            let side = if l.str("side") == "client" {
                "client"
            } else {
                "server"
            };
            let payload = l.hex("payload");
            let ch = messages::handshake_type::CLIENT_HELLO;
            if l.str("content") == "handshake"
                && payload[0] == ch
                && let Some(last) = msgs.iter_mut().rev().find(|m| m[0] == ch)
            {
                *last = payload;
            }
            check_record(suite, senders.entry(side).or_default(), l);
        }
        kind => panic!("an unread RFC 8448 line kind {kind}"),
    }
}

fn rfc8448_derive(alg: HashAlg, l: &Line, msgs: &[Vec<u8>]) {
    let label = l.opt("label").unwrap_or("tls13_resumption");
    let text = label
        .strip_prefix("tls13_")
        .expect("a TLS 1.3 label")
        .replace('_', " ");
    let expanded = l.hex("expanded");
    let hash = l.hex("hash");
    assert_eq!(
        hkdf_label(expanded.len(), text.as_bytes(), &hash),
        l.hex("info")
    );
    let mut out = vec![0u8; expanded.len()];
    schedule::expand(&P, alg, &l.hex("prk"), &l.hex("info"), &mut out);
    assert_eq!(out, expanded, "{label}");
    if TRANSCRIPT_LABELS.contains(&label) {
        assert_eq!(transcript_hash(alg, msgs), hash, "{label}'s transcript");
    }
}

fn rfc8448_keys(suite: CipherSuite, l: &Line, senders: &mut BTreeMap<&'static str, Sender>) {
    let prk = Secret::from_slice(&l.hex("prk"));
    let keys = schedule::traffic_keys(&P, suite, &prk);
    assert_eq!(keys.key[..keys.key_len], l.hex("key")[..]);
    assert_eq!(keys.iv[..], l.hex("iv")[..]);
    assert_eq!(hkdf_label(keys.key_len, b"key", &[]), l.hex("key_info"));
    assert_eq!(hkdf_label(IV_LEN, b"iv", &[]), l.hex("iv_info"));
    let side = l.str("side");
    let writer = if l.str("direction") == "write" {
        side
    } else {
        other(side)
    };
    let writer = if writer == "client" {
        "client"
    } else {
        "server"
    };
    senders
        .entry(writer)
        .or_default()
        .install(&l.hex("key"), &l.hex("iv"));
}

fn rfc8448_finished(alg: HashAlg, l: &Line, msgs: &[Vec<u8>]) {
    let prk = Secret::from_slice(&l.hex("prk"));
    let finished_key = schedule::finished_key(&P, alg, &prk);
    assert_eq!(finished_key.as_bytes(), &l.hex("expanded")[..]);
    let hash = match l.opt("binder_hash") {
        Some(h) => unhex(h),
        None => transcript_hash(alg, msgs),
    };
    let verify_data = schedule::verify_data_from_hash(&P, alg, &prk, &hash);
    assert_eq!(
        verify_data.as_bytes(),
        &l.hex("finished")[..],
        "{} verify_data",
        l.kind
    );
}

struct Keypair {
    side: String,
    group: NamedGroup,
    private: Vec<u8>,
    seed: Option<Vec<u8>>,
    public: Vec<u8>,
}

fn kem_key(params: MlKem, seed: &[u8]) -> KemKey {
    let seed: &[u8; 64] = seed.try_into().expect("a 64-octet seed");
    match params {
        MlKem::MlKem768 => {
            let dk = ml_kem::mlkem768::DecapsulationKey::from_seed(seed);
            KemKey::from_bytes(params, &dk.to_bytes()).expect("dk")
        }
        MlKem::MlKem1024 => {
            let dk = ml_kem::mlkem1024::DecapsulationKey::from_seed(seed);
            KemKey::from_bytes(params, &dk.to_bytes()).expect("dk")
        }
    }
}

fn kem_public(params: MlKem, seed: &[u8]) -> Vec<u8> {
    let seed: &[u8; 64] = seed.try_into().expect("a 64-octet seed");
    match params {
        MlKem::MlKem768 => ml_kem::mlkem768::DecapsulationKey::from_seed(seed)
            .encapsulation_key()
            .as_bytes()
            .to_vec(),
        MlKem::MlKem1024 => ml_kem::mlkem1024::DecapsulationKey::from_seed(seed)
            .encapsulation_key()
            .as_bytes()
            .to_vec(),
    }
}

fn share(group: NamedGroup, private: &[u8], seed: Option<&[u8]>) -> KeyShare<Prov> {
    let parts = group.parts();
    let ecdh = EcdhKey::from_private(parts.ecdh, private).expect("ECDH key");
    let kem = parts
        .mlkem
        .map(|m| kem_key(m, seed.expect("a hybrid has a seed")));
    KeyShare::from_parts(group, ecdh, kem)
}

fn check_client_keypair(k: &Keypair) {
    assert_eq!(
        k.public.len(),
        k.group.client_share_len(),
        "{:?}'s client share length",
        k.group
    );
    let parts = k.group.parts();
    let e = EcdhKey::from_private(parts.ecdh, &k.private).expect("ECDH key");
    let mut ecdh = vec![0u8; parts.ecdh.share_len()];
    e.public(&mut ecdh).expect("public");
    let Some(m) = parts.mlkem else {
        assert_eq!(ecdh, k.public);
        return;
    };
    let ek = kem_public(m, k.seed.as_deref().expect("seed"));
    let mut out = vec![0u8; k.group.client_share_len()];
    let n = group::compose_parts(parts.mlkem_first, &ecdh, &ek, &mut out);
    assert_eq!(out[..n], k.public[..], "{:?}'s client share", k.group);
}

struct Replay {
    lines: Vec<Line>,
    keypairs: Vec<Keypair>,
    secrets: BTreeMap<String, Vec<u8>>,
    suite: Option<CipherSuite>,
    msgs: Vec<Vec<u8>>,
    client: Sender,
    server: Sender,
    client_secret: Option<Secret>,
    server_secret: Option<Secret>,
    handshake: Option<Secret>,
    master: Option<Secret>,
    exporter: Option<Secret>,
    app_hash: Vec<u8>,
    ticket_nonce: Option<Vec<u8>>,
    resumption: Option<Vec<u8>>,
    records: usize,
}

impl Replay {
    fn new(path: &Path) -> Self {
        let lines = read(path);
        let keypairs = lines
            .iter()
            .filter(|l| l.kind == "keypair")
            .map(|l| Keypair {
                side: l.str("side").to_owned(),
                group: group_named(l.str("group")),
                private: l.hex("private"),
                seed: l.opt("seed").map(unhex),
                public: l.hex("public"),
            })
            .collect();
        let secrets = lines
            .iter()
            .filter(|l| l.kind == "secret")
            .map(|l| (l.str("label").to_owned(), l.hex("value")))
            .collect();
        Self {
            lines,
            keypairs,
            secrets,
            suite: None,
            msgs: Vec::new(),
            client: Sender::default(),
            server: Sender::default(),
            client_secret: None,
            server_secret: None,
            handshake: None,
            master: None,
            exporter: None,
            app_hash: Vec::new(),
            ticket_nonce: None,
            resumption: None,
            records: 0,
        }
    }

    fn expect_secret(&self, label: &str, s: &Secret) {
        assert_eq!(s.as_bytes(), &self.secrets[label][..], "{label}");
    }

    fn client_keypair(&self, g: NamedGroup) -> &Keypair {
        self.keypairs
            .iter()
            .rev()
            .find(|k| k.side == "client" && k.group == g)
            .expect("the client's key pair for the group")
    }

    fn server_hello(&mut self, msg: &[u8], psk: Option<&[u8]>) {
        let sh = messages::decode_server_hello(&msg[4..]).expect("a ServerHello");
        let suite = CipherSuite::from_code(sh.cipher_suite).expect("a TLS 1.3 suite");
        self.suite = Some(suite);
        let alg = suite.hash();
        let mut ks = Reader::new(sh.extensions.find(0x33).expect("key_share"));
        let group = NamedGroup::from_code(ks.u16().expect("group")).expect("a known group");
        let server_share = ks.vector(2, 1, 0xffff).expect("share");
        let pair = self.client_keypair(group);
        let mut shared = [0u8; MAX_SHARED_SECRET];
        let shared_len = share(group, &pair.private, pair.seed.as_deref())
            .agree(server_share, &mut shared)
            .expect("the client agrees");
        assert_eq!(
            shared_len,
            group.shared_secret_len(),
            "{group:?}'s shared secret length"
        );
        let early = schedule::early_secret(&P, alg, psk);
        if self.secrets.contains_key("CLIENT_EARLY_TRAFFIC_SECRET") {
            let h = transcript_hash(alg, &self.msgs[..1]);
            let early_traffic =
                schedule::derive_secret_from_hash(&P, alg, &early, b"c e traffic", &h);
            self.expect_secret("CLIENT_EARLY_TRAFFIC_SECRET", &early_traffic);
        }
        let hs = schedule::handshake_secret(&P, alg, &early, &shared[..shared_len]);
        let h = transcript_hash(alg, &self.msgs);
        let client_hs = schedule::derive_secret_from_hash(&P, alg, &hs, b"c hs traffic", &h);
        let server_hs = schedule::derive_secret_from_hash(&P, alg, &hs, b"s hs traffic", &h);
        self.expect_secret("CLIENT_HANDSHAKE_TRAFFIC_SECRET", &client_hs);
        self.expect_secret("SERVER_HANDSHAKE_TRAFFIC_SECRET", &server_hs);
        self.client.install_secret(suite, &client_hs);
        self.server.install_secret(suite, &server_hs);
        self.client_secret = Some(client_hs);
        self.server_secret = Some(server_hs);
        self.handshake = Some(hs);
    }

    fn finished(&mut self, client: bool, msg: &[u8]) {
        let suite = self.suite.expect("after the ServerHello");
        let alg = suite.hash();
        let base = if client {
            &self.client_secret
        } else {
            &self.server_secret
        };
        let base = base.as_ref().expect("handshake secrets");
        let fin = messages::decode_finished(&msg[4..], alg.len()).expect("Finished");
        let h = transcript_hash(alg, &self.msgs);
        let v = schedule::verify_data_from_hash(&P, alg, base, &h);
        assert!(schedule::ct_equal(v.as_bytes(), fin), "verify_data");
        self.msgs.push(msg.to_vec());
        let h = transcript_hash(alg, &self.msgs);
        if client {
            let master = self.master.as_ref().expect("the server finished first");
            let r = schedule::derive_secret_from_hash(&P, alg, master, b"res master", &h);
            self.resumption = Some(r.as_bytes().to_vec());
            let a =
                schedule::derive_secret_from_hash(&P, alg, master, b"c ap traffic", &self.app_hash);
            self.expect_secret("CLIENT_TRAFFIC_SECRET_0", &a);
            self.client.install_secret(suite, &a);
            self.client_secret = Some(a);
            return;
        }
        let hs = self.handshake.as_ref().expect("handshake secret");
        let master = schedule::master_secret(&P, alg, hs);
        let s = schedule::derive_secret_from_hash(&P, alg, &master, b"s ap traffic", &h);
        let e = schedule::derive_secret_from_hash(&P, alg, &master, b"exp master", &h);
        self.expect_secret("SERVER_TRAFFIC_SECRET_0", &s);
        self.expect_secret("EXPORTER_SECRET", &e);
        self.app_hash = h;
        self.server.install_secret(suite, &s);
        self.server_secret = Some(s);
        self.exporter = Some(e);
        self.master = Some(master);
    }

    fn key_update(&mut self, client: bool) {
        let suite = self.suite.expect("connected");
        let (secret, sender) = if client {
            (&mut self.client_secret, &mut self.client)
        } else {
            (&mut self.server_secret, &mut self.server)
        };
        let next = schedule::next_application_traffic_secret(
            &P,
            suite.hash(),
            secret.as_ref().expect("an application secret"),
        );
        sender.install_secret(suite, &next);
        *secret = Some(next);
    }

    fn record(&mut self, l: &Line, psk: Option<&[u8]>) {
        let client = l.str("side") == "client";
        let suite = self.suite.unwrap_or(CipherSuite::Aes128GcmSha256);
        check_record(
            suite,
            if client {
                &mut self.client
            } else {
                &mut self.server
            },
            l,
        );
        self.records += 1;
        if l.str("content") != "handshake" {
            return;
        }
        let payload = l.hex("payload");
        let mut at = 0;
        let mut key_update = false;
        while at < payload.len() {
            let len = usize::from(payload[at + 1]) << 16
                | usize::from(payload[at + 2]) << 8
                | usize::from(payload[at + 3]);
            let msg = &payload[at..at + 4 + len];
            at += 4 + len;
            match msg[0] {
                messages::handshake_type::SERVER_HELLO
                    if !transcript::is_hello_retry_request(&msg[4..]) =>
                {
                    self.msgs.push(msg.to_vec());
                    self.server_hello(msg, psk);
                }
                messages::handshake_type::FINISHED => self.finished(client, msg),
                messages::handshake_type::NEW_SESSION_TICKET => {
                    let nonce_len = usize::from(msg[12]);
                    self.ticket_nonce
                        .get_or_insert_with(|| msg[13..13 + nonce_len].to_vec());
                }
                messages::handshake_type::KEY_UPDATE => {
                    messages::decode_key_update(&msg[4..]).expect("a KeyUpdate");
                    key_update = true;
                }
                _ => self.msgs.push(msg.to_vec()),
            }
        }
        if key_update {
            self.key_update(client);
        }
    }

    fn psk(&self) -> Vec<u8> {
        let alg = self.suite.expect("connected").hash();
        let mut out = vec![0u8; alg.len()];
        schedule::expand_label(
            &P,
            alg,
            self.resumption.as_ref().expect("the client finished"),
            b"resumption",
            self.ticket_nonce.as_ref().expect("a ticket"),
            &mut out,
        )
        .expect("label");
        out
    }

    fn after(&self, l: &Line) {
        let suite = self.suite.expect("connected");
        match l.kind.as_str() {
            "exporter" => {
                let mut out = vec![0u8; l.str("length").parse().expect("length")];
                let context = l.opt("context").map(unhex).unwrap_or_default();
                schedule::exporter(
                    &P,
                    suite.hash(),
                    self.exporter.as_ref().expect("exporter secret"),
                    &l.hex("label"),
                    &context,
                    &mut out,
                )
                .expect("label");
                assert_eq!(out, l.hex("output"));
            }
            "traffic" => {
                let client_writes = (l.str("side") == "client") == (l.str("direction") == "write");
                let secret = if client_writes {
                    &self.client_secret
                } else {
                    &self.server_secret
                };
                let k = schedule::traffic_keys(&P, suite, secret.as_ref().expect("secrets"));
                assert_eq!(k.key[..k.key_len], l.hex("key")[..]);
                assert_eq!(k.iv[..], l.hex("iv")[..]);
            }
            "rejection" => {
                let g = group_named(l.str("group"));
                let k = self.client_keypair(g);
                let m = g.parts().mlkem.expect("a hybrid");
                let mut out = [0u8; 32];
                kem_key(m, k.seed.as_deref().expect("seed"))
                    .decapsulate(&l.hex("ciphertext"), &mut out)
                    .expect("decapsulates");
                assert_eq!(out[..], l.hex("shared")[..]);
            }
            _ => {}
        }
    }
}

fn replay(path: &Path, psk: Option<&[u8]>) -> Option<Vec<u8>> {
    let mut r = Replay::new(path);
    for k in r.keypairs.iter().filter(|k| k.side == "client") {
        check_client_keypair(k);
    }
    let lines = std::mem::take(&mut r.lines);
    for l in &lines {
        match l.kind.as_str() {
            "record" => {
                let first = l.str("side") == "client" && r.msgs.is_empty();
                let hrr = l.str("side") == "server"
                    && r.suite.is_none()
                    && l.str("content") == "handshake";
                let client_hello_after_retry = l.str("side") == "client"
                    && r.suite.is_none()
                    && l.str("content") == "handshake";
                if first
                    || (hrr && transcript::is_hello_retry_request(&l.hex("payload")[4..]))
                    || client_hello_after_retry
                {
                    check_record(CipherSuite::Aes128GcmSha256, &mut Sender::default(), l);
                    r.msgs.push(l.hex("payload"));
                } else {
                    r.record(l, psk);
                }
            }
            "exporter" | "traffic" | "rejection" => r.after(l),
            "keypair" | "secret" => {}
            k => panic!("an unread generated line kind {k}"),
        }
    }
    assert!(r.records > 10, "the trace's records were replayed");
    r.ticket_nonce.as_ref().map(|_| r.psk())
}

#[test]
fn generated_traces() {
    let dir = vectors().join("generated");
    let mut names: Vec<String> = std::fs::read_dir(&dir)
        .expect("generated vectors")
        .map(|e| e.expect("entry").file_name().into_string().expect("utf-8"))
        .filter(|n| {
            let txt = Path::new(n)
                .extension()
                .is_some_and(|e| e.eq_ignore_ascii_case("txt"));
            txt && !n.ends_with("-resumed.txt")
        })
        .collect();
    names.sort();
    let mut count = 0;
    for n in &names {
        let psk = replay(&dir.join(n), None);
        count += 1;
        let resumed = dir.join(n.replace(".txt", "-resumed.txt"));
        if resumed.exists() {
            replay(&resumed, Some(&psk.expect("a ticket to resume")));
            count += 1;
        }
        println!("generated {n}: ok");
    }
    assert_eq!(count, 24, "every generated trace was replayed");
}

#[derive(Default)]
struct OfferData {
    session_id: Vec<u8>,
    suites: Vec<u16>,
    versions: Vec<u16>,
    groups: Vec<u16>,
    share_groups: Vec<u16>,
    psk_count: usize,
    psk_modes: Vec<u8>,
    extensions: Vec<u16>,
}

fn u16s(b: &[u8]) -> Vec<u16> {
    b.chunks(2)
        .map(|c| u16::from_be_bytes([c[0], c[1]]))
        .collect()
}

impl OfferData {
    fn decode(ch: &[u8]) -> Self {
        let mut offer = Self::default();
        let mut r = Reader::new(&ch[4..]);
        r.take(34).expect("version and random");
        offer.session_id = r.vector(1, 0, 32).expect("session id").to_vec();
        offer.suites = u16s(r.vector(2, 2, 0xfffe).expect("suites"));
        r.vector(1, 1, 255).expect("compression");
        let mut exts = Reader::new(r.vector(2, 8, 0xffff).expect("extensions"));
        while !exts.is_empty() {
            let t = exts.u16().expect("type");
            let mut d = Reader::new(exts.vector(2, 0, 0xffff).expect("data"));
            offer.extensions.push(t);
            match t {
                0x2b => offer.versions = u16s(d.vector(1, 2, 254).expect("versions")),
                0x0a => offer.groups = u16s(d.vector(2, 2, 0xffff).expect("groups")),
                0x2d => offer.psk_modes = d.vector(1, 1, 255).expect("modes").to_vec(),
                0x33 => {
                    let mut l = Reader::new(d.vector(2, 0, 0xffff).expect("shares"));
                    while !l.is_empty() {
                        offer.share_groups.push(l.u16().expect("group"));
                        l.vector(2, 1, 0xffff).expect("share");
                    }
                }
                0x29 => {
                    let mut ids = Reader::new(d.vector(2, 7, 0xffff).expect("identities"));
                    while !ids.is_empty() {
                        ids.vector(2, 1, 0xffff).expect("identity");
                        ids.uint(4).expect("age");
                        offer.psk_count += 1;
                    }
                }
                _ => {}
            }
        }
        offer
    }

    fn with<R>(&self, f: impl FnOnce(&Offer<'_>) -> R) -> R {
        f(&Offer {
            session_id: &self.session_id,
            cipher_suites: &self.suites,
            versions: &self.versions,
            groups: &self.groups,
            key_share_groups: &self.share_groups,
            psk_count: self.psk_count,
            psk_modes: &self.psk_modes,
            extensions: &self.extensions,
        })
    }
}

fn framed(msg: &[u8]) -> Result<&[u8], Error> {
    let mut r = Reader::new(msg);
    r.u8()?;
    let body = r.vector(3, 0, messages::MAX_HANDSHAKE_MESSAGE)?;
    r.finish()?;
    Ok(body)
}

fn decode(t: u8, msg: &[u8]) -> Result<(), Error> {
    use messages::handshake_type as ht;
    let body = framed(msg)?;
    match t {
        ht::SERVER_HELLO => messages::decode_server_hello(body).map(|_| ()),
        ht::ENCRYPTED_EXTENSIONS => messages::decode_encrypted_extensions(body).map(|_| ()),
        ht::CERTIFICATE_REQUEST => messages::decode_certificate_request(body).map(|_| ()),
        ht::CERTIFICATE => messages::decode_certificate(body, &[]).map(|_| ()),
        ht::CERTIFICATE_VERIFY => messages::decode_certificate_verify(body).map(|_| ()),
        ht::FINISHED => messages::decode_finished(body, HashAlg::Sha256.len()).map(|_| ()),
        ht::KEY_UPDATE => messages::decode_key_update(body).map(|_| ()),
        _ => panic!("no client decoder for type {t}"),
    }
}

fn server_flight(l: &Line) -> Result<(), Error> {
    let offer = OfferData::decode(&l.hex("client_hello"));
    match l.kind.as_str() {
        "server-hello" => {
            let m = l.hex("server_hello");
            let sh = messages::decode_server_hello(framed(&m)?)?;
            offer.with(|o| checks::check_server_hello(o, None, &sh).map(|_| ()))
        }
        "hello-retry-request" => {
            let m = l.hex("hrr");
            let hrr = messages::decode_server_hello(framed(&m)?)?;
            offer.with(|o| checks::check_hello_retry_request(o, &hrr).map(|_| ()))
        }
        _ => {
            let m = l.hex("ee");
            let ee = messages::decode_encrypted_extensions(framed(&m)?)?;
            let psk = l.opt("selected_psk").map(|v| v.parse().expect("an index"));
            offer.with(|o| checks::check_encrypted_extensions(o, psk, ee).map(|_| ()))
        }
    }
}

fn plaintext(rec: &[u8]) -> Result<(), Error> {
    if rec.len() < HEADER_LEN {
        return Err(decode_error());
    }
    let h = Header::read(rec);
    record::check_plaintext_record(&h)?;
    if usize::from(h.len) != rec.len() - HEADER_LEN {
        return Err(decode_error());
    }
    Ok(())
}

fn decode_error() -> Error {
    Error::Local(AlertDescription::DecodeError, Reason::Decode)
}

fn suite_of(l: &Line) -> CipherSuite {
    CipherSuite::from_code(l.str("suite").parse().expect("a suite code")).expect("a suite")
}

fn protection(l: &Line, seq: u64) -> Protection<<Prov as tls_client::Provider>::RecordKey> {
    let keys = traffic(&l.hex("key"), &l.hex("iv"));
    Protection::new(&P, suite_of(l), &keys)
        .expect("keys")
        .at_sequence(seq)
}

fn content_type_code(code: &str) -> ContentType {
    match code {
        "20" => ContentType::ChangeCipherSpec,
        "21" => ContentType::Alert,
        "22" => ContentType::Handshake,
        "23" => ContentType::ApplicationData,
        _ => panic!("type {code}"),
    }
}

fn protect(l: &Line) -> String {
    let content = l.opt("content").map(unhex).unwrap_or_default();
    let padding: usize = l.str("padding").parse().expect("padding");
    let ty = content_type_code(l.str("type"));
    let (seq, after_last) = match l.str("seq").parse::<u64>() {
        Ok(s) => (s, false),
        Err(_) => (record::MAX_SEQUENCE, true),
    };
    let mut sealer = protection(l, seq);
    let mut buf = vec![0u8; HEADER_LEN + content.len() + 1 + padding + TAG_LEN];
    if after_last {
        sealer
            .seal(ty, &mut buf, 0, 0)
            .expect("the last record seals");
    }
    buf[HEADER_LEN..HEADER_LEN + content.len()].copy_from_slice(&content);
    match sealer.seal(ty, &mut buf, content.len(), padding) {
        Err(_) => "refused".into(),
        Ok(n) => {
            let mut opener = protection(l, seq);
            let (got, len) = opener.open(&mut buf[..n]).expect("opens");
            assert_eq!(
                (got, &buf[HEADER_LEN..HEADER_LEN + len]),
                (ty, &content[..])
            );
            "ok".into()
        }
    }
}

fn deprotect(l: &Line) -> String {
    let mut rec = l.hex("record");
    let (mut r, after_last) = match l.str("seq").parse::<u64>() {
        Ok(s) => (protection(l, s), false),
        Err(_) => (protection(l, record::MAX_SEQUENCE), true),
    };
    if after_last {
        let mut last = vec![0u8; HEADER_LEN + 1 + TAG_LEN];
        protection(l, record::MAX_SEQUENCE)
            .seal(ContentType::ApplicationData, &mut last, 0, 0)
            .expect("the last record seals");
        r.open(&mut last).expect("the last record opens");
    }
    let out = r.open(&mut rec);
    if let Ok((t, len)) = out {
        assert_eq!(t, content_type_code(l.str("type")));
        let content = l.opt("content").map(unhex).unwrap_or_default();
        assert_eq!(rec[HEADER_LEN..HEADER_LEN + len], content[..]);
    }
    verdict(&out)
}

fn key_share(l: &Line) -> String {
    let g = group_named(l.str("group"));
    let peer = l.hex(if l.kind == "ecdhe" {
        "peer"
    } else {
        "server_share"
    });
    let s = share(g, &l.hex("private"), l.opt("seed").map(unhex).as_deref());
    let mut out = [0u8; MAX_SHARED_SECRET];
    let r = s.agree(&peer, &mut out);
    if let (Ok(n), Some(shared)) = (&r, l.opt("shared")) {
        assert_eq!(out[..*n], unhex(shared)[..]);
    }
    verdict(&r)
}

fn inner(l: &Line) -> String {
    let pt = l.hex("plaintext");
    let r = record::parse_inner_plaintext(&pt);
    if let Ok((t, len)) = r {
        assert_eq!(t, content_type_code(l.str("type")));
        assert_eq!(
            pt[..len],
            l.opt("content").map(unhex).unwrap_or_default()[..]
        );
    }
    verdict(&r)
}

fn exporter(l: &Line) -> String {
    let mut out = vec![0u8; l.str("length").parse().expect("length")];
    let r = schedule::exporter(
        &P,
        suite_of(l).hash(),
        &Secret::from_slice(&l.hex("secret")),
        &l.hex("label"),
        &l.hex("context"),
        &mut out,
    );
    if r.is_err() {
        return "refused".into();
    }
    assert_eq!(out, l.hex("output"));
    "ok".into()
}

#[test]
fn refusals() {
    let mut counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut skipped: BTreeMap<String, usize> = BTreeMap::new();
    let mut wrong: Vec<String> = Vec::new();
    for file in [
        "codec",
        "key-schedule",
        "key-share",
        "record",
        "server-hello",
        "state-machine",
    ] {
        for l in read(&vectors().join(format!("refusals/{file}.txt"))) {
            let got = match l.kind.as_str() {
                "decode" if matches!(l.str("type"), "1" | "4") => None,
                "decode" => Some(verdict(&decode(
                    l.str("type").parse().expect("type"),
                    &l.hex("msg"),
                ))),
                "server-hello" | "hello-retry-request" | "encrypted-extensions" => {
                    Some(verdict(&server_flight(&l)))
                }
                "plaintext" => Some(verdict(&plaintext(&l.hex("record")))),
                "inner" => Some(inner(&l)),
                "protect" => Some(protect(&l)),
                "deprotect" => Some(deprotect(&l)),
                "ecdhe" | "client-kex" => Some(key_share(&l)),
                "exporter" => Some(exporter(&l)),
                "server-kex" | "transition" | "post-handshake" | "update-client" => None,
                k => panic!("an unread refusal line kind {k}"),
            };
            match got {
                Some(v) => {
                    if v != l.str("expect") {
                        wrong.push(format!("{file} {} got {v}: {:?}", l.kind, l.fields));
                    }
                    *counts.entry(l.kind.clone()).or_default() += 1;
                }
                None => *skipped.entry(l.kind.clone()).or_default() += 1,
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    let mut c: Vec<_> = counts.iter().collect();
    c.sort();
    let mut s: Vec<_> = skipped.iter().collect();
    s.sort();
    println!("refusals checked: {c:?}");
    println!("refusals not applicable to a client: {s:?}");
    assert!(
        counts.values().sum::<usize>() > 80,
        "the refusal vectors were read"
    );
}
