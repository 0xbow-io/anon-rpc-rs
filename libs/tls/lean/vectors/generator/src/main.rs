#![expect(
    clippy::disallowed_types,
    reason = "rustls calls the key log and the random source through shared references, so the generator keeps their state in a Mutex or an atomic"
)]

mod arti;
mod cert;
mod kx;
mod rand;
mod tls12;

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::io::{Read, Write};
use std::net::{TcpListener, TcpStream};
use std::process::{Command, Stdio};
use std::sync::{Arc, Mutex};
use std::time::Duration;

use ring::{aead, hkdf};
use rustls::client::danger::ServerCertVerifier;
use rustls::crypto::{CryptoProvider, SupportedKxGroup};
use rustls::pki_types::{ServerName, UnixTime};
use rustls::time_provider::TimeProvider;
use rustls::{
    ClientConfig, ClientConnection, Connection, ConnectionTrafficSecrets, KeyLog, ServerConfig,
    ServerConnection, SupportedCipherSuite,
};

use kx::Group;

static DETERMINISTIC: rand::Deterministic = rand::Deterministic;

#[derive(Debug)]
struct FixedTime;

impl TimeProvider for FixedTime {
    fn current_time(&self) -> Option<UnixTime> {
        Some(UnixTime::since_unix_epoch(Duration::from_secs(
            1_800_000_000,
        )))
    }
}

#[derive(Debug, Default)]
struct Secrets(Mutex<BTreeMap<String, Vec<u8>>>);

impl KeyLog for Secrets {
    fn log(&self, label: &str, _client_random: &[u8], secret: &[u8]) {
        let mut m = self.0.lock().expect("key log lock");
        if let Some(old) = m.get(label) {
            assert_eq!(old, secret, "the endpoints disagree on {label}");
        }
        m.insert(label.to_string(), secret.to_vec());
    }
}

impl Secrets {
    fn get(&self, label: &str) -> Option<Vec<u8>> {
        self.0.lock().expect("key log lock").get(label).cloned()
    }

    fn clear(&self) {
        self.0.lock().expect("key log lock").clear();
    }

    fn all(&self) -> Vec<(String, Vec<u8>)> {
        self.0
            .lock()
            .expect("key log lock")
            .iter()
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect()
    }
}

#[derive(Clone, Copy)]
struct Suite {
    name: &'static str,
    openssl: &'static str,
    rustls: SupportedCipherSuite,
    aead: &'static aead::Algorithm,
    hkdf: hkdf::Algorithm,
    hash_len: usize,
}

fn suites() -> [Suite; 3] {
    use rustls::crypto::ring::cipher_suite as cs;
    [
        Suite {
            name: "aes128gcm",
            openssl: "TLS_AES_128_GCM_SHA256",
            rustls: cs::TLS13_AES_128_GCM_SHA256,
            aead: &aead::AES_128_GCM,
            hkdf: hkdf::HKDF_SHA256,
            hash_len: 32,
        },
        Suite {
            name: "aes256gcm",
            openssl: "TLS_AES_256_GCM_SHA384",
            rustls: cs::TLS13_AES_256_GCM_SHA384,
            aead: &aead::AES_256_GCM,
            hkdf: hkdf::HKDF_SHA384,
            hash_len: 48,
        },
        Suite {
            name: "chacha20poly1305",
            openssl: "TLS_CHACHA20_POLY1305_SHA256",
            rustls: cs::TLS13_CHACHA20_POLY1305_SHA256,
            aead: &aead::CHACHA20_POLY1305,
            hkdf: hkdf::HKDF_SHA256,
            hash_len: 32,
        },
    ]
}

fn provider(groups: &[&'static Group], suite: Suite) -> Arc<CryptoProvider> {
    Arc::new(CryptoProvider {
        cipher_suites: vec![suite.rustls],
        kx_groups: groups
            .iter()
            .map(|g| *g as &'static dyn SupportedKxGroup)
            .collect(),
        secure_random: &DETERMINISTIC,
        ..rustls::crypto::ring::default_provider()
    })
}

fn configs(
    id: &cert::Identity,
    client_groups: &[&'static Group],
    server_groups: &[&'static Group],
    suite: Suite,
    secrets: Arc<Secrets>,
) -> (Arc<ClientConfig>, Arc<ServerConfig>) {
    let verifier: Arc<dyn ServerCertVerifier> = Arc::new(cert::Verifier {
        cert: id.cert.clone(),
        public_key: id.public_key().to_vec(),
    });
    let mut c =
        ClientConfig::builder_with_details(provider(client_groups, suite), Arc::new(FixedTime))
            .with_protocol_versions(&[&rustls::version::TLS13])
            .expect("TLS 1.3")
            .dangerous()
            .with_custom_certificate_verifier(verifier)
            .with_no_client_auth();
    c.alpn_protocols = vec![b"h2".to_vec(), b"http/1.1".to_vec()];
    c.key_log = secrets.clone();
    c.enable_secret_extraction = true;
    let mut s =
        ServerConfig::builder_with_details(provider(server_groups, suite), Arc::new(FixedTime))
            .with_protocol_versions(&[&rustls::version::TLS13])
            .expect("TLS 1.3")
            .with_no_client_auth()
            .with_cert_resolver(Arc::new(cert::Resolver(id.certified_key())));
    s.alpn_protocols = vec![b"http/1.1".to_vec()];
    s.key_log = secrets;
    s.enable_secret_extraction = true;
    s.send_tls13_tickets = 1;
    (Arc::new(c), Arc::new(s))
}

fn hex(b: &[u8]) -> String {
    ct_hex::encode(b, ct_hex::Case::Lower)
}

fn expand_label(alg: hkdf::Algorithm, secret: &[u8], label: &str, len: usize) -> Vec<u8> {
    struct Len(usize);
    impl hkdf::KeyType for Len {
        fn len(&self) -> usize {
            self.0
        }
    }
    let full = format!("tls13 {label}");
    let mut info = (len as u16).to_be_bytes().to_vec();
    info.push(full.len() as u8);
    info.extend(full.as_bytes());
    info.push(0);
    let prk = hkdf::Prk::new_less_safe(alg, secret);
    let mut out = vec![0u8; len];
    prk.expand(&[&info], Len(len))
        .expect("HKDF length")
        .fill(&mut out)
        .expect("HKDF fill");
    out
}

#[derive(Default)]
struct Direction {
    phase: usize,
    seq: u64,
}

struct Capture {
    suite: Suite,
    secrets: Arc<Secrets>,
    dirs: [Direction; 2],
    lines: Vec<String>,
}

const PHASE_TRIES: usize = 2;

impl Capture {
    fn new(suite: Suite, secrets: &Arc<Secrets>) -> Self {
        Capture {
            suite,
            secrets: secrets.clone(),
            dirs: Default::default(),
            lines: vec![],
        }
    }

    fn secret(&self, client: bool, phase: usize) -> Option<Vec<u8>> {
        let side = if client { "CLIENT" } else { "SERVER" };
        match phase {
            0 => self
                .secrets
                .get(&format!("{side}_HANDSHAKE_TRAFFIC_SECRET")),
            1 => self.secrets.get(&format!("{side}_TRAFFIC_SECRET_0")),
            n => {
                let prev = self.secret(client, n - 1)?;
                Some(expand_label(
                    self.suite.hkdf,
                    &prev,
                    "traffic upd",
                    self.suite.hash_len,
                ))
            }
        }
    }

    fn open(&self, client: bool, phase: usize, seq: u64, record: &[u8]) -> Option<Vec<u8>> {
        let secret = self.secret(client, phase)?;
        let key = expand_label(self.suite.hkdf, &secret, "key", self.suite.aead.key_len());
        let mut nonce = expand_label(self.suite.hkdf, &secret, "iv", 12);
        for (n, s) in nonce[4..].iter_mut().zip(seq.to_be_bytes()) {
            *n ^= s;
        }
        let key = aead::LessSafeKey::new(aead::UnboundKey::new(self.suite.aead, &key).ok()?);
        let mut buf = record[5..].to_vec();
        let nonce = aead::Nonce::try_assume_unique_for_key(&nonce).ok()?;
        let plain = key
            .open_in_place(nonce, aead::Aad::from(&record[..5]), &mut buf)
            .ok()?;
        Some(plain.to_vec())
    }

    fn records(&mut self, client: bool, mut bytes: &[u8]) {
        let side = if client { "client" } else { "server" };
        while !bytes.is_empty() {
            let len = u16::from_be_bytes([bytes[3], bytes[4]]) as usize;
            let (record, rest) = bytes.split_at(5 + len);
            bytes = rest;
            let (ty, payload) = if record[0] == 23 {
                let d = &self.dirs[client as usize];
                let (mut phase, mut seq) = (d.phase, d.seq);
                let mut inner = None;
                for _ in 0..PHASE_TRIES {
                    inner = self.open(client, phase, seq, record);
                    if inner.is_some() {
                        break;
                    }
                    phase += 1;
                    seq = 0;
                }
                let mut inner = inner.expect("no traffic secret opens the record");
                self.dirs[client as usize] = Direction {
                    phase,
                    seq: seq + 1,
                };
                while inner.last() == Some(&0) {
                    inner.pop();
                }
                let ty = inner.pop().expect("content type");
                (ty, inner)
            } else {
                (record[0], record[5..].to_vec())
            };
            let content = match ty {
                20 => "change_cipher_spec",
                21 => "alert",
                22 => "handshake",
                23 => "application_data",
                t => panic!("content type {t}"),
            };
            self.lines.push(format!(
                "record side={side} content={content} payload={} record={}",
                hex(&payload),
                hex(record)
            ));
        }
    }
}

fn drain(c: &mut Connection) -> Vec<u8> {
    let mut out = Vec::new();
    while c.wants_write() {
        c.write_tls(&mut out).expect("write to a Vec");
    }
    out
}

fn feed(c: &mut Connection, mut data: &[u8]) -> Result<(), rustls::Error> {
    while !data.is_empty() {
        c.read_tls(&mut data).expect("read from a slice");
        c.process_new_packets()?;
    }
    Ok(())
}

const MAX_FLIGHTS: usize = 16;

fn transfer(client: &mut Connection, server: &mut Connection, cap: &mut Capture) {
    for _ in 0..MAX_FLIGHTS {
        let c = drain(client);
        let s = drain(server);
        if c.is_empty() && s.is_empty() {
            return;
        }
        cap.records(true, &c);
        feed(server, &c).expect("server accepts the client's flight");
        cap.records(false, &s);
        feed(client, &s).expect("client accepts the server's flight");
    }
    panic!("no quiescence after {MAX_FLIGHTS} flights");
}

fn read_all(c: &mut Connection) -> Vec<u8> {
    let mut out = Vec::new();
    match c.reader().read_to_end(&mut out) {
        Ok(_) => {}
        Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {}
        Err(e) => panic!("read: {e}"),
    }
    out
}

fn traffic_line(side: &str, direction: &str, s: &ConnectionTrafficSecrets) -> String {
    let (key, iv) = match s {
        ConnectionTrafficSecrets::Aes128Gcm { key, iv }
        | ConnectionTrafficSecrets::Aes256Gcm { key, iv }
        | ConnectionTrafficSecrets::Chacha20Poly1305 { key, iv } => (key.as_ref(), iv.as_ref()),
        _ => panic!("unexpected suite"),
    };
    format!(
        "traffic side={side} direction={direction} key={} iv={}",
        hex(key),
        hex(iv)
    )
}

const EXPORTS: [(&[u8], Option<&[u8]>); 2] = [
    (b"EXPORTER-tls-vectors", Some(b"context")),
    (b"EXPORTER-tls-vectors-empty", None),
];

const KEY_UPDATES: usize = 2;

fn exchange(client: &mut Connection, server: &mut Connection, cap: &mut Capture, msg: &[u8]) {
    client.writer().write_all(msg).expect("client write");
    transfer(client, server, cap);
    assert_eq!(read_all(server), msg);
    server.writer().write_all(msg).expect("server write");
    transfer(client, server, cap);
    assert_eq!(read_all(client), msg);
}

fn connection(
    name: &str,
    header: &str,
    cc: &Arc<ClientConfig>,
    sc: &Arc<ServerConfig>,
    cap: &mut Capture,
) -> String {
    rand::reset(name);
    cap.secrets.clear();
    cap.dirs = Default::default();
    cap.lines.clear();
    let sni = ServerName::try_from("tls-vectors.test").expect("server name");
    let mut client = Connection::Client(ClientConnection::new(cc.clone(), sni).expect("client"));
    let mut server = Connection::Server(ServerConnection::new(sc.clone()).expect("server"));
    transfer(&mut client, &mut server, cap);
    assert!(
        !client.is_handshaking() && !server.is_handshaking(),
        "{name}: handshake incomplete"
    );
    exchange(&mut client, &mut server, cap, b"ping");
    let mut exports = Vec::new();
    for (label, context) in EXPORTS {
        let a = client
            .export_keying_material([0u8; 32], label, context)
            .expect("client exporter");
        let b = server
            .export_keying_material([0u8; 32], label, context)
            .expect("server exporter");
        assert_eq!(a, b, "{name}: exporters differ");
        let ctx = context
            .map(|c| format!(" context={}", hex(c)))
            .unwrap_or_default();
        exports.push(format!(
            "exporter label={}{ctx} length=32 output={}",
            hex(label),
            hex(&a)
        ));
    }
    for i in 0..KEY_UPDATES {
        client.refresh_traffic_keys().expect("key update");
        transfer(&mut client, &mut server, cap);
        exchange(
            &mut client,
            &mut server,
            cap,
            format!("after update {}", i + 1).as_bytes(),
        );
    }
    let mut out = String::from(header);
    let keys = rand::take_keys();
    let mut rejections = Vec::new();
    for k in keys.iter().filter(|k| !k.server) {
        let answer = keys.iter().find(|s| s.server && s.group == k.group);
        if let (Some(seed), Some(s)) = (&k.kem_secret, answer) {
            let (ct, ss) = kx::rejection(k.group, seed, &s.share).expect("hybrid decapsulation");
            rejections.push(format!(
                "rejection group={} ciphertext={} shared={}",
                k.group,
                hex(&ct),
                hex(&ss)
            ));
        }
    }
    for k in keys {
        let side = if k.server { "server" } else { "client" };
        let mut l = format!(
            "keypair side={side} group={} private={}",
            k.group,
            hex(&k.ec_private)
        );
        if let Some(s) = &k.kem_secret {
            let field = if k.server { "randomness" } else { "seed" };
            let _ = write!(l, " {field}={}", hex(s));
        }
        let _ = writeln!(l, " public={}", hex(&k.share));
        out.push_str(&l);
    }
    for l in &cap.lines {
        let _ = writeln!(out, "{l}");
    }
    for l in rejections {
        let _ = writeln!(out, "{l}");
    }
    for (label, secret) in cap.secrets.all() {
        let _ = writeln!(out, "secret label={label} value={}", hex(&secret));
    }
    for l in exports {
        let _ = writeln!(out, "{l}");
    }
    let (cs, ss) = match (client, server) {
        (Connection::Client(c), Connection::Server(s)) => (
            c.dangerous_extract_secrets().expect("client secrets"),
            s.dangerous_extract_secrets().expect("server secrets"),
        ),
        _ => unreachable!("the client and server connections"),
    };
    for (side, ex) in [("client", cs), ("server", ss)] {
        let _ = writeln!(out, "{}", traffic_line(side, "write", &ex.tx.1));
        let _ = writeln!(out, "{}", traffic_line(side, "read", &ex.rx.1));
    }
    out
}

const HYBRIDS: [&Group; 3] = [
    &kx::X25519MLKEM768,
    &kx::SECP256R1MLKEM768,
    &kx::SECP384R1MLKEM1024,
];

fn header(name: &str, what: &str) -> String {
    format!(
        "# {name}: {what}.\n\
         # Written by vectors/generator: rustls 0.23.46 with the ring provider and the generator's\n\
         # key exchange groups, with randomness from SHA-256 of the file name. To regenerate:\n\
         # cargo run --release --locked --offline --manifest-path vectors/generator/Cargo.toml -- write vectors/generated\n"
    )
}

fn write(dir: &std::path::Path) {
    let id = cert::Identity::new();
    let secrets = Arc::new(Secrets::default());
    let mut files: Vec<(String, String)> = Vec::new();
    let [aes128, aes256, chacha] = suites();
    for g in HYBRIDS {
        for suite in suites() {
            let (cc, sc) = configs(&id, &[g], &[g], suite, secrets.clone());
            let mut cap = Capture::new(suite, &secrets);
            let full = format!("{}-{}.txt", g.name, suite.name);
            let what = format!("a full handshake with {} and {}", g.name, suite.openssl);
            files.push((
                full.clone(),
                connection(&full, &header(&full, &what), &cc, &sc, &mut cap),
            ));
            let resumed = format!("{}-{}-resumed.txt", g.name, suite.name);
            let what = format!("resumes {full}'s ticket with psk_dhe_ke and {}", g.name);
            files.push((
                resumed.clone(),
                connection(&resumed, &header(&resumed, &what), &cc, &sc, &mut cap),
            ));
        }
        let (cc, sc) = configs(&id, &[&kx::X25519, g], &[g], aes128, secrets.clone());
        let mut cap = Capture::new(aes128, &secrets);
        let hrr = format!("{}-hello-retry-request.txt", g.name);
        let what = format!(
            "the server has no x25519, so a HelloRetryRequest selects {}",
            g.name
        );
        files.push((
            hrr.clone(),
            connection(&hrr, &header(&hrr, &what), &cc, &sc, &mut cap),
        ));
    }
    for (g, suite) in [
        (&kx::X25519, chacha),
        (&kx::SECP256R1, aes128),
        (&kx::SECP384R1, aes256),
    ] {
        let (cc, sc) = configs(&id, &[g], &[g], suite, secrets.clone());
        let mut cap = Capture::new(suite, &secrets);
        let full = format!("{}-{}.txt", g.name, suite.name);
        let what = format!("a full handshake with {} and {}", g.name, suite.openssl);
        files.push((
            full.clone(),
            connection(&full, &header(&full, &what), &cc, &sc, &mut cap),
        ));
    }
    std::fs::create_dir_all(dir).expect("output directory");
    for (name, text) in files {
        std::fs::write(dir.join(&name), text).expect("write trace");
        println!("{name}");
    }
}

const REPLY_LIMIT: usize = 4096;

const CONNECT_ATTEMPTS: usize = 100;

fn interop(openssl: &str, dir: &std::path::Path) {
    let id = cert::Identity::new();
    std::fs::create_dir_all(dir).expect("scratch directory");
    let (cert_path, key_path) = (dir.join("cert.pem"), dir.join("key.pem"));
    std::fs::write(&cert_path, id.cert_pem()).expect("cert");
    std::fs::write(&key_path, id.pkcs8_pem()).expect("key");
    let secrets = Arc::new(Secrets::default());
    let mut failures = 0;
    for g in HYBRIDS {
        for suite in suites() {
            let (cc, sc) = configs(&id, &[g], &[g], suite, secrets.clone());
            let what = format!("{} {}", g.name, suite.openssl);
            secrets.clear();
            let ok = client_to_openssl(openssl, &cert_path, &key_path, &cc, g, suite);
            report(
                &mut failures,
                ok,
                &format!("generator client -> openssl s_server, {what}"),
            );
            secrets.clear();
            let ok = openssl_to_server(openssl, &sc, g, suite);
            report(
                &mut failures,
                ok,
                &format!("openssl s_client -> generator server, {what}"),
            );
        }
    }
    println!("{failures} failures");
    std::process::exit(if failures == 0 { 0 } else { 1 });
}

fn client_to_openssl(
    openssl: &str,
    cert: &std::path::Path,
    key: &std::path::Path,
    cc: &Arc<ClientConfig>,
    g: &Group,
    suite: Suite,
) -> bool {
    let port = TcpListener::bind("127.0.0.1:0")
        .expect("bind")
        .local_addr()
        .expect("addr")
        .port();
    let srv = Command::new(openssl)
        .args([
            "s_server",
            "-accept",
            &format!("127.0.0.1:{port}"),
            "-naccept",
            "1",
            "-tls1_3",
        ])
        .args(["-groups", g.name, "-ciphersuites", suite.openssl, "-rev"])
        .arg("-cert")
        .arg(cert)
        .arg("-key")
        .arg(key)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("openssl s_server");
    let mut sock = None;
    for _ in 0..CONNECT_ATTEMPTS {
        if let Ok(s) = TcpStream::connect(("127.0.0.1", port)) {
            sock = Some(s);
            break;
        }
        std::thread::sleep(Duration::from_millis(100));
    }
    let sni = ServerName::try_from("tls-vectors.test").expect("server name");
    let connected = sock.is_some();
    let ok = sock.is_some_and(|sock| {
        let conn = ClientConnection::new(cc.clone(), sni).expect("client");
        let mut tls = rustls::StreamOwned::new(conn, sock);
        let sent = tls.write_all(b"ping\n").and_then(|()| tls.flush()).is_ok();
        let mut reply = Vec::new();
        let mut byte = [0u8; 1];
        while reply.len() < REPLY_LIMIT && tls.read_exact(&mut byte).is_ok() {
            reply.push(byte[0]);
            if byte[0] == b'\n' {
                break;
            }
        }
        let echoed = String::from_utf8_lossy(&reply).contains("gnip");
        let group = tls.conn.negotiated_key_exchange_group().map(|k| k.name());
        tls.conn.send_close_notify();
        let _ = tls.flush();
        if !(sent && echoed) {
            eprintln!("sent {sent}, reply {:?}", String::from_utf8_lossy(&reply));
        }
        sent && echoed && group == Some(g.name())
    });
    let out = srv.wait_with_output().expect("s_server exit");
    if !ok {
        eprintln!(
            "connected {connected}\n{}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
    ok
}

fn openssl_to_server(openssl: &str, sc: &Arc<ServerConfig>, g: &Group, suite: Suite) -> bool {
    let listener = TcpListener::bind("127.0.0.1:0").expect("bind");
    let port = listener.local_addr().expect("addr").port();
    let mut cli = Command::new(openssl)
        .args([
            "s_client",
            "-connect",
            &format!("127.0.0.1:{port}"),
            "-tls1_3",
            "-quiet",
        ])
        .args([
            "-groups",
            g.name,
            "-ciphersuites",
            suite.openssl,
            "-servername",
            "tls-vectors.test",
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("openssl s_client");
    let (sock, _) = listener.accept().expect("accept");
    let conn = ServerConnection::new(sc.clone()).expect("server");
    let mut tls = rustls::StreamOwned::new(conn, sock);
    let mut stdin = cli.stdin.take().expect("stdin");
    let writer = std::thread::spawn(move || {
        let _ = stdin.write_all(b"ping\n");
    });
    let mut buf = [0u8; 5];
    let got = tls.read_exact(&mut buf).is_ok() && &buf == b"ping\n";
    let group = tls.conn.negotiated_key_exchange_group().map(|k| k.name());
    tls.conn.send_close_notify();
    let _ = tls.flush();
    drop(tls);
    writer.join().expect("stdin writer");
    let _ = cli.wait_with_output();
    got && group == Some(g.name())
}

fn report(failures: &mut usize, ok: bool, what: &str) {
    println!("{} {what}", if ok { "ok  " } else { "FAIL" });
    if !ok {
        *failures += 1;
    }
}

fn unhex(s: &str) -> Vec<u8> {
    ct_hex::decode(s.as_bytes(), ct_hex::Alphabet::Either).expect("hex")
}

fn seal(version: &str, key: &str, iv: &str, seq: &str, inner: &str) {
    let (version, key, iv, inner) = (unhex(version), unhex(key), unhex(iv), unhex(inner));
    let seq: u64 = seq.parse().expect("sequence number");
    assert!(
        version.len() == 2 && iv.len() == 12,
        "version is 2 bytes and the IV 12"
    );
    let mut nonce = iv;
    for (n, s) in nonce[4..].iter_mut().zip(seq.to_be_bytes()) {
        *n ^= s;
    }
    let len = u16::try_from(inner.len() + aead::AES_128_GCM.tag_len()).expect("record length");
    let mut header = vec![23];
    header.extend(&version);
    header.extend(len.to_be_bytes());
    let key = aead::LessSafeKey::new(aead::UnboundKey::new(&aead::AES_128_GCM, &key).expect("key"));
    let nonce = aead::Nonce::try_assume_unique_for_key(&nonce).expect("nonce");
    let mut buf = inner;
    key.seal_in_place_append_tag(nonce, aead::Aad::from(&header), &mut buf)
        .expect("seal");
    println!("{}{}", hex(&header), hex(&buf));
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    match args.iter().map(String::as_str).collect::<Vec<_>>()[1..] {
        ["write", dir] => write(std::path::Path::new(dir)),
        ["interop", openssl, dir] => interop(openssl, std::path::Path::new(dir)),
        ["seal", version, key, iv, seq, inner] => seal(version, key, iv, seq, inner),
        ["arti-hello", path] => arti::write(std::path::Path::new(path)),
        ["tls12", path] => tls12::write(std::path::Path::new(path)),
        _ => {
            eprintln!(
                "usage: tls-vectors-generator write <dir> | interop <openssl> <scratch-dir> \
                 | seal <version> <key> <iv> <seq> <inner> | arti-hello <file> | tls12 <file>"
            );
            std::process::exit(2);
        }
    }
}
