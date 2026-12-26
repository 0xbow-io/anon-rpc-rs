use tls_client::record::{ContentType, HEADER_LEN, Protection};
use tls_client::schedule::{self, Secret};
use tls_client::suite::{CipherSuite, TAG_LEN};
use tls_client::transcript;
use tls_client_aws_lc::{AwsLc, Key};

use crate::fixtures::{Fixture, GROUPS, fixtures};
use crate::scenario::{Mutation as M, Scenario};
use crate::wire::{self, Hello, ct, ext, ht};

const P: AwsLc = AwsLc;
const FRAGMENT: usize = 1 << 14;
pub const PING: &[u8] = b"server ping";
pub const PONG: &[u8] = b"client pong";
const COOKIE: &[u8] = b"tls-client-fuzz cookie";
const UNOFFERED_GROUP: u16 = 0x001e;
const DOWNGRADE_TLS12: [u8; 8] = *b"DOWNGRD\x01";
const USER_CANCELED: u8 = 90;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Alert {
    None,
    Code(u8),
    Unreadable,
}

#[expect(
    clippy::struct_field_names,
    reason = "RFC 9846's secret names: client_hs, client_app, server_app"
)]
pub struct Server<'a> {
    sc: &'a Scenario,
    fixture: &'static Fixture,
    msgs: Vec<Vec<u8>>,
    retried: bool,
    ccs_sent: bool,
    retry_group: Option<u16>,
    cookie: Option<Vec<u8>>,
    suite: CipherSuite,
    client_hs: Option<Secret>,
    client_app: Option<Secret>,
    server_app: Option<Secret>,
    write: Option<Protection<Key>>,
    read: Option<Protection<Key>>,
}

fn protection(suite: CipherSuite, secret: &Secret) -> Protection<Key> {
    Protection::new(&P, suite, &schedule::traffic_keys(&P, suite, secret)).expect("a record key")
}

fn ccs() -> Vec<u8> {
    wire::plaintext_record(ct::CHANGE_CIPHER_SPEC, &[1])
}

impl<'a> Server<'a> {
    pub fn new(sc: &'a Scenario) -> Self {
        Self {
            sc,
            fixture: &fixtures()[sc.presented],
            msgs: Vec::new(),
            retried: false,
            ccs_sent: false,
            retry_group: None,
            cookie: None,
            suite: sc.suite,
            client_hs: None,
            client_app: None,
            server_app: None,
            write: None,
            read: None,
        }
    }

    fn m(&self) -> M {
        self.sc.mutation
    }

    fn at(&self, len: usize) -> usize {
        usize::from(self.sc.at) % len.max(1)
    }

    fn transcript_hash(&self) -> Vec<u8> {
        let alg = self.suite.hash();
        let (mut t, rest) = if self.retried {
            let t = transcript::after_retry(&P, alg, &self.msgs[0], &self.msgs[1]);
            (t, &self.msgs[2..])
        } else {
            (transcript::start(&P, alg, &self.msgs[0]), &self.msgs[1..])
        };
        for m in rest {
            t.update(m);
        }
        t.current().as_bytes().to_vec()
    }

    pub fn hello_retry_request(&mut self, hello: &Hello) -> Vec<u8> {
        let first = GROUPS[0].code();
        let chosen = (self.sc.group.code() != first).then_some(self.sc.group.code());
        let group = match self.m() {
            M::HrrSameGroup => Some(first),
            M::HrrNoChange => None,
            M::HrrUnoffered => Some(UNOFFERED_GROUP),
            _ => chosen,
        };
        let cookie = (self.m() == M::HrrCookie || (group.is_none() && self.m() != M::HrrNoChange))
            .then(|| COOKIE.to_vec());
        let mut exts = wire::extension(ext::SUPPORTED_VERSIONS, &[3, 4]);
        if let Some(g) = group {
            exts.extend(wire::extension(ext::KEY_SHARE, &g.to_be_bytes()));
        }
        if let Some(c) = &cookie {
            exts.extend(wire::extension(ext::COOKIE, &wire::vector(2, c)));
        }
        if self.m() == M::HrrUnknown {
            exts.extend(wire::extension(ext::UNKNOWN, &[]));
        }
        let mut body = vec![3, 3];
        body.extend(transcript::HELLO_RETRY_REQUEST_RANDOM);
        body.extend(wire::vector(1, &hello.session_id));
        body.extend(self.sc.suite.code().to_be_bytes());
        body.push(0);
        body.extend(wire::vector(2, &exts));
        let msg = wire::handshake(ht::SERVER_HELLO, &body);
        if !self.retried {
            self.msgs.push(hello.message.clone());
            self.msgs.push(msg.clone());
        }
        self.retried = true;
        self.retry_group = group;
        self.cookie = cookie;
        let mut out = if self.m() == M::HrrJoined {
            let ee = wire::handshake(ht::ENCRYPTED_EXTENSIONS, &wire::vector(2, &[]));
            wire::plaintext_record(ct::HANDSHAKE, &[&msg[..], &ee].concat())
        } else {
            wire::plaintext_record(ct::HANDSHAKE, &msg)
        };
        if self.sc.ccs && !self.ccs_sent {
            out.extend(ccs());
            self.ccs_sent = true;
        }
        out
    }

    pub fn check_retried(&self, first: &Hello, second: &Hello) {
        let shared: Vec<u16> = second.shares.iter().map(|(g, _)| *g).collect();
        match self.retry_group {
            Some(g) => assert_eq!(shared, [g], "the second ClientHello shares the group"),
            None => assert_eq!(
                second.shares, first.shares,
                "the second ClientHello repeats its share"
            ),
        }
        assert_eq!(
            second.cookie, self.cookie,
            "the second ClientHello echoes the cookie"
        );
        assert_eq!(second.session_id, first.session_id, "the session id stays");
    }

    fn server_hello(&self, hello: &Hello, suite: CipherSuite, share: &[u8]) -> Vec<u8> {
        let mut random = [0x42u8; 32];
        let mut sid = hello.session_id.clone();
        if self.m() == M::SessionId {
            let i = self.at(sid.len());
            match sid.get_mut(i) {
                Some(b) => *b ^= self.sc.value,
                None => sid.push(self.sc.value),
            }
        }
        let suite = if self.m() == M::SuiteUnoffered {
            0x1304
        } else {
            suite.code()
        };
        let group = match self.m() {
            M::ShareGroup => GROUPS
                .iter()
                .find(|g| **g != self.sc.group)
                .expect("another")
                .code(),
            _ => self.sc.group.code(),
        };
        let mut share = share.to_vec();
        match self.m() {
            M::ShareLength => {
                share.pop();
            }
            M::ShareFlip => {
                let i = self.at(share.len());
                share[i] ^= self.sc.value;
            }
            _ => {}
        }
        let mut exts = Vec::new();
        match self.m() {
            M::VersionMissing => {}
            M::Downgrade => random[24..].copy_from_slice(&DOWNGRADE_TLS12),
            M::VersionTls12 => exts.extend(wire::extension(ext::SUPPORTED_VERSIONS, &[3, 3])),
            _ => exts.extend(wire::extension(ext::SUPPORTED_VERSIONS, &[3, 4])),
        }
        let mut entry = group.to_be_bytes().to_vec();
        entry.extend(wire::vector(2, &share));
        exts.extend(wire::extension(ext::KEY_SHARE, &entry));
        match self.m() {
            M::ShAlpn => exts.extend(wire::extension(
                ext::ALPN,
                &wire::vector(2, &wire::vector(1, b"h2")),
            )),
            M::ShDuplicate => exts.extend(wire::extension(ext::SUPPORTED_VERSIONS, &[3, 4])),
            M::ShUnknown => exts.extend(wire::extension(ext::UNKNOWN, &[])),
            _ => {}
        }
        let mut body = if self.m() == M::ShLegacyVersion {
            vec![3, 1]
        } else {
            vec![3, 3]
        };
        body.extend(random);
        body.extend(wire::vector(1, &sid));
        body.extend(suite.to_be_bytes());
        body.push(u8::from(self.m() == M::Compression));
        body.extend(wire::vector(2, &exts));
        wire::handshake(ht::SERVER_HELLO, &body)
    }

    fn encrypted_extensions(&self, hello: &Hello) -> Vec<u8> {
        let mut exts = Vec::new();
        let offered = hello.alpn.iter().any(|p| p == b"http/1.1");
        let forced = matches!(self.m(), M::EeAlpnUnoffered | M::EeAlpnTwo);
        if (self.sc.alpn && offered) || forced {
            let name: &[u8] = if self.m() == M::EeAlpnUnoffered {
                b"h3"
            } else {
                b"http/1.1"
            };
            let mut list = wire::vector(1, name);
            if self.m() == M::EeAlpnTwo {
                list.extend(wire::vector(1, b"h2"));
            }
            exts.extend(wire::extension(ext::ALPN, &wire::vector(2, &list)));
        }
        match self.m() {
            M::EeKeyShare => {
                let mut entry = self.sc.group.code().to_be_bytes().to_vec();
                entry.extend(wire::vector(2, &[9; 32]));
                exts.extend(wire::extension(ext::KEY_SHARE, &entry));
            }
            M::EeUnknown => exts.extend(wire::extension(ext::UNKNOWN, &[])),
            M::EeSupportedGroups => {
                exts.extend(wire::extension(
                    ext::SUPPORTED_GROUPS,
                    &wire::vector(2, &[0, 0x1d, 0, 0x17]),
                ));
            }
            _ => {}
        }
        wire::handshake(ht::ENCRYPTED_EXTENSIONS, &wire::vector(2, &exts))
    }

    fn certificate(&self) -> Vec<u8> {
        let chain = &self.fixture.chain;
        let mut leaf = chain.leaf.clone();
        if self.m() == M::CertFlip {
            let i = self.at(leaf.len());
            leaf[i] ^= self.sc.value;
        }
        let context: &[u8] = if self.m() == M::CertContext {
            &[1]
        } else {
            &[]
        };
        let mut entries = Vec::new();
        if self.m() != M::CertEmpty {
            let leaf_ext = if self.m() == M::CertEntryExt {
                wire::extension(ext::UNKNOWN, &[])
            } else {
                Vec::new()
            };
            entries.extend(wire::vector(3, &leaf));
            entries.extend(wire::vector(2, &leaf_ext));
            entries.extend(wire::vector(3, &chain.intermediate));
            entries.extend(wire::vector(2, &[]));
        }
        let mut body = wire::vector(1, context);
        body.extend(wire::vector(3, &entries));
        wire::handshake(ht::CERTIFICATE, &body)
    }

    fn certificate_verify(&self) -> Vec<u8> {
        let mut content = vec![0x20; 64];
        content.extend_from_slice(b"TLS 1.3, server CertificateVerify\0");
        content.extend(self.transcript_hash());
        let f = self.fixture;
        let signer = f
            .key
            .choose_scheme(&[f.scheme])
            .expect("the key signs with its scheme");
        let mut sig = signer.sign(&content).expect("signs");
        let mut scheme = u16::from(f.scheme);
        match self.m() {
            M::CvScheme => scheme = if scheme == 0x0403 { 0x0503 } else { 0x0403 },
            M::CvFlip => {
                let i = self.at(sig.len());
                sig[i] ^= self.sc.value;
            }
            _ => {}
        }
        let mut body = scheme.to_be_bytes().to_vec();
        body.extend(wire::vector(2, &sig));
        wire::handshake(ht::CERTIFICATE_VERIFY, &body)
    }

    fn seal(&mut self, t: ContentType, content: &[u8], padding: usize) -> Vec<u8> {
        let mut buf = vec![0u8; HEADER_LEN + content.len() + 1 + padding + TAG_LEN];
        buf[HEADER_LEN..HEADER_LEN + content.len()].copy_from_slice(content);
        let w = self.write.as_mut().expect("a write key");
        let n = w.seal(t, &mut buf, content.len(), padding).expect("seals");
        buf.truncate(n);
        buf
    }

    pub fn flight(&mut self, hello: &Hello) -> Vec<u8> {
        let share = hello
            .shares
            .iter()
            .find(|(g, _)| *g == self.sc.group.code())
            .map(|(_, s)| s.as_slice())
            .expect("the client shares the selected group");
        let kx = tls_testkit::rustls_group(self.sc.group)
            .start_and_complete(share)
            .expect("the client's share is valid");
        let suite = if self.m() == M::HrrSuiteSwitch {
            let i = CipherSuite::ALL
                .iter()
                .position(|s| *s == self.sc.suite)
                .expect("listed");
            CipherSuite::ALL[(i + 1) % CipherSuite::ALL.len()]
        } else {
            self.sc.suite
        };
        self.msgs.push(hello.message.clone());
        self.suite = suite;
        let sh = self.server_hello(hello, suite, &kx.pub_key);
        if self.m() == M::ShLegacyVersion && self.sc.value & 2 != 0 {
            self.msgs.push([&sh[..4], &[3, 3], &sh[6..]].concat());
        } else {
            self.msgs.push(sh.clone());
        }
        let alg = suite.hash();
        let early = schedule::early_secret(&P, alg, None);
        let hs = schedule::handshake_secret(&P, alg, &early, kx.secret.secret_bytes());
        let h = self.transcript_hash();
        let client_hs = schedule::derive_secret_from_hash(&P, alg, &hs, b"c hs traffic", &h);
        let server_hs = schedule::derive_secret_from_hash(&P, alg, &hs, b"s hs traffic", &h);
        self.write = Some(protection(suite, &server_hs));
        self.read = Some(protection(suite, &client_hs));
        let mut out = wire::plaintext_record(ct::HANDSHAKE, &sh);
        let records = match self.m() {
            M::DoubleCcs => 2,
            M::CcsBound => {
                tls_client::MAX_CHANGE_CIPHER_SPEC + usize::from(self.sc.at & 1 == 1)
                    - usize::from(self.ccs_sent)
            }
            _ => usize::from(self.sc.ccs && !self.ccs_sent),
        };
        for _ in 0..records {
            out.extend(ccs());
        }
        let data = self.handshake_messages(hello, &server_hs);
        self.protected_flight(&data, &mut out);
        let h = self.transcript_hash();
        let master = schedule::master_secret(&P, alg, &hs);
        let c = schedule::derive_secret_from_hash(&P, alg, &master, b"c ap traffic", &h);
        let s = schedule::derive_secret_from_hash(&P, alg, &master, b"s ap traffic", &h);
        self.write = Some(protection(suite, &s));
        self.client_hs = Some(client_hs);
        self.client_app = Some(c);
        self.server_app = Some(s);
        out
    }

    fn handshake_messages(&mut self, hello: &Hello, server_hs: &Secret) -> Vec<u8> {
        let mut data = Vec::new();
        let ee = self.encrypted_extensions(hello);
        self.msgs.push(ee.clone());
        data.extend(ee);
        if self.m() == M::CertRequest {
            let mut exts =
                wire::extension(ext::SIGNATURE_ALGORITHMS, &wire::vector(2, &[4, 3, 8, 7]));
            exts = [wire::vector(1, &[]), wire::vector(2, &exts)].concat();
            let cr = wire::handshake(ht::CERTIFICATE_REQUEST, &exts);
            self.msgs.push(cr.clone());
            data.extend(cr);
        }
        let cert = self.certificate();
        self.msgs.push(cert.clone());
        data.extend(cert);
        let cv = self.certificate_verify();
        self.msgs.push(cv.clone());
        data.extend(cv);
        let alg = self.suite.hash();
        let mut v = schedule::verify_data_from_hash(&P, alg, server_hs, &self.transcript_hash())
            .as_bytes()
            .to_vec();
        match self.m() {
            M::FinFlip => {
                let i = self.at(v.len());
                v[i] ^= self.sc.value;
            }
            M::FinShort => {
                v.pop();
            }
            _ => {}
        }
        let fin = wire::handshake(ht::FINISHED, &v);
        self.msgs.push(fin.clone());
        data.extend(fin);
        if self.m() == M::FinishedPlusNst {
            data.extend(new_session_ticket(b"ticket"));
        }
        data
    }

    fn protected_flight(&mut self, data: &[u8], out: &mut Vec<u8>) {
        match self.m() {
            M::AppDataEarly => out.extend(self.seal(ContentType::ApplicationData, b"early", 0)),
            M::EmptyAppData => out.extend(self.seal(ContentType::ApplicationData, b"", 0)),
            M::EmptyHandshake => out.extend(self.seal(ContentType::Handshake, b"", 0)),
            M::AlertInject => {
                let v = self.sc.value;
                out.extend(self.seal(ContentType::Alert, &[2, v], 0));
                return;
            }
            M::CloseEarly => {
                out.extend(self.seal(ContentType::Alert, &[1, 0], 0));
                return;
            }
            _ => {}
        }
        let padding = if self.m() == M::Padding {
            usize::from(self.sc.value)
        } else {
            0
        };
        let fragment = if self.m() == M::SplitTiny {
            usize::from(self.sc.at % 61) + 1
        } else {
            FRAGMENT - padding
        };
        for (i, chunk) in data.chunks(fragment).enumerate() {
            let mut rec = self.seal(ContentType::Handshake, chunk, padding);
            if i == 0 && self.m() == M::WrongType {
                rec[0] = ct::HANDSHAKE;
            }
            out.extend(rec);
            if i == 0 && self.m() == M::CcsLate {
                out.extend(ccs());
            }
        }
    }

    fn open(&mut self, t: u8, body: &[u8]) -> Option<(ContentType, Vec<u8>)> {
        let read = self.read.as_mut()?;
        let mut rec = vec![t, 3, 3];
        rec.extend(u16::try_from(body.len()).ok()?.to_be_bytes());
        rec.extend_from_slice(body);
        let (ct, len) = read.open(&mut rec).ok()?;
        Some((ct, rec[HEADER_LEN..HEADER_LEN + len].to_vec()))
    }

    pub fn alert(&mut self, out: &[u8]) -> Alert {
        for (t, body) in wire::records(out) {
            match t {
                ct::ALERT if body.len() == 2 => return Alert::Code(body[1]),
                ct::APPLICATION_DATA => match self.open(t, &body) {
                    Some((ContentType::Alert, c)) if c.len() == 2 => return Alert::Code(c[1]),
                    Some(_) => {}
                    None => return Alert::Unreadable,
                },
                _ => {}
            }
        }
        Alert::None
    }

    pub fn client_finished(&mut self, out: &[u8]) -> Result<(), String> {
        let mut done = false;
        for (t, body) in wire::records(out) {
            if t == ct::CHANGE_CIPHER_SPEC {
                continue;
            }
            let Some((ct, content)) = self.open(t, &body) else {
                return Err(format!("a record of type {t} that doesn't open"));
            };
            if ct != ContentType::Handshake {
                return Err(format!("a record of type {ct:?}"));
            }
            for m in wire::messages(&content) {
                match m[0] {
                    ht::CERTIFICATE if self.m() == M::CertRequest && !done => self.msgs.push(m),
                    ht::FINISHED if !done => {
                        let alg = self.suite.hash();
                        let base = self.client_hs.as_ref().expect("handshake secrets");
                        let v =
                            schedule::verify_data_from_hash(&P, alg, base, &self.transcript_hash());
                        if m[4..] != *v.as_bytes() {
                            return Err("a Finished that doesn't verify".into());
                        }
                        self.msgs.push(m);
                        done = true;
                    }
                    t => return Err(format!("a message of type {t}")),
                }
            }
        }
        if !done {
            return Err("no Finished".into());
        }
        self.read = Some(protection(
            self.suite,
            self.client_app.as_ref().expect("secrets"),
        ));
        Ok(())
    }

    pub fn post(&mut self) -> Vec<u8> {
        let mut out = Vec::new();
        match self.m() {
            M::NstAfter => {
                out.extend(self.seal(ContentType::Handshake, &new_session_ticket(b"ticket"), 0));
            }
            M::NstEmpty => {
                out.extend(self.seal(ContentType::Handshake, &new_session_ticket(b""), 0));
            }
            M::KeyUpdateBad => {
                out.extend(self.seal(
                    ContentType::Handshake,
                    &wire::handshake(ht::KEY_UPDATE, &[2]),
                    0,
                ));
            }
            M::KeyUpdate => {
                out.extend(self.seal(
                    ContentType::Handshake,
                    &wire::handshake(ht::KEY_UPDATE, &[1]),
                    0,
                ));
                let alg = self.suite.hash();
                let next = schedule::next_application_traffic_secret(
                    &P,
                    alg,
                    self.server_app.as_ref().expect("secrets"),
                );
                self.write = Some(protection(self.suite, &next));
                self.server_app = Some(next);
            }
            M::WarningAlert => {
                let description = if self.sc.at & 1 == 0 {
                    USER_CANCELED
                } else {
                    self.sc.value
                };
                out.extend(self.seal(ContentType::Alert, &[1, description], 0));
            }
            _ => {}
        }
        out.extend(self.seal(ContentType::ApplicationData, PING, 0));
        match self.m() {
            M::CloseAfter => {
                out.extend(self.seal(ContentType::Alert, &[1, 0], 0));
                out.extend(self.seal(ContentType::ApplicationData, b"late", 0));
                out.extend([0xff; 32]);
            }
            M::WarningAlert => out.extend(self.seal(ContentType::Alert, &[1, 0], 0)),
            _ => {}
        }
        out
    }

    pub fn client_data(&mut self, out: &[u8]) -> Option<Vec<u8>> {
        let mut data = Vec::new();
        for (t, body) in wire::records(out) {
            if t != ct::APPLICATION_DATA {
                continue;
            }
            let (ct, content) = self.open(t, &body)?;
            match ct {
                ContentType::ApplicationData => data.extend(content),
                ContentType::Handshake => {
                    for m in wire::messages(&content) {
                        if m[0] == ht::KEY_UPDATE {
                            let alg = self.suite.hash();
                            let next = schedule::next_application_traffic_secret(
                                &P,
                                alg,
                                self.client_app.as_ref().expect("secrets"),
                            );
                            self.read = Some(protection(self.suite, &next));
                            self.client_app = Some(next);
                        }
                    }
                }
                _ => {}
            }
        }
        Some(data)
    }
}

fn new_session_ticket(ticket: &[u8]) -> Vec<u8> {
    let mut body = 7200u32.to_be_bytes().to_vec();
    body.extend(0x0102_0304u32.to_be_bytes());
    body.extend(wire::vector(1, &[0]));
    body.extend(wire::vector(2, ticket));
    body.extend(wire::vector(2, &[]));
    wire::handshake(ht::NEW_SESSION_TICKET, &body)
}
