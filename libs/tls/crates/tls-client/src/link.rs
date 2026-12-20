pub mod hello;
mod verify;

use alloc::vec::Vec;

use x509_verify::DateTime;

pub use verify::{LEAF_DIGEST_LEN, LinkVerifier};

use crate::cache::MAX_NAME_LEN;
use crate::checks;
use crate::client::{Config, ServerName, Status};
use crate::codec::Reader;
use crate::connection::resume::{self as conn_resume, Sent};
use crate::connection::{Connection, MAX_CHANGE_CIPHER_SPEC};
use crate::error::{AlertDescription, Bound, Error, Reason};
use crate::group::{KeyShare, MAX_CLIENT_SHARE, NamedGroup};
use crate::handshake::resume::{self as hs_resume, Offered, Retry};
use crate::handshake::{Env, State};
use crate::messages::{self, MAX_HANDSHAKE_MESSAGE, TLS12, TLS13, extension_type as E};
use crate::prf::PrfProvider;
use crate::record::{ContentType, HEADER_LEN, Header, MAX_PLAINTEXT, MAX_RECORD};
use crate::suite::CipherSuite;
use crate::tls12::connection::{Connection12, message_len};
use crate::tls12::handshake::Offer12;
use crate::transcript::{self, HELLO_RETRY_REQUEST_RANDOM};
use crate::verify::Authenticator;
use hello::{GROUPS, LinkHello, SCHEMES, SUITES_12, SUITES_13, encode_link_hello};

pub(crate) const MAX_HELLO_INPUT: usize = 4 * MAX_RECORD;

const CONFIG_SUITES: [CipherSuite; 3] = [
    CipherSuite::Aes256GcmSha384,
    CipherSuite::Aes128GcmSha256,
    CipherSuite::ChaCha20Poly1305Sha256,
];
const CONFIG_GROUPS: [NamedGroup; 3] = [
    NamedGroup::X25519,
    NamedGroup::Secp256r1,
    NamedGroup::Secp384r1,
];
const CONFIG_SHARES: [NamedGroup; 1] = [NamedGroup::X25519];
const OFFERED_13: [u16; 7] = [
    E::SERVER_NAME,
    E::SUPPORTED_VERSIONS,
    E::SUPPORTED_GROUPS,
    E::KEY_SHARE,
    E::SIGNATURE_ALGORITHMS,
    E::PSK_KEY_EXCHANGE_MODES,
    E::STATUS_REQUEST,
];
const CCS_RECORD: [u8; 6] = [20, 3, 3, 0, 1, 1];

#[derive(Clone, Copy, Debug)]
pub struct LinkConfig<V> {
    pub verifier: V,
    pub time: DateTime,
}

struct Hello<P: PrfProvider> {
    out: Vec<u8>,
    first: Vec<u8>,
    share: KeyShare<P>,
    public: [u8; MAX_CLIENT_SHARE],
    public_len: usize,
    random: [u8; 32],
    session_id: [u8; 32],
    order_seed: u16,
    rx: Vec<u8>,
    hs: Vec<u8>,
    ccs: usize,
}

#[expect(
    clippy::large_enum_variant,
    reason = "one per connection, held in place; boxing would allocate at every transition"
)]
enum Link<P: PrfProvider> {
    Hello(Hello<P>),
    Tls13(Connection<P>),
    Tls12(Connection12<P>),
    Failed(Error, Vec<u8>),
    Closed(Vec<u8>),
}

pub struct LinkClient<'c, P: PrfProvider, V> {
    provider: &'c P,
    config: Config<'c, V>,
    name: [u8; MAX_NAME_LEN],
    name_len: usize,
    link: Link<P>,
}

#[derive(Clone, Copy)]
enum Version {
    Retry,
    Tls13,
    Tls12,
}

fn peek_version(body: &[u8]) -> Version {
    let mut r = Reader::new(body);
    let Ok(_) = r.u16() else {
        return Version::Tls13;
    };
    let Ok(random) = r.take(32) else {
        return Version::Tls13;
    };
    if random == HELLO_RETRY_REQUEST_RANDOM {
        return Version::Retry;
    }
    let fixed = r
        .vector(1, 0, 32)
        .and_then(|_| r.u16())
        .and_then(|_| r.u8());
    if fixed.is_err() {
        return Version::Tls13;
    }
    if r.is_empty() {
        return Version::Tls12;
    }
    let Ok(block) = r.vector(2, 0, 0xffff) else {
        return Version::Tls13;
    };
    let mut br = Reader::new(block);
    // Bound: each pass consumes at least four octets of a block of at most 65535.
    while !br.is_empty() {
        let Ok(t) = br.u16() else {
            return Version::Tls13;
        };
        if br.vector(2, 0, 0xffff).is_err() {
            return Version::Tls13;
        }
        if t == E::SUPPORTED_VERSIONS {
            return Version::Tls13;
        }
    }
    Version::Tls12
}

fn first_message(hs: &[u8]) -> Result<Option<&[u8]>, Error> {
    Ok(message_len(hs)?.and_then(|n| hs.get(..n)))
}

impl<'c, P: PrfProvider, V: Authenticator<P>> LinkClient<'c, P, V> {
    pub fn new(provider: &'c P, config: LinkConfig<V>, server_name: &[u8]) -> Result<Self, Error> {
        if server_name.is_empty() || server_name.len() > MAX_NAME_LEN {
            return Err(Error::Config);
        }
        let mut name = [0u8; MAX_NAME_LEN];
        name.iter_mut().zip(server_name).for_each(|(d, s)| *d = *s);
        let hello = start(provider, server_name)?;
        Ok(Self {
            provider,
            config: Config {
                cipher_suites: &CONFIG_SUITES,
                groups: &CONFIG_GROUPS,
                key_shares: &CONFIG_SHARES,
                alpn: &[],
                verifier: config.verifier,
                time: config.time,
            },
            name,
            name_len: server_name.len(),
            link: Link::Hello(hello),
        })
    }

    pub fn verifier(&self) -> &V {
        &self.config.verifier
    }

    pub fn output(&self) -> &[u8] {
        match &self.link {
            Link::Hello(h) => &h.out,
            Link::Tls13(c) => c.output(),
            Link::Tls12(c) => c.output(),
            Link::Failed(_, out) | Link::Closed(out) => out,
        }
    }

    pub fn consume_output(&mut self, n: usize) {
        match &mut self.link {
            Link::Hello(h) => {
                assert!(n <= h.out.len(), "consumes only what was output");
                h.out.drain(..n);
            }
            Link::Tls13(c) => c.consume_output(n),
            Link::Tls12(c) => c.consume_output(n),
            Link::Failed(_, out) | Link::Closed(out) => {
                assert!(n <= out.len(), "consumes only what was output");
                out.drain(..n);
            }
        }
    }

    pub fn status(&self) -> Status {
        match &self.link {
            Link::Hello(_) => Status::Handshaking,
            Link::Tls13(c) => c.status(),
            Link::Tls12(c) => c.status(),
            Link::Failed(..) => Status::Failed,
            Link::Closed(_) => Status::Closed,
        }
    }

    pub fn is_connected(&self) -> bool {
        self.status() == Status::Connected
    }

    pub fn peer_closed(&self) -> bool {
        match &self.link {
            Link::Tls13(c) => c.peer_closed(),
            Link::Tls12(c) => c.peer_closed(),
            _ => false,
        }
    }

    pub fn has_plaintext(&self) -> bool {
        match &self.link {
            Link::Tls13(c) => c.has_plaintext(),
            Link::Tls12(c) => c.has_plaintext(),
            _ => false,
        }
    }

    pub fn error(&self) -> Option<Error> {
        match &self.link {
            Link::Tls13(c) => c.error(),
            Link::Tls12(c) => c.error(),
            Link::Failed(e, _) => Some(*e),
            Link::Hello(_) | Link::Closed(_) => None,
        }
    }

    pub fn version(&self) -> Option<u16> {
        match &self.link {
            Link::Tls13(c) if c.is_connected() => Some(TLS13),
            Link::Tls12(c) if c.connected().is_some() => Some(TLS12),
            _ => None,
        }
    }

    pub fn cipher_suite(&self) -> Option<u16> {
        match &self.link {
            Link::Tls13(c) => Some(c.connected()?.suite.code()),
            Link::Tls12(c) => Some(c.connected()?.suite.code()),
            _ => None,
        }
    }

    pub fn negotiated_group(&self) -> Option<NamedGroup> {
        match &self.link {
            Link::Tls13(c) => Some(c.connected()?.group),
            Link::Tls12(c) => Some(c.connected()?.group),
            _ => None,
        }
    }

    pub fn input(&mut self, data: &[u8]) -> Result<usize, Error> {
        let env = Env {
            p: self.provider,
            config: &self.config,
            server: ServerName::Dns(self.name.get(..self.name_len).unwrap_or_default()),
            schemes: &SCHEMES,
        };
        match &mut self.link {
            Link::Hello(_) => {}
            Link::Tls13(c) => return c.input(&env, data),
            Link::Tls12(c) => return c.input(&env, data),
            Link::Failed(e, _) => return Err(*e),
            Link::Closed(_) => return Err(Error::Closed),
        }
        let Link::Hello(h) = core::mem::replace(&mut self.link, Link::Closed(Vec::new())) else {
            return Err(Error::Closed);
        };
        let (link, used) = hello_input(&env, h, data);
        self.link = link;
        let rest = data.get(used..).unwrap_or_default();
        let more = match &mut self.link {
            Link::Tls13(c) if !rest.is_empty() && c.error().is_none() => c.input(&env, rest)?,
            Link::Tls12(c) if !rest.is_empty() && c.error().is_none() => c.input(&env, rest)?,
            _ => 0,
        };
        match self.error() {
            Some(e) => Err(e),
            None => Ok(used + more),
        }
    }

    pub fn read(&mut self, out: &mut [u8]) -> Result<usize, Error> {
        match &mut self.link {
            Link::Tls13(c) => c.read(out),
            Link::Tls12(c) => c.read(out),
            Link::Failed(e, _) => Err(*e),
            Link::Hello(_) | Link::Closed(_) => Ok(0),
        }
    }

    pub fn write(&mut self, data: &[u8]) -> Result<usize, Error> {
        match &mut self.link {
            Link::Tls13(c) => c.write(self.provider, data),
            Link::Tls12(c) => c.write(data),
            Link::Failed(e, _) => Err(*e),
            Link::Hello(_) | Link::Closed(_) => Err(Error::Closed),
        }
    }

    pub fn close(&mut self) {
        match &mut self.link {
            Link::Tls13(c) => c.close(),
            Link::Tls12(c) => c.close(),
            Link::Hello(h) => {
                let mut out = core::mem::take(&mut h.out);
                out.extend_from_slice(&alert_record(WARNING, AlertDescription::CloseNotify));
                self.link = Link::Closed(out);
            }
            Link::Failed(..) | Link::Closed(_) => {}
        }
    }
}

fn start<P: PrfProvider>(p: &P, server_name: &[u8]) -> Result<Hello<P>, Error> {
    let mut drawn = [0u8; 66];
    p.fill_random(&mut drawn).map_err(|_| Error::Provider)?;
    let (random, rest) = drawn.split_at(32);
    let (session_id, seed) = rest.split_at(32);
    let random: [u8; 32] = random.try_into().map_err(|_| Error::Provider)?;
    let session_id: [u8; 32] = session_id.try_into().map_err(|_| Error::Provider)?;
    let seed: [u8; 2] = seed.try_into().map_err(|_| Error::Provider)?;
    let mut public = [0u8; MAX_CLIENT_SHARE];
    let (share, public_len) = KeyShare::generate(p, NamedGroup::X25519, &mut public)?;
    let order_seed = u16::from_be_bytes(seed);
    let client_hello = encode_link_hello(&LinkHello {
        random: &random,
        session_id: &session_id,
        order_seed,
        server_name,
        share_group: NamedGroup::X25519.code(),
        share: public.get(..public_len).unwrap_or_default(),
        cookie: None,
    })
    .map_err(|_| Error::Config)?;
    let mut out = Vec::new();
    push_record(&mut out, ContentType::Handshake, 0x0301, &client_hello)?;
    Ok(Hello {
        out,
        first: client_hello,
        share,
        public,
        public_len,
        random,
        session_id,
        order_seed,
        rx: Vec::new(),
        hs: Vec::new(),
        ccs: 0,
    })
}

fn push_record(out: &mut Vec<u8>, t: ContentType, version: u16, msg: &[u8]) -> Result<(), Error> {
    if msg.len() > MAX_PLAINTEXT {
        return Err(Error::Config);
    }
    let len = u16::try_from(msg.len()).map_err(|_| Error::Config)?;
    let h = Header {
        content_type: t.code(),
        version,
        len,
    };
    out.extend_from_slice(&h.bytes());
    out.extend_from_slice(msg);
    Ok(())
}

enum Seen {
    More,
    Decide(Version),
}

fn record_wanted(rx: &[u8]) -> usize {
    if rx.len() < HEADER_LEN {
        HEADER_LEN - rx.len()
    } else {
        HEADER_LEN + usize::from(Header::read(rx).len) - rx.len()
    }
}

fn hello_input<P: PrfProvider, V: Authenticator<P>>(
    env: &Env<'_, '_, P, V>,
    mut h: Hello<P>,
    data: &[u8],
) -> (Link<P>, usize) {
    let mut used = 0;
    let mut at = record_start(&h.rx);
    // Bound: each pass takes at least one octet of `data`; `rx` stays within MAX_HELLO_INPUT.
    while used < data.len() {
        let want = record_wanted(h.rx.get(at..).unwrap_or_default());
        let n = want.min(data.len() - used);
        h.rx.extend_from_slice(data.get(used..used + n).unwrap_or_default());
        used += n;
        if h.rx.len() > MAX_HELLO_INPUT {
            let e = Error::Bound(AlertDescription::UnexpectedMessage, Bound::HandshakeMessage);
            return (fail_hello(h.out, e), used);
        }
        match seen(&mut h, at) {
            Ok(Seen::More) => {}
            Ok(Seen::Decide(v)) => return (decide(env, h, v), used),
            Err(e) => return (fail_hello(h.out, e), used),
        }
        if record_wanted(h.rx.get(at..).unwrap_or_default()) == 0 {
            at = h.rx.len();
        }
    }
    (Link::Hello(h), used)
}

fn record_start(rx: &[u8]) -> usize {
    let mut at = 0;
    // Bound: each pass moves past one whole record of at least HEADER_LEN octets.
    while rx.len() - at >= HEADER_LEN {
        let len = usize::from(Header::read(rx.get(at..).unwrap_or_default()).len);
        if at + HEADER_LEN + len > rx.len() {
            break;
        }
        at += HEADER_LEN + len;
    }
    at
}

fn alert_before_hello(interleaved: bool, fragment: &[u8]) -> Result<Seen, Error> {
    if interleaved {
        return Err(Error::Local(
            AlertDescription::UnexpectedMessage,
            Reason::UnexpectedRecord,
        ));
    }
    let [_, code] = *fragment else {
        return Err(Error::decode());
    };
    match AlertDescription::from_code(code) {
        AlertDescription::UserCanceled => Ok(Seen::More),
        d => Err(Error::Peer(d)),
    }
}

fn seen<P: PrfProvider>(h: &mut Hello<P>, at: usize) -> Result<Seen, Error> {
    let rec = h.rx.get(at..).unwrap_or_default();
    if rec.len() < HEADER_LEN {
        return Ok(Seen::More);
    }
    let header = Header::read(rec);
    let len = usize::from(header.len);
    let handshake = header.content_type == ContentType::Handshake.code();
    let ccs = header.content_type == ContentType::ChangeCipherSpec.code();
    let alert = header.content_type == ContentType::Alert.code();
    if !(handshake || ccs || alert) || len > MAX_PLAINTEXT {
        return Ok(Seen::Decide(Version::Tls13));
    }
    if rec.len() < HEADER_LEN + len {
        return Ok(Seen::More);
    }
    let fragment = rec.get(HEADER_LEN..).unwrap_or_default();
    if alert {
        return alert_before_hello(!h.hs.is_empty(), fragment);
    }
    if ccs {
        if !h.hs.is_empty() {
            return Err(Error::Local(
                AlertDescription::UnexpectedMessage,
                Reason::ChangeCipherSpec,
            ));
        }
        h.ccs += 1;
        let valid = fragment == [1] && h.ccs <= MAX_CHANGE_CIPHER_SPEC;
        return Ok(if valid {
            Seen::More
        } else {
            Seen::Decide(Version::Tls13)
        });
    }
    if fragment.is_empty() || h.hs.len() + fragment.len() > MAX_HANDSHAKE_MESSAGE + 4 {
        return Ok(Seen::Decide(Version::Tls13));
    }
    h.hs.extend_from_slice(fragment);
    let Some(msg) = first_message(&h.hs)? else {
        return Ok(Seen::More);
    };
    if msg.first().copied() != Some(messages::handshake_type::SERVER_HELLO) {
        return Ok(Seen::Decide(Version::Tls13));
    }
    let v = peek_version(msg.get(4..).unwrap_or_default());
    if matches!(v, Version::Retry) && msg.len() != h.hs.len() {
        return Err(Error::Local(
            AlertDescription::UnexpectedMessage,
            Reason::SplitAcrossKeyChange,
        ));
    }
    Ok(Seen::Decide(v))
}

const WARNING: u8 = 1;
const FATAL: u8 = 2;

fn alert_record(level: u8, a: AlertDescription) -> [u8; HEADER_LEN + 2] {
    [ContentType::Alert.code(), 3, 3, 0, 2, level, a.code()]
}

fn fail_hello<P: PrfProvider>(mut out: Vec<u8>, e: Error) -> Link<P> {
    if let Some(a) = e.alert() {
        out.extend_from_slice(&alert_record(FATAL, a));
    }
    Link::Failed(e, out)
}

fn offered(random: [u8; 32], session_id: [u8; 32], share_groups: &[u16]) -> Offered<'_> {
    Offered {
        random,
        session_id,
        suites: &SUITES_13,
        groups: &GROUPS,
        share_groups,
        extensions: &OFFERED_13,
    }
}

fn decide<P: PrfProvider, V: Authenticator<P>>(
    env: &Env<'_, '_, P, V>,
    h: Hello<P>,
    v: Version,
) -> Link<P> {
    match v {
        Version::Retry => retry(env, h),
        Version::Tls13 => {
            let shared = [NamedGroup::X25519.code()];
            let offer = hs_resume::offer_data(&offered(h.random, h.session_id, &shared));
            let state = hs_resume::first(h.first, [Some(h.share), None, None], offer);
            let sent = Sent {
                out: h.out,
                ccs: false,
                ccs_received: 0,
            };
            let mut c = conn_resume::connection(sent, state);
            let _ = c.input(env, &h.rx);
            Link::Tls13(c)
        }
        Version::Tls12 => {
            let offer = Offer12 {
                client_random: h.random,
                suites: &SUITES_12,
                groups: &GROUPS,
                schemes: &SCHEMES,
            };
            let mut c = Connection12::new(h.out, h.first, offer);
            let _ = c.input(env, &h.rx);
            Link::Tls12(c)
        }
    }
}

fn retry<P: PrfProvider, V: Authenticator<P>>(env: &Env<'_, '_, P, V>, mut h: Hello<P>) -> Link<P> {
    let mut out = core::mem::take(&mut h.out);
    let ccs_received = h.ccs;
    match retried(env, h, &mut out) {
        Ok(state) => {
            let sent = Sent {
                out,
                ccs: true,
                ccs_received,
            };
            Link::Tls13(conn_resume::connection(sent, state))
        }
        Err(e) => fail_hello(out, e),
    }
}

fn retried<P: PrfProvider, V: Authenticator<P>>(
    env: &Env<'_, '_, P, V>,
    h: Hello<P>,
    out: &mut Vec<u8>,
) -> Result<State<P>, Error> {
    let Hello {
        first: client_hello,
        share,
        public,
        public_len,
        random,
        session_id,
        order_seed,
        hs,
        ..
    } = h;
    let msg = first_message(&hs)?.ok_or_else(Error::decode)?;
    let hrr = messages::decode_server_hello(msg.get(4..).unwrap_or_default())?;
    let shared = [NamedGroup::X25519.code()];
    let mut offer = hs_resume::offer_data(&offered(random, session_id, &shared));
    let req = checks::check_hello_retry_request(&hs_resume::offer(&offer), &hrr)?;
    let Some(suite) = CipherSuite::from_code(req.cipher_suite) else {
        return Err(Error::illegal(Reason::CipherSuite));
    };
    let mut running = transcript::after_retry(env.p, suite.hash(), &client_hello, msg);
    let mut fresh = [0u8; MAX_CLIENT_SHARE];
    let (share, group, public) = match req.group {
        Some(code) => {
            let Some(g) = NamedGroup::from_code(code) else {
                return Err(Error::illegal(Reason::RetryGroup));
            };
            let (s, n) = KeyShare::generate(env.p, g, &mut fresh)?;
            hs_resume::share_only(&mut offer, code);
            (s, code, fresh.get(..n).unwrap_or_default())
        }
        None => (
            share,
            NamedGroup::X25519.code(),
            public.get(..public_len).unwrap_or_default(),
        ),
    };
    let ch2 = encode_link_hello(&LinkHello {
        random: &random,
        session_id: &session_id,
        order_seed,
        server_name: env.server.dns().unwrap_or_default(),
        share_group: group,
        share: public,
        cookie: req.cookie,
    })
    .map_err(|_| Error::Config)?;
    running.update(&ch2);
    out.extend_from_slice(&CCS_RECORD);
    push_record(out, ContentType::Handshake, TLS12, &ch2)?;
    let request = Retry {
        cipher_suite: req.cipher_suite,
        version: req.version,
        group: req.group,
    };
    Ok(hs_resume::retried(
        running,
        &request,
        [Some(share), None, None],
        offer,
    ))
}
