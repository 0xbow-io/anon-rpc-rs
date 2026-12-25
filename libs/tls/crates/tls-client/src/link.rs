pub mod hello;
mod leaf;
mod verify;

use alloc::vec::Vec;

use x509_verify::DateTime;

pub use leaf::LEAF_DIGEST_LEN;
pub use verify::LinkVerifier;

use crate::cache::MAX_NAME_LEN;
use crate::checks;
use crate::client::{Config, ServerName, Status};
use crate::codec::copy_prefix;
use crate::connection::resume::{self as conn_resume, Sent};
use crate::connection::{Connection, drop_front};
use crate::error::{AlertDescription, Error, Reason};
use crate::group::{KeyShare, MAX_CLIENT_SHARE, NamedGroup};
use crate::handshake::resume::{self as hs_resume, Offered, Retry};
use crate::handshake::{Env, State};
use crate::inbox::{
    FATAL, Inbox, Taken, Version, WARNING, alert_record, first_message, push_record,
};
use crate::messages::{self, TLS12, TLS13, extension_type as E};
use crate::prf::PrfProvider;
use crate::record::{ContentType, HEADER_LEN};
use crate::suite::CipherSuite;
use crate::tls12::connection::Connection12;
use crate::tls12::handshake::{Offer12, Schemes};
use crate::transcript;
use crate::verify::Authenticator;
use hello::{GROUPS, LinkHello, SCHEMES, SUITES_12, SUITES_13, encode_link_hello};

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
    inbox: Inbox,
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

impl<'c, P: PrfProvider, V: Authenticator<P>> LinkClient<'c, P, V> {
    pub fn new(provider: &'c P, config: LinkConfig<V>, server_name: &[u8]) -> Result<Self, Error> {
        let _dit = ecc_field::dit::Guard::set();
        if server_name.is_empty() || server_name.len() > MAX_NAME_LEN {
            return Err(Error::Config);
        }
        let mut name = [0u8; MAX_NAME_LEN];
        copy_prefix(&mut name, server_name);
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
                drop_front(&mut h.out, n);
            }
            Link::Tls13(c) => c.consume_output(n),
            Link::Tls12(c) => c.consume_output(n),
            Link::Failed(_, out) | Link::Closed(out) => {
                assert!(n <= out.len(), "consumes only what was output");
                drop_front(out, n);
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
        failure(&self.link)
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
        let _dit = ecc_field::dit::Guard::set();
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
        let (next, used) = hello_input(&env, h, data);
        self.link = next;
        let rest = data.get(used..).unwrap_or_default();
        let more = match &mut self.link {
            Link::Tls13(c) if !rest.is_empty() && c.error().is_none() => c.input(&env, rest)?,
            Link::Tls12(c) if !rest.is_empty() && c.error().is_none() => c.input(&env, rest)?,
            _ => 0,
        };
        match failure(&self.link) {
            Some(e) => Err(e),
            None => Ok(used + more),
        }
    }

    pub fn read(&mut self, out: &mut [u8]) -> Result<usize, Error> {
        let _dit = ecc_field::dit::Guard::set();
        match &mut self.link {
            Link::Tls13(c) => c.read(out),
            Link::Tls12(c) => c.read(out),
            Link::Failed(e, _) => Err(*e),
            Link::Hello(_) | Link::Closed(_) => Ok(0),
        }
    }

    pub fn write(&mut self, data: &[u8]) -> Result<usize, Error> {
        let _dit = ecc_field::dit::Guard::set();
        match &mut self.link {
            Link::Tls13(c) => c.write(self.provider, data),
            Link::Tls12(c) => c.write(data),
            Link::Failed(e, _) => Err(*e),
            Link::Hello(_) | Link::Closed(_) => Err(Error::Closed),
        }
    }

    pub fn close(&mut self) {
        let _dit = ecc_field::dit::Guard::set();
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

fn failure<P: PrfProvider>(state: &Link<P>) -> Option<Error> {
    match state {
        Link::Tls13(c) => c.error(),
        Link::Tls12(c) => c.error(),
        Link::Failed(e, _) => Some(*e),
        Link::Hello(_) | Link::Closed(_) => None,
    }
}

fn start<P: PrfProvider>(p: &P, server_name: &[u8]) -> Result<Hello<P>, Error> {
    assert!(ecc_field::dit::holds());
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
        inbox: Inbox::new(),
    })
}

fn hello_input<P: PrfProvider, V: Authenticator<P>>(
    env: &Env<'_, '_, P, V>,
    mut h: Hello<P>,
    data: &[u8],
) -> (Link<P>, usize) {
    assert!(ecc_field::dit::holds());
    let (taken, used) = h.inbox.take(data);
    let next = match taken {
        Taken::More => Link::Hello(h),
        Taken::Decide(v) => decide(env, h, v),
        Taken::Fail(e) => fail_hello(h.out, e),
    };
    (next, used)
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
            let _ = c.input(env, &h.inbox.rx);
            Link::Tls13(c)
        }
        Version::Tls12 => {
            let mut offer = Offer12::new(h.random, &SUITES_12, &GROUPS, Schemes::Link);
            offer.server_name = true;
            offer.status_request = true;
            let mut c = Connection12::new(h.out, h.first, offer);
            let _ = c.input(env, &h.inbox.rx);
            Link::Tls12(c)
        }
    }
}

fn retry<P: PrfProvider, V: Authenticator<P>>(env: &Env<'_, '_, P, V>, mut h: Hello<P>) -> Link<P> {
    let mut out = core::mem::take(&mut h.out);
    let ccs_received = h.inbox.ccs;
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

fn whole_message(hs: &[u8]) -> Result<&[u8], Error> {
    match first_message(hs)? {
        Some(msg) => Ok(msg),
        None => Err(Error::decode()),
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
        inbox,
        ..
    } = h;
    let msg = whole_message(&inbox.hs)?;
    let hrr = messages::decode_server_hello(msg.get(4..).unwrap_or_default())?;
    let shared = [NamedGroup::X25519.code()];
    let mut offer = hs_resume::offer_data(&offered(random, session_id, &shared));
    let req = checks::check_hello_retry_request(&hs_resume::offer(&offer), &hrr)?;
    let Some(chosen) = CipherSuite::from_code(req.cipher_suite) else {
        return Err(Error::illegal(Reason::CipherSuite));
    };
    let mut running = transcript::after_retry(env.p, chosen.hash(), &client_hello, msg);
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
    if conn_resume::room(out) < CCS_RECORD.len() + HEADER_LEN + ch2.len() {
        return Err(Error::BufferFull);
    }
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
