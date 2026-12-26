use alloc::vec;
use alloc::vec::Vec;

use crate::checks::{self, Offer, RetryRequest};
use crate::client::{Config, ServerName};
use crate::codec::Writer;
use crate::connection::Io;
use crate::error::{AlertDescription, Error, Reason};
use crate::group::{KeyShare, MAX_CLIENT_SHARE, MAX_KEY_SHARES, MAX_SHARED_SECRET, NamedGroup};
use crate::machine;
use crate::messages::{
    self, Chain, ClientHelloFields, KeyShareEntry, MAX_OFFERED_EXTENSIONS, Spans, extension_type,
    handshake_type as ht,
};
use crate::provider::Provider;
use crate::record::Protection;
use crate::schedule::{self, Secret};
use crate::suite::{CipherSuite, HashAlg};
use crate::transcript::{self, Transcript};
use crate::verify::{self, Authenticator};

pub(crate) const MAX_SUITES: usize = CipherSuite::ALL.len();
pub(crate) const MAX_GROUPS: usize = NamedGroup::ALL.len();

#[derive(Clone, Copy)]
pub(crate) struct OfferData {
    pub random: [u8; 32],
    pub session_id: [u8; 32],
    suites: [u16; MAX_SUITES],
    n_suites: usize,
    groups: [u16; MAX_GROUPS],
    n_groups: usize,
    share_groups: [u16; MAX_KEY_SHARES],
    n_shares: usize,
    extensions: [u16; MAX_OFFERED_EXTENSIONS],
    n_extensions: usize,
}

impl OfferData {
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `offers_spec` proves every index in range"
    )]
    fn offer(&self) -> Offer<'_> {
        Offer {
            session_id: &self.session_id,
            cipher_suites: &self.suites[..self.n_suites],
            versions: &[messages::TLS13],
            groups: &self.groups[..self.n_groups],
            key_share_groups: &self.share_groups[..self.n_shares],
            psk_count: 0,
            psk_modes: &[],
            extensions: &self.extensions[..self.n_extensions],
        }
    }
}

pub(crate) type Shares<P> = [Option<KeyShare<P>>; MAX_KEY_SHARES];

struct Publics {
    bytes: [[u8; MAX_CLIENT_SHARE]; MAX_KEY_SHARES],
    lens: [usize; MAX_KEY_SHARES],
}

impl Publics {
    const NONE: Self = Self {
        bytes: [[0; MAX_CLIENT_SHARE]; MAX_KEY_SHARES],
        lens: [0; MAX_KEY_SHARES],
    };

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `entry_spec` proves every index in range"
    )]
    fn entry(&self, offer: &OfferData, i: usize) -> KeyShareEntry<'_> {
        KeyShareEntry {
            group: offer.share_groups[i],
            key_exchange: &self.bytes[i][..self.lens[i]],
        }
    }
}

pub(crate) enum Prior<P: Provider> {
    First {
        client_hello: Vec<u8>,
        shares_at: Option<usize>,
    },
    Retried {
        transcript: Transcript<P::Hash>,
        request: RetryParams,
    },
}

#[derive(Clone, Copy)]
pub(crate) struct RetryParams {
    cipher_suite: u16,
    version: u16,
    group: Option<u16>,
}

pub(crate) struct WaitServerHello<P: Provider> {
    prior: Prior<P>,
    shares: Shares<P>,
    offer: OfferData,
}

pub(crate) struct Keys<P: Provider> {
    suite: CipherSuite,
    group: NamedGroup,
    transcript: Transcript<P::Hash>,
    handshake_secret: Secret,
    client_hs: Secret,
    server_hs: Secret,
    offer: OfferData,
    alpn: Option<usize>,
    certificate_requested: bool,
}

pub(crate) struct WaitCertificateVerify<P: Provider> {
    keys: Keys<P>,
    certificate: Vec<u8>,
    spans: Spans,
}

pub(crate) struct Connected {
    pub suite: CipherSuite,
    pub group: NamedGroup,
    pub client_app: Secret,
    pub server_app: Secret,
    pub exporter: Secret,
    pub alpn: Option<usize>,
    pub key_updates_sent: u64,
}

#[cfg_attr(
    target_pointer_width = "64",
    expect(
        clippy::large_enum_variant,
        reason = "a connection holds one state, and moves it once per message"
    )
)]
pub(crate) enum State<P: Provider> {
    WaitServerHello(WaitServerHello<P>),
    WaitEncryptedExtensions(Keys<P>),
    WaitCertificateOrRequest(Keys<P>),
    WaitCertificate(Keys<P>),
    WaitCertificateVerify(WaitCertificateVerify<P>),
    WaitFinished(Keys<P>),
    Connected(Connected),
}

pub(crate) struct Env<'x, 'c, P, V> {
    pub p: &'c P,
    pub config: &'x Config<'c, V>,
    pub server: ServerName<'x>,
    pub schemes: &'x [u16],
}

impl<P: Provider> State<P> {
    pub(crate) fn start<V: Authenticator<P>>(
        env: &Env<'_, '_, P, V>,
        io: &mut Io<P>,
        cached: Option<NamedGroup>,
    ) -> Result<Self, Error> {
        let (share_groups, n_shares) = groups_to_share(env.config, cached)?;
        let mut offer = offer_data(env, share_groups, n_shares)?;
        let mut publics = Publics::NONE;
        let shares = generate_shares(env.p, share_groups, n_shares, &mut publics)?;
        let (client_hello, shares_at) = encode_hello(env, &mut offer, &publics, None)?;
        io.send_plaintext_handshake(&client_hello, 0x0301)?;
        Ok(Self::WaitServerHello(WaitServerHello {
            prior: Prior::First {
                client_hello,
                shares_at: Some(shares_at),
            },
            shares,
            offer,
        }))
    }

    pub(crate) fn phase(&self) -> machine::Phase {
        match self {
            Self::WaitServerHello(s) => machine::Phase::WaitServerHello {
                retried: match s.prior {
                    Prior::First { .. } => false,
                    Prior::Retried { .. } => true,
                },
            },
            Self::WaitEncryptedExtensions(_) => machine::Phase::WaitEncryptedExtensions,
            Self::WaitCertificateOrRequest(_) => machine::Phase::WaitCertificateOrRequest,
            Self::WaitCertificate(_) => machine::Phase::WaitCertificate,
            Self::WaitCertificateVerify(_) => machine::Phase::WaitCertificateVerify,
            Self::WaitFinished(_) => machine::Phase::WaitFinished,
            Self::Connected(_) => machine::Phase::Connected,
        }
    }

    pub(crate) fn handle<V: Authenticator<P>>(
        self,
        env: &Env<'_, '_, P, V>,
        io: &mut Io<P>,
        msg: &[u8],
    ) -> Result<Self, Error> {
        let expected = machine::next(self.phase(), machine::received(msg))?;
        let next = self.dispatch(env, io, msg)?;
        assert!(
            next.phase() == expected,
            "appendix A.1 names the transition taken"
        );
        Ok(next)
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `dispatch_spec` proves every index in range"
    )]
    fn dispatch<V: Authenticator<P>>(
        self,
        env: &Env<'_, '_, P, V>,
        io: &mut Io<P>,
        msg: &[u8],
    ) -> Result<Self, Error> {
        match self {
            Self::WaitServerHello(s) => server_hello(s, env, io, msg),
            Self::WaitEncryptedExtensions(k) => encrypted_extensions(k, env, msg),
            Self::WaitCertificateOrRequest(k) => {
                if msg[0] == ht::CERTIFICATE_REQUEST {
                    certificate_request(k, msg)
                } else {
                    certificate(k, msg)
                }
            }
            Self::WaitCertificate(k) => certificate(k, msg),
            Self::WaitCertificateVerify(s) => certificate_verify(s, env, msg),
            Self::WaitFinished(k) => finished(k, env, io, msg),
            Self::Connected(_) => Err(Error::unexpected()),
        }
    }
}

fn offer_is_valid<V>(config: &Config<'_, V>) -> bool {
    !config.cipher_suites.is_empty()
        && config.cipher_suites.len() <= MAX_SUITES
        && !config.groups.is_empty()
        && config.groups.len() <= MAX_GROUPS
        && distinct(config.groups)
        && !config.key_shares.is_empty()
        && config.key_shares.len() <= MAX_KEY_SHARES
        && distinct(config.key_shares)
        && all_in(config.key_shares, config.groups)
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `distinct_spec` proves every index in range"
)]
fn distinct(groups: &[NamedGroup]) -> bool {
    let mut i = 0;
    // Bound: one pass per group, at most MAX_GROUPS.
    while i < groups.len() && !groups[..i].contains(&groups[i]) {
        i += 1;
    }
    i == groups.len()
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `all_in_spec` proves every index in range"
)]
fn all_in(some: &[NamedGroup], all: &[NamedGroup]) -> bool {
    let mut i = 0;
    // Bound: one pass per group, at most MAX_GROUPS.
    while i < some.len() && all.contains(&some[i]) {
        i += 1;
    }
    i == some.len()
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `groups_to_share_spec` proves every index in range"
)]
fn groups_to_share<V>(
    config: &Config<'_, V>,
    cached: Option<NamedGroup>,
) -> Result<([NamedGroup; MAX_KEY_SHARES], usize), Error> {
    if !offer_is_valid(config) {
        return Err(Error::Config);
    }
    let mut out = [config.groups[0]; MAX_KEY_SHARES];
    if let Some(g) = cached
        && config.groups.contains(&g)
    {
        out[0] = g;
        return Ok((out, 1));
    }
    let n = shared_in_order(config.groups, config.key_shares, &mut out);
    Ok((out, n))
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `shared_in_order_spec` proves every index in range"
)]
fn shared_in_order(
    groups: &[NamedGroup],
    key_shares: &[NamedGroup],
    out: &mut [NamedGroup; MAX_KEY_SHARES],
) -> usize {
    let mut n = 0;
    let mut i = 0;
    // Bound: one pass per group, at most MAX_GROUPS.
    while i < groups.len() && n < MAX_KEY_SHARES {
        if key_shares.contains(&groups[i]) {
            out[n] = groups[i];
            n += 1;
        }
        i += 1;
    }
    n
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `offer_data_spec` proves every index in range"
)]
fn offer_data<P: Provider, V: Authenticator<P>>(
    env: &Env<'_, '_, P, V>,
    share_groups: [NamedGroup; MAX_KEY_SHARES],
    n_shares: usize,
) -> Result<OfferData, Error> {
    let mut offer = OfferData {
        random: [0; 32],
        session_id: [0; 32],
        suites: [0; MAX_SUITES],
        n_suites: env.config.cipher_suites.len(),
        groups: [0; MAX_GROUPS],
        n_groups: env.config.groups.len(),
        share_groups: [0; MAX_KEY_SHARES],
        n_shares,
        extensions: [0; MAX_OFFERED_EXTENSIONS],
        n_extensions: 0,
    };
    if env.p.fill_random(&mut offer.random).is_err() {
        return Err(Error::Provider);
    }
    if env.p.fill_random(&mut offer.session_id).is_err() {
        return Err(Error::Provider);
    }
    write_suites(env.config.cipher_suites, &mut offer.suites);
    write_codes(env.config.groups, &mut offer.groups);
    write_codes(&share_groups[..n_shares], &mut offer.share_groups);
    Ok(offer)
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `write_suites_spec` proves every index in range"
)]
fn write_suites(suites: &[CipherSuite], out: &mut [u16]) {
    let mut i = 0;
    // Bound: one pass per configured suite, at most MAX_SUITES.
    while i < suites.len() {
        out[i] = suites[i].code();
        i += 1;
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `write_codes_spec` proves every index in range"
)]
fn write_codes(groups: &[NamedGroup], out: &mut [u16]) {
    let mut i = 0;
    // Bound: one pass per group, at most MAX_GROUPS.
    while i < groups.len() {
        out[i] = groups[i].code();
        i += 1;
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `generate_shares_spec` proves every index in range"
)]
fn generate_shares<P: Provider>(
    p: &P,
    groups: [NamedGroup; MAX_KEY_SHARES],
    n: usize,
    publics: &mut Publics,
) -> Result<Shares<P>, Error> {
    let mut shares = [None, None, None];
    let mut failed = None;
    let mut i = 0;
    // Bound: one pass per share, at most MAX_KEY_SHARES.
    while failed.is_none() && i < n {
        match KeyShare::generate(p, groups[i], &mut publics.bytes[i]) {
            Ok((share, len)) => {
                shares[i] = Some(share);
                publics.lens[i] = len;
            }
            Err(e) => failed = Some(e),
        }
        i += 1;
    }
    match failed {
        Some(e) => Err(e),
        None => Ok(shares),
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `encode_hello_spec` proves every index in range"
)]
fn encode_hello<P: Provider, V: Authenticator<P>>(
    env: &Env<'_, '_, P, V>,
    offer: &mut OfferData,
    publics: &Publics,
    cookie: Option<&[u8]>,
) -> Result<(Vec<u8>, usize), Error> {
    let entries = [
        publics.entry(offer, 0),
        publics.entry(offer, 1),
        publics.entry(offer, 2),
    ];
    let fields = ClientHelloFields {
        random: &offer.random,
        session_id: &offer.session_id,
        cipher_suites: &offer.suites[..offer.n_suites],
        server_name: env.server.dns(),
        groups: &offer.groups[..offer.n_groups],
        key_shares: &entries[..offer.n_shares],
        signature_schemes: &verify::OFFERED_SCHEMES,
        alpn: env.config.alpn,
        cookie,
    };
    let (extensions, n_extensions) = messages::offered_extensions(&fields);
    let mut buf = vec![0u8; messages::client_hello_room(&fields)];
    let mut w = Writer::new(&mut buf);
    let Ok(shares_at) = messages::encode_client_hello(&mut w, &fields) else {
        return Err(Error::Config);
    };
    let n = w.len();
    buf.truncate(n);
    offer.extensions = extensions;
    offer.n_extensions = n_extensions;
    Ok((buf, shares_at))
}

pub(crate) fn protection<P: Provider>(
    p: &P,
    cipher_suite: CipherSuite,
    secret: &Secret,
) -> Result<Protection<P::RecordKey>, Error> {
    let keys = schedule::traffic_keys(p, cipher_suite, secret);
    Protection::new(p, cipher_suite, &keys)
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `server_hello_retry_spec` proves every index in range"
)]
#[inline(never)]
fn server_hello<P: Provider, V: Authenticator<P>>(
    s: WaitServerHello<P>,
    env: &Env<'_, '_, P, V>,
    io: &mut Io<P>,
    msg: &[u8],
) -> Result<State<P>, Error> {
    let sh = messages::decode_server_hello(&msg[4..])?;
    if sh.retry {
        return hello_retry_request(s, env, io, msg, &sh);
    }
    let retry = match &s.prior {
        Prior::First { .. } => None,
        Prior::Retried { request, .. } => Some(RetryRequest {
            cipher_suite: request.cipher_suite,
            version: request.version,
            group: request.group,
            cookie: None,
        }),
    };
    let sel = checks::check_server_hello(&s.offer.offer(), retry, &sh)?;
    let Some(cipher_suite) = CipherSuite::from_code(sel.cipher_suite) else {
        return Err(Error::illegal(Reason::CipherSuite));
    };
    let Some((code, server_share)) = sel.key_share else {
        return Err(Error::Local(
            AlertDescription::MissingExtension,
            Reason::MissingKeyShare,
        ));
    };
    let Some(share) = take_share(s.shares, code) else {
        return Err(Error::illegal(Reason::KeyShareGroup));
    };
    let named = share.group();
    let alg = cipher_suite.hash();
    let mut running = match s.prior {
        Prior::First { client_hello, .. } => transcript::start(env.p, alg, &client_hello),
        Prior::Retried {
            transcript: after_retry,
            ..
        } => after_retry,
    };
    assert!(running.alg() == alg, "the retry fixed the suite");
    running.update(msg);
    let handshake_secret = agree(env.p, alg, share, server_share)?;
    let (client_hs, server_hs) =
        install_handshake_keys(env.p, io, cipher_suite, &handshake_secret, &running)?;
    Ok(State::WaitEncryptedExtensions(Keys {
        suite: cipher_suite,
        group: named,
        transcript: running,
        handshake_secret,
        client_hs,
        server_hs,
        offer: s.offer,
        alpn: None,
        certificate_requested: false,
    }))
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `take_share_spec` proves every index in range"
)]
fn take_share<P: Provider>(mut shares: Shares<P>, code: u16) -> Option<KeyShare<P>> {
    let mut i = 0;
    // Bound: one pass per share, at most MAX_KEY_SHARES.
    while i < MAX_KEY_SHARES && !is_for(shares[i].as_ref(), code) {
        i += 1;
    }
    if i < MAX_KEY_SHARES {
        shares[i].take()
    } else {
        None
    }
}

fn is_for<P: Provider>(share: Option<&KeyShare<P>>, code: u16) -> bool {
    match share {
        Some(s) => s.group().code() == code,
        None => false,
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `handshake_agree_spec` proves every index in range"
)]
fn agree<P: Provider>(
    p: &P,
    alg: HashAlg,
    share: KeyShare<P>,
    server_share: &[u8],
) -> Result<Secret, Error> {
    let mut ss = [0u8; MAX_SHARED_SECRET];
    let n = share.agree(server_share, &mut ss)?;
    let early = schedule::early_secret(p, alg, None);
    let secret = schedule::handshake_secret(p, alg, &early, &ss[..n]);
    ct_wipe::Wipe::wipe(&mut ss);
    Ok(secret)
}

fn install_handshake_keys<P: Provider>(
    p: &P,
    io: &mut Io<P>,
    cipher_suite: CipherSuite,
    handshake_secret: &Secret,
    running: &Transcript<P::Hash>,
) -> Result<(Secret, Secret), Error> {
    let alg = cipher_suite.hash();
    let h = running.current();
    let client_hs =
        schedule::derive_secret_from_hash(p, alg, handshake_secret, b"c hs traffic", h.as_bytes());
    let server_hs =
        schedule::derive_secret_from_hash(p, alg, handshake_secret, b"s hs traffic", h.as_bytes());
    let read = protection(p, cipher_suite, &server_hs)?;
    let write = protection(p, cipher_suite, &client_hs)?;
    io.install_read(read);
    io.install_write(write);
    Ok((client_hs, server_hs))
}

#[inline(never)]
fn hello_retry_request<P: Provider, V: Authenticator<P>>(
    s: WaitServerHello<P>,
    env: &Env<'_, '_, P, V>,
    io: &mut Io<P>,
    msg: &[u8],
    hrr: &messages::ServerHello<'_>,
) -> Result<State<P>, Error> {
    let Prior::First {
        client_hello,
        shares_at,
    } = s.prior
    else {
        return Err(Error::Local(
            AlertDescription::UnexpectedMessage,
            Reason::SecondRetry,
        ));
    };
    let Some(shares_at) = shares_at else {
        return Err(Error::Local(
            AlertDescription::UnexpectedMessage,
            Reason::UnexpectedMessage,
        ));
    };
    let req = checks::check_hello_retry_request(&s.offer.offer(), hrr)?;
    let Some(cipher_suite) = CipherSuite::from_code(req.cipher_suite) else {
        return Err(Error::illegal(Reason::CipherSuite));
    };
    let mut running = transcript::after_retry(env.p, cipher_suite.hash(), &client_hello, msg);
    let mut next = s.offer;
    let mut publics = Publics::NONE;
    let shares = if let Some(code) = req.group {
        let Some(g) = NamedGroup::from_code(code) else {
            return Err(Error::illegal(Reason::RetryGroup));
        };
        next.share_groups[0] = code;
        next.n_shares = 1;
        generate_shares(env.p, [g; MAX_KEY_SHARES], 1, &mut publics)?
    } else {
        copy_publics(&client_hello, shares_at, &s.offer, &mut publics);
        s.shares
    };
    let (ch2, _) = encode_hello(env, &mut next, &publics, req.cookie)?;
    running.update(&ch2);
    io.send_change_cipher_spec()?;
    io.send_plaintext_handshake(&ch2, messages::TLS12)?;
    Ok(State::WaitServerHello(WaitServerHello {
        prior: Prior::Retried {
            transcript: running,
            request: RetryParams {
                cipher_suite: req.cipher_suite,
                version: req.version,
                group: req.group,
            },
        },
        shares,
        offer: next,
    }))
}

#[expect(
    clippy::indexing_slicing,
    reason = "each index is tested in range just before it"
)]
fn copy_publics(client_hello: &[u8], shares_at: usize, offer: &OfferData, publics: &mut Publics) {
    let mut at = shares_at;
    let mut i = 0;
    let mut fits = true;
    // Bound: each pass copies one of at most MAX_KEY_SHARES shares or ends the loop.
    while fits && i < offer.n_shares {
        fits = i < MAX_KEY_SHARES && at + 4 <= client_hello.len();
        if fits {
            let n = (usize::from(client_hello[at + 2]) << 8) | usize::from(client_hello[at + 3]);
            fits = n <= MAX_CLIENT_SHARE && at + 4 + n <= client_hello.len();
            if fits {
                publics.bytes[i][..n].copy_from_slice(&client_hello[at + 4..at + 4 + n]);
                publics.lens[i] = n;
                at += 4 + n;
                i += 1;
            }
        }
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `encrypted_extensions_spec` proves every index in range"
)]
#[inline(never)]
fn encrypted_extensions<P: Provider, V: Authenticator<P>>(
    mut k: Keys<P>,
    env: &Env<'_, '_, P, V>,
    msg: &[u8],
) -> Result<State<P>, Error> {
    let ee = messages::decode_encrypted_extensions(&msg[4..])?;
    let chosen = checks::check_encrypted_extensions(&k.offer.offer(), None, ee)?;
    if let Some(p) = chosen {
        let Some(i) = position(env.config.alpn, p) else {
            return Err(Error::illegal(Reason::ApplicationProtocol));
        };
        k.alpn = Some(i);
    }
    k.transcript.update(msg);
    Ok(State::WaitCertificateOrRequest(k))
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `position_spec` proves every index in range"
)]
pub(crate) fn position<T: AsRef<[u8]>>(list: &[T], name: &[u8]) -> Option<usize> {
    let mut i = 0;
    // Bound: one pass per configured protocol, at most MAX_ALPN_PROTOCOLS.
    while i < list.len() && list[i].as_ref() != name {
        i += 1;
    }
    if i < list.len() { Some(i) } else { None }
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `certificate_request_spec` proves every index in range"
)]
#[inline(never)]
fn certificate_request<P: Provider>(mut k: Keys<P>, msg: &[u8]) -> Result<State<P>, Error> {
    let cr = messages::decode_certificate_request(&msg[4..])?;
    if !cr.context.is_empty() {
        return Err(Error::illegal(Reason::RequestContext));
    }
    if cr
        .extensions
        .find(extension_type::SIGNATURE_ALGORITHMS)
        .is_none()
    {
        return Err(Error::Local(
            AlertDescription::MissingExtension,
            Reason::MissingSignatureAlgorithms,
        ));
    }
    k.certificate_requested = true;
    k.transcript.update(msg);
    Ok(State::WaitCertificate(k))
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `certificate_spec` proves every index in range"
)]
#[inline(never)]
fn certificate<P: Provider>(mut k: Keys<P>, msg: &[u8]) -> Result<State<P>, Error> {
    let cert = messages::decode_certificate(&msg[4..], k.offer.offer().extensions)?;
    if !cert.context.is_empty() {
        return Err(Error::illegal(Reason::RequestContext));
    }
    if cert.chain.is_empty() {
        return Err(Error::Local(
            AlertDescription::DecodeError,
            Reason::NoCertificate,
        ));
    }
    if cert.unoffered_extension {
        return Err(Error::Local(
            AlertDescription::UnsupportedExtension,
            Reason::UnofferedExtension,
        ));
    }
    let spans = cert.chain.spans();
    k.transcript.update(msg);
    Ok(State::WaitCertificateVerify(WaitCertificateVerify {
        keys: k,
        certificate: msg[4..].to_vec(),
        spans,
    }))
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `certificate_verify_spec` proves every index in range"
)]
#[inline(never)]
fn certificate_verify<P: Provider, V: Authenticator<P>>(
    s: WaitCertificateVerify<P>,
    env: &Env<'_, '_, P, V>,
    msg: &[u8],
) -> Result<State<P>, Error> {
    let mut k = s.keys;
    let cv = messages::decode_certificate_verify(&msg[4..])?;
    let chain = Chain::new(&s.certificate, &s.spans);
    let verifier = &env.config.verifier;
    let key = verifier.authenticate(env.p, &chain, env.server, env.config.time)?;
    let h = k.transcript.current();
    verify::check_certificate_verify(
        env.p,
        env.schemes,
        &key,
        cv.scheme,
        cv.signature,
        h.as_bytes(),
    )?;
    k.transcript.update(msg);
    Ok(State::WaitFinished(k))
}

const EMPTY_CERTIFICATE: [u8; 8] = [ht::CERTIFICATE, 0, 0, 4, 0, 0, 0, 0];

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `finished_spec` proves every index in range"
)]
#[inline(never)]
fn finished<P: Provider, V: Authenticator<P>>(
    mut k: Keys<P>,
    env: &Env<'_, '_, P, V>,
    io: &mut Io<P>,
    msg: &[u8],
) -> Result<State<P>, Error> {
    let alg = k.suite.hash();
    let received = messages::decode_finished(&msg[4..], alg.len())?;
    let h = k.transcript.current();
    let expected = schedule::verify_data_from_hash(env.p, alg, &k.server_hs, h.as_bytes());
    if !schedule::ct_equal(expected.as_bytes(), received) {
        return Err(Error::Local(
            AlertDescription::DecryptError,
            Reason::Finished,
        ));
    }
    k.transcript.update(msg);
    let connected = application_secrets(env.p, &k);
    let read = protection(env.p, k.suite, &connected.server_app)?;
    let write = protection(env.p, k.suite, &connected.client_app)?;
    io.install_read(read);
    io.send_change_cipher_spec()?;
    if k.certificate_requested {
        k.transcript.update(&EMPTY_CERTIFICATE);
        io.send_handshake(&EMPTY_CERTIFICATE)?;
    }
    let h = k.transcript.current();
    let verify_data = schedule::verify_data_from_hash(env.p, alg, &k.client_hs, h.as_bytes());
    let mut fin = [0u8; 4 + crate::suite::MAX_HASH_LEN];
    fin[0] = ht::FINISHED;
    fin[3] = alg.len_u8();
    fin[4..4 + alg.len()].copy_from_slice(verify_data.as_bytes());
    io.send_handshake(&fin[..4 + alg.len()])?;
    io.install_write(write);
    Ok(State::Connected(connected))
}

fn application_secrets<P: Provider>(p: &P, k: &Keys<P>) -> Connected {
    let alg = k.suite.hash();
    let h = k.transcript.current();
    let master = schedule::master_secret(p, alg, &k.handshake_secret);
    Connected {
        suite: k.suite,
        group: k.group,
        client_app: schedule::derive_secret_from_hash(
            p,
            alg,
            &master,
            b"c ap traffic",
            h.as_bytes(),
        ),
        server_app: schedule::derive_secret_from_hash(
            p,
            alg,
            &master,
            b"s ap traffic",
            h.as_bytes(),
        ),
        exporter: schedule::derive_secret_from_hash(p, alg, &master, b"exp master", h.as_bytes()),
        alpn: k.alpn,
        key_updates_sent: 0,
    }
}

pub(crate) mod resume;
