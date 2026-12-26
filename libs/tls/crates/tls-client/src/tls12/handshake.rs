use alloc::vec::Vec;

use ct_wipe::Wipe;

use super::messages::{self as m12, HANDSHAKE_HEADER_LEN, handshake_type as ht12};
use super::{CipherSuite12, MAX_KEY_BLOCK, server_key_exchange_scheme, signer_of};
use crate::checks::DOWNGRADE_SENTINELS;
use crate::codec::copy_prefix;
use crate::error::{AlertDescription, Error, Reason};
use crate::group::{KeyShare, MAX_CLIENT_SHARE, MAX_SHARED_SECRET, NamedGroup};
use crate::handshake::Env;
use crate::messages::{self, Chain, Spans, TLS12, handshake_type as ht};
use crate::prf::{self, MASTER_SECRET_LEN, PrfProvider, RANDOM_LEN, VERIFY_DATA_LEN};
use crate::provider::Provider;
use crate::schedule::ct_equal;
use crate::transcript::{self, Transcript};
use crate::verify::Authenticator;

pub(crate) const MAX_SUITES_12: usize = CipherSuite12::ALL.len();
pub(crate) const MAX_GROUPS_12: usize = 3;

#[derive(Clone, Copy)]
pub(crate) enum Schemes {
    Offered,
    Link,
}

impl Schemes {
    fn contains(self, scheme: u16) -> bool {
        match self {
            Self::Offered => crate::verify::OFFERED_SCHEMES.contains(&scheme),
            Self::Link => crate::link::hello::SCHEMES.contains(&scheme),
        }
    }
}

#[derive(Clone, Copy)]
pub(crate) struct Offer12 {
    pub client_random: [u8; RANDOM_LEN],
    suites: [u16; MAX_SUITES_12],
    n_suites: usize,
    groups: [u16; MAX_GROUPS_12],
    n_groups: usize,
    pub schemes: Schemes,
    pub server_name: bool,
    pub status_request: bool,
}

impl Offer12 {
    pub(crate) fn new(
        client_random: [u8; RANDOM_LEN],
        suites: &[u16],
        groups: &[u16],
        schemes: Schemes,
    ) -> Self {
        assert!(suites.len() <= MAX_SUITES_12, "the suites fit the offer");
        assert!(groups.len() <= MAX_GROUPS_12, "the groups fit the offer");
        let mut offer = Self {
            client_random,
            suites: [0; MAX_SUITES_12],
            n_suites: suites.len(),
            groups: [0; MAX_GROUPS_12],
            n_groups: groups.len(),
            schemes,
            server_name: false,
            status_request: false,
        };
        copy_prefix(&mut offer.suites, suites);
        copy_prefix(&mut offer.groups, groups);
        offer
    }

    pub(crate) fn suites(&self) -> &[u16] {
        self.suites.get(..self.n_suites).unwrap_or_default()
    }

    fn groups(&self) -> &[u16] {
        self.groups.get(..self.n_groups).unwrap_or_default()
    }
}

pub(crate) struct Base<P: Provider> {
    pub suite: CipherSuite12,
    transcript: Transcript<P::Hash>,
    client_random: [u8; RANDOM_LEN],
    server_random: [u8; RANDOM_LEN],
    status_acked: bool,
    alpn: Option<usize>,
}

pub(crate) struct WaitKeyExchange<P: Provider> {
    base: Base<P>,
    certificate: Vec<u8>,
    spans: Spans,
    status_pending: bool,
}

pub(crate) struct Wiped<const N: usize> {
    bytes: [u8; N],
    len: usize,
}

impl<const N: usize> Drop for Wiped<N> {
    fn drop(&mut self) {
        self.bytes.wipe();
    }
}

impl<const N: usize> Wiped<N> {
    fn get(&self) -> &[u8] {
        self.bytes.get(..self.len).unwrap_or_default()
    }
}

pub(crate) const MAX_ECDHE_SHARE: usize = 97;

pub(crate) struct WaitDone<P: Provider> {
    base: Base<P>,
    group: NamedGroup,
    public: [u8; MAX_ECDHE_SHARE],
    public_len: usize,
    pre_master: Wiped<MAX_SHARED_SECRET>,
    certificate_requested: bool,
}

pub(crate) struct WaitFinished<P: Provider> {
    base: Base<P>,
    group: NamedGroup,
    master: Wiped<MASTER_SECRET_LEN>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Connected12 {
    pub suite: CipherSuite12,
    pub group: NamedGroup,
    pub alpn: Option<usize>,
}

pub(crate) enum State12<P: Provider> {
    WaitServerHello(Vec<u8>),
    WaitCertificate(Base<P>),
    WaitKeyExchange(WaitKeyExchange<P>),
    WaitDoneOrRequest(WaitDone<P>),
    WaitDone(WaitDone<P>),
    WaitChangeCipherSpec(WaitFinished<P>),
    WaitFinished(WaitFinished<P>),
    Connected(Connected12),
}

pub(crate) struct KeyBlock {
    pub bytes: [u8; MAX_KEY_BLOCK],
    pub suite: CipherSuite12,
}

impl Drop for KeyBlock {
    fn drop(&mut self) {
        self.bytes.wipe();
    }
}

impl KeyBlock {
    fn part(&self, i: usize) -> &[u8] {
        let k = self.suite.aead().key_len();
        let v = self.suite.fixed_iv_len();
        let (start, len) = match i {
            0 => (0, k),
            1 => (k, k),
            2 => (2 * k, v),
            3 => (2 * k + v, v),
            _ => (2 * k + 2 * v, self.suite.explicit_nonce_len()),
        };
        self.bytes.get(start..start + len).unwrap_or_default()
    }

    pub fn client_key(&self) -> &[u8] {
        self.part(0)
    }

    pub fn server_key(&self) -> &[u8] {
        self.part(1)
    }

    pub fn client_iv(&self) -> &[u8] {
        self.part(2)
    }

    pub fn server_iv(&self) -> &[u8] {
        self.part(3)
    }

    pub fn explicit_nonce_base(&self) -> &[u8] {
        self.part(4)
    }
}

pub(crate) struct Flight {
    pub before_ccs: Vec<u8>,
    pub finished: [u8; HANDSHAKE_HEADER_LEN + VERIFY_DATA_LEN],
    pub keys: KeyBlock,
}

fn unexpected() -> Error {
    Error::unexpected()
}

fn illegal(r: Reason) -> Error {
    Error::illegal(r)
}

pub(crate) fn server_hello<P: PrfProvider>(
    p: &P,
    offer: &Offer12,
    alpn: &[&[u8]],
    client_hello: &[u8],
    msg: &[u8],
) -> Result<State12<P>, Error> {
    let Some(body) = msg.get(4..) else {
        return Err(unexpected());
    };
    let sh = m12::decode_server_hello(body)?;
    if sh.legacy_version != TLS12 {
        return Err(Error::Local(
            AlertDescription::ProtocolVersion,
            Reason::Version,
        ));
    }
    let tail = sh.random.get(24..32).unwrap_or_default();
    if DOWNGRADE_SENTINELS[0].as_slice() == tail || DOWNGRADE_SENTINELS[1].as_slice() == tail {
        return Err(illegal(Reason::Version));
    }
    let Some(suite) = CipherSuite12::from_code(sh.cipher_suite) else {
        return Err(illegal(Reason::CipherSuite));
    };
    if !offer.suites().contains(&sh.cipher_suite) {
        return Err(illegal(Reason::CipherSuite));
    }
    if sh.compression != 0 {
        return Err(illegal(Reason::Compression));
    }
    let alpn = check_extensions(sh.extensions, offer, alpn)?;
    let mut server_random = [0u8; RANDOM_LEN];
    server_random.copy_from_slice(sh.random);
    let mut running = transcript::start(p, suite.hash(), client_hello);
    running.update(msg);
    Ok(State12::WaitCertificate(Base {
        suite,
        transcript: running,
        client_random: offer.client_random,
        server_random,
        status_acked: sh.extensions.status_request,
        alpn,
    }))
}

fn empty_renegotiation(info: &[u8]) -> bool {
    info.len() == 1 && info.first().copied().unwrap_or_default() == 0
}

fn check_extensions(
    e: m12::ServerHelloExtensions<'_>,
    offer: &Offer12,
    alpn: &[&[u8]],
) -> Result<Option<usize>, Error> {
    if (e.server_name && !offer.server_name) || (e.status_request && !offer.status_request) {
        return Err(m12::unsupported());
    }
    if !e.extended_master_secret {
        return Err(Error::Local(
            AlertDescription::HandshakeFailure,
            Reason::ExtendedMasterSecret,
        ));
    }
    if let Some(info) = e.renegotiation_info
        && !empty_renegotiation(info)
    {
        return Err(Error::Local(
            AlertDescription::HandshakeFailure,
            Reason::Renegotiation,
        ));
    }
    if let Some(formats) = e.ec_point_formats {
        let mut r = crate::codec::Reader::new(formats);
        let list = r.vector(1, 1, 255)?;
        r.finish()?;
        if !list.contains(&m12::UNCOMPRESSED) {
            return Err(illegal(Reason::PointFormat));
        }
    }
    match e.alpn {
        Some(data) => match chosen_protocol(data, alpn) {
            Ok(i) => Ok(Some(i)),
            Err(e) => Err(e),
        },
        None => Ok(None),
    }
}

fn chosen_protocol(data: &[u8], offered: &[&[u8]]) -> Result<usize, Error> {
    if offered.is_empty() {
        return Err(m12::unsupported());
    }
    let mut r = crate::codec::Reader::new(data);
    let mut list = crate::codec::Reader::new(r.vector(2, 2, 0xffff)?);
    r.finish()?;
    let name = list.vector(1, 1, 255)?;
    if !list.is_empty() {
        return Err(illegal(Reason::ApplicationProtocol));
    }
    let Some(i) = crate::handshake::position(offered, name) else {
        return Err(illegal(Reason::ApplicationProtocol));
    };
    Ok(i)
}

pub(crate) fn certificate<P: PrfProvider>(mut b: Base<P>, msg: &[u8]) -> Result<State12<P>, Error> {
    let Some(body) = msg.get(4..) else {
        return Err(unexpected());
    };
    let certificate = m12::to_tls13_certificate(body)?;
    let cert = messages::decode_certificate(&certificate, &[])?;
    if cert.chain.is_empty() {
        return Err(Error::Local(
            AlertDescription::DecodeError,
            Reason::NoCertificate,
        ));
    }
    let spans = cert.chain.spans();
    b.transcript.update(msg);
    let status_pending = b.status_acked;
    Ok(State12::WaitKeyExchange(WaitKeyExchange {
        base: b,
        certificate,
        spans,
        status_pending,
    }))
}

pub(crate) fn certificate_status<P: PrfProvider>(
    mut s: WaitKeyExchange<P>,
    msg: &[u8],
) -> Result<State12<P>, Error> {
    if !s.status_pending {
        return Err(unexpected());
    }
    let Some(body) = msg.get(4..) else {
        return Err(unexpected());
    };
    m12::decode_certificate_status(body)?;
    s.base.transcript.update(msg);
    s.status_pending = false;
    Ok(State12::WaitKeyExchange(s))
}

fn signed_content(b: &Base<impl Provider>, params: &[u8]) -> Vec<u8> {
    let mut content = Vec::new();
    content.extend_from_slice(&b.client_random);
    content.extend_from_slice(&b.server_random);
    content.extend_from_slice(params);
    content
}

pub(crate) fn server_key_exchange<P: PrfProvider, V: Authenticator<P>>(
    s: WaitKeyExchange<P>,
    env: &Env<'_, '_, P, V>,
    offer: &Offer12,
    msg: &[u8],
) -> Result<State12<P>, Error> {
    let mut b = s.base;
    let Some(body) = msg.get(4..) else {
        return Err(unexpected());
    };
    let ske = m12::decode_server_key_exchange(body)?;
    let Some(named) = NamedGroup::from_code(ske.group) else {
        return Err(illegal(Reason::KeyShareGroup));
    };
    if !offer.groups().contains(&ske.group) || named.parts().mlkem.is_some() {
        return Err(illegal(Reason::KeyShareGroup));
    }
    let chain = Chain::new(&s.certificate, &s.spans);
    let key = env
        .config
        .verifier
        .authenticate(env.p, &chain, env.server, env.config.time)?;
    if !offer.schemes.contains(ske.scheme) || signer_of(ske.scheme) != Some(b.suite.signer()) {
        return Err(illegal(Reason::SignatureScheme));
    }
    let Some(scheme) = server_key_exchange_scheme(ske.scheme, &key) else {
        return Err(illegal(Reason::SignatureScheme));
    };
    let content = signed_content(&b, ske.params);
    if !env.p.verify(scheme, key.octets(), &content, ske.signature) {
        return Err(Error::Local(
            AlertDescription::DecryptError,
            Reason::Signature,
        ));
    }
    b.transcript.update(msg);
    agree(env.p, b, named, ske.point)
}

fn agree<P: PrfProvider>(
    p: &P,
    base: Base<P>,
    named: NamedGroup,
    point: &[u8],
) -> Result<State12<P>, Error> {
    let mut drawn = [0u8; MAX_CLIENT_SHARE];
    let (share, public_len) = KeyShare::generate(p, named, &mut drawn)?;
    assert!(
        public_len <= MAX_ECDHE_SHARE,
        "an ECDHE share fits its field"
    );
    let mut public = [0u8; MAX_ECDHE_SHARE];
    copy_prefix(&mut public, &drawn);
    let mut pre_master = Wiped {
        bytes: [0u8; MAX_SHARED_SECRET],
        len: 0,
    };
    pre_master.len = share.agree(point, &mut pre_master.bytes)?;
    Ok(State12::WaitDoneOrRequest(WaitDone {
        base,
        group: named,
        public,
        public_len,
        pre_master,
        certificate_requested: false,
    }))
}

pub(crate) fn certificate_request<P: PrfProvider>(
    mut s: WaitDone<P>,
    msg: &[u8],
) -> Result<State12<P>, Error> {
    let Some(body) = msg.get(4..) else {
        return Err(unexpected());
    };
    m12::decode_certificate_request(body)?;
    s.base.transcript.update(msg);
    s.certificate_requested = true;
    Ok(State12::WaitDone(s))
}

const _: () = assert!(VERIFY_DATA_LEN == 12);

const EMPTY_CERTIFICATE: [u8; 7] = [ht::CERTIFICATE, 0, 0, 3, 0, 0, 0];

pub(crate) fn server_hello_done<P: PrfProvider>(
    p: &P,
    s: WaitDone<P>,
    msg: &[u8],
) -> Result<(State12<P>, Flight), Error> {
    if msg.len() != 4 {
        return Err(Error::decode());
    }
    let WaitDone {
        mut base,
        group,
        public,
        public_len,
        pre_master,
        certificate_requested,
    } = s;
    base.transcript.update(msg);
    let mut before_ccs = Vec::new();
    if certificate_requested {
        before_ccs.extend_from_slice(&EMPTY_CERTIFICATE);
    }
    let public = public.get(..public_len).ok_or(Error::Provider)?;
    let Ok(point_len) = u8::try_from(public.len()) else {
        return Err(Error::Provider);
    };
    before_ccs.extend_from_slice(&[ht12::CLIENT_KEY_EXCHANGE, 0, 0, point_len + 1, point_len]);
    before_ccs.extend_from_slice(public);
    base.transcript.update(&before_ccs);
    let alg = base.suite.hash();
    let session_hash = base.transcript.current();
    let master = Wiped {
        bytes: prf::extended_master_secret(p, alg, pre_master.get(), session_hash.as_bytes()),
        len: MASTER_SECRET_LEN,
    };
    let keys = key_block(p, &base, &master.bytes)?;
    let handshake_hash = base.transcript.current();
    let vd = prf::verify_data(
        p,
        alg,
        &master.bytes,
        prf::CLIENT_FINISHED,
        handshake_hash.as_bytes(),
    );
    let finished = finished_message(&vd);
    base.transcript.update(&finished);
    let next = State12::WaitChangeCipherSpec(WaitFinished {
        base,
        group,
        master,
    });
    Ok((
        next,
        Flight {
            before_ccs,
            finished,
            keys,
        },
    ))
}

fn finished_message(vd: &[u8; VERIFY_DATA_LEN]) -> [u8; HANDSHAKE_HEADER_LEN + VERIFY_DATA_LEN] {
    let mut m = [0u8; HANDSHAKE_HEADER_LEN + VERIFY_DATA_LEN];
    let (head, body) = m.split_at_mut(HANDSHAKE_HEADER_LEN);
    head.copy_from_slice(&[ht::FINISHED, 0, 0, 12]);
    body.copy_from_slice(vd);
    m
}

fn key_block<P: PrfProvider>(
    p: &P,
    b: &Base<P>,
    master: &[u8; MASTER_SECRET_LEN],
) -> Result<KeyBlock, Error> {
    let mut keys = KeyBlock {
        bytes: [0; MAX_KEY_BLOCK],
        suite: b.suite,
    };
    let len = b.suite.key_block_len();
    let Some(out) = keys.bytes.get_mut(..len) else {
        return Err(Error::Provider);
    };
    let derived = prf::key_block(
        p,
        b.suite.hash(),
        master,
        &b.server_random,
        &b.client_random,
        out,
    );
    if derived.is_err() {
        return Err(Error::Provider);
    }
    Ok(keys)
}

pub(crate) fn finished<P: PrfProvider>(
    p: &P,
    mut s: WaitFinished<P>,
    msg: &[u8],
) -> Result<State12<P>, Error> {
    let Some(body) = msg.get(4..) else {
        return Err(unexpected());
    };
    let received = messages::decode_finished(body, VERIFY_DATA_LEN)?;
    let alg = s.base.suite.hash();
    let h = s.base.transcript.current();
    let expected = prf::verify_data(p, alg, &s.master.bytes, prf::SERVER_FINISHED, h.as_bytes());
    if !ct_equal(&expected, received) {
        return Err(Error::Local(
            AlertDescription::DecryptError,
            Reason::Finished,
        ));
    }
    s.base.transcript.update(msg);
    Ok(State12::Connected(Connected12 {
        suite: s.base.suite,
        group: s.group,
        alpn: s.base.alpn,
    }))
}

pub(crate) fn change_cipher_spec<P: PrfProvider>(s: WaitFinished<P>) -> State12<P> {
    State12::WaitFinished(s)
}
