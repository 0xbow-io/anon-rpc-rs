use alloc::boxed::Box;
use alloc::vec::Vec;

mod step;

use self::step::Step;
use super::hello;
use crate::checks;
use crate::client::{self as proven, Config, OwnedName, ServerName, Status};
use crate::connection::resume::{self as conn_resume, Sent};
use crate::connection::{Connection, drop_front};
use crate::error::{AlertDescription, Error, Reason};
use crate::group::{KeyShare, MAX_CLIENT_SHARE, NamedGroup};
use crate::handshake::resume::{self as hs_resume, Drawn, Retry};
use crate::handshake::{Env, OfferData, State};
use crate::inbox::{
    FATAL, Inbox, Taken, Version, WARNING, alert_record, first_message, push_record,
};
use crate::messages::{self, KeyShareEntry, TLS12, TLS13};
use crate::prf::PrfProvider;
use crate::provider::Provider;
use crate::record::{ContentType, HEADER_LEN};
use crate::schedule;
use crate::suite::CipherSuite;
use crate::tls12::CipherSuite12;
use crate::tls12::connection::Connection12;
use crate::tls12::handshake::{MAX_GROUPS_12, MAX_SUITES_12, Offer12, Schemes};
use crate::transcript;
use crate::verify::{self, Authenticator};

const CCS_RECORD: [u8; 6] = [20, 3, 3, 0, 1, 1];
const _: () = assert!(ecdhe_groups() <= MAX_GROUPS_12);

const fn ecdhe(g: NamedGroup) -> bool {
    g.parts().mlkem.is_none()
}

#[expect(
    clippy::indexing_slicing,
    reason = "evaluated at compile time, where an index out of range fails the build"
)]
const fn ecdhe_groups() -> usize {
    let mut n = 0;
    let mut i = 0;
    // Bound: one pass per group of `NamedGroup::ALL`.
    while i < NamedGroup::ALL.len() {
        if ecdhe(NamedGroup::ALL[i]) {
            n += 1;
        }
        i += 1;
    }
    n
}

struct Hello<P: Provider> {
    out: Vec<u8>,
    first: Vec<u8>,
    drawn: Drawn<P>,
    offer_12: Offer12,
    inbox: Inbox,
}

#[expect(
    clippy::large_enum_variant,
    reason = "a TLS 1.3 connection is the phase a client spends its life in, and boxing it too \
              takes more heap per connection than it saves"
)]
enum Phase<P: Provider> {
    Hello(Hello<P>),
    Tls13(Connection<P>),
    Tls12(Box<Connection12<P>>),
    Failed(Error, Vec<u8>),
    Closed(Vec<u8>),
}

pub(super) struct Core<'c, P: Provider, V> {
    provider: &'c P,
    config: Config<'c, V>,
    server: OwnedName,
    phase: Phase<P>,
}

pub(super) struct Dual<'c, P: Provider, V> {
    pub(super) core: Core<'c, P, V>,
    step: Step<'c, P, V>,
}

fn offers_aead(suites: &[CipherSuite], s: CipherSuite12) -> bool {
    let mut found = false;
    let mut i = 0;
    // Bound: one pass per offered suite.
    while i < suites.len() {
        if let Some(t) = suites.get(i)
            && t.aead() == s.aead()
        {
            found = true;
        }
        i += 1;
    }
    found
}

fn suites_12(suites: &[CipherSuite]) -> ([u16; MAX_SUITES_12], usize) {
    let mut out = [0u16; MAX_SUITES_12];
    let mut n = 0;
    let mut i = 0;
    // Bound: one pass per TLS 1.2 suite.
    while i < MAX_SUITES_12 {
        if let Some(s) = CipherSuite12::ALL.get(i)
            && offers_aead(suites, *s)
            && let Some(slot) = out.get_mut(n)
        {
            *slot = s.code();
            n += 1;
        }
        i += 1;
    }
    (out, n)
}

fn groups_12(groups: &[NamedGroup]) -> ([u16; MAX_GROUPS_12], usize) {
    let mut out = [0u16; MAX_GROUPS_12];
    let mut n = 0;
    let mut i = 0;
    // Bound: one pass per configured group.
    while i < groups.len() {
        if let Some(g) = groups.get(i)
            && ecdhe(*g)
            && let Some(slot) = out.get_mut(n)
        {
            *slot = g.code();
            n += 1;
        }
        i += 1;
    }
    (out, n)
}

fn encode<P: Provider, V>(
    env: &Env<'_, '_, P, V>,
    offer: &mut OfferData,
    key_shares: &[KeyShareEntry<'_>],
    suites_12: &[u16],
    cookie: Option<&[u8]>,
) -> Result<Vec<u8>, Error> {
    let fields = hs_resume::fields(env, offer, key_shares, cookie);
    let encoded = hello::encode(&fields, suites_12)?;
    let mut noted = *offer;
    hs_resume::note_extensions(&mut noted, &fields);
    *offer = noted;
    Ok(encoded)
}

fn start<P: Provider, V: Authenticator<P>>(
    env: &Env<'_, '_, P, V>,
    cached: Option<NamedGroup>,
) -> Result<Hello<P>, Error> {
    assert!(ecc_field::dit::holds());
    let (suites, n_suites) = suites_12(env.config.cipher_suites);
    let (groups, n_groups) = groups_12(env.config.groups);
    if n_suites == 0 || n_groups == 0 {
        return Err(Error::Config);
    }
    let suites = suites.get(..n_suites).unwrap_or_default();
    let mut drawn = hs_resume::draw(env, cached)?;
    let mut offer = drawn.offer;
    let (entries, n) = drawn.entries();
    let first = encode(
        env,
        &mut offer,
        entries.get(..n).unwrap_or_default(),
        suites,
        None,
    )?;
    drawn.offer = offer;
    let mut out = Vec::new();
    push_record(&mut out, ContentType::Handshake, 0x0301, &first)?;
    let groups = groups.get(..n_groups).unwrap_or_default();
    let mut offer_12 = Offer12::new(offer.random, suites, groups, Schemes::Offered);
    offer_12.server_name = env.server.dns().is_some();
    Ok(Hello {
        out,
        first,
        drawn,
        offer_12,
        inbox: Inbox::new(),
    })
}

fn advance<P: PrfProvider, V: Authenticator<P>>(
    env: &Env<'_, '_, P, V>,
    mut h: Hello<P>,
    data: &[u8],
) -> (Phase<P>, usize) {
    let (taken, used) = h.inbox.take(data);
    let phase = match taken {
        Taken::More => Phase::Hello(h),
        Taken::Decide(v) => decide(env, h, v),
        Taken::Fail(e) => fail(h.out, e),
    };
    (phase, used)
}

fn failure<P: Provider>(phase: &Phase<P>) -> Option<Error> {
    match phase {
        Phase::Tls13(c) => c.error(),
        Phase::Tls12(c) => c.error(),
        Phase::Failed(e, _) => Some(*e),
        Phase::Hello(_) | Phase::Closed(_) => None,
    }
}

fn fail<P: Provider>(mut out: Vec<u8>, e: Error) -> Phase<P> {
    if let Some(a) = e.alert() {
        out.extend_from_slice(&alert_record(FATAL, a));
    }
    Phase::Failed(e, out)
}

fn decide<P: PrfProvider, V: Authenticator<P>>(
    env: &Env<'_, '_, P, V>,
    h: Hello<P>,
    v: Version,
) -> Phase<P> {
    match v {
        Version::Retry => retry(env, h),
        Version::Tls13 => {
            let Hello {
                out,
                first,
                drawn: Drawn { offer, shares, .. },
                inbox,
                ..
            } = h;
            let state = hs_resume::first(first, shares, offer);
            let sent = Sent {
                out,
                ccs: false,
                ccs_received: 0,
            };
            let mut c = conn_resume::connection(sent, state);
            let _ = c.input(env, &inbox.rx);
            Phase::Tls13(c)
        }
        Version::Tls12 => {
            let mut c = Box::new(Connection12::new(h.out, h.first, h.offer_12));
            let _ = c.input(env, &h.inbox.rx);
            Phase::Tls12(c)
        }
    }
}

fn retry<P: Provider, V: Authenticator<P>>(env: &Env<'_, '_, P, V>, mut h: Hello<P>) -> Phase<P> {
    let mut out = core::mem::take(&mut h.out);
    let ccs_received = h.inbox.ccs;
    match retried(env, h, &mut out) {
        Ok(state) => {
            let sent = Sent {
                out,
                ccs: true,
                ccs_received,
            };
            Phase::Tls13(conn_resume::connection(sent, state))
        }
        Err(e) => fail(out, e),
    }
}

fn retried<P: Provider, V: Authenticator<P>>(
    env: &Env<'_, '_, P, V>,
    h: Hello<P>,
    out: &mut Vec<u8>,
) -> Result<State<P>, Error> {
    let Some(msg) = first_message(&h.inbox.hs)? else {
        return Err(Error::decode());
    };
    let hrr = messages::decode_server_hello(msg.get(4..).unwrap_or_default())?;
    let mut offer = h.drawn.offer;
    let req = checks::check_hello_retry_request(&hs_resume::offer(&offer), &hrr)?;
    let Some(chosen) = CipherSuite::from_code(req.cipher_suite) else {
        return Err(Error::illegal(Reason::CipherSuite));
    };
    let mut running = transcript::after_retry(env.p, chosen.hash(), &h.first, msg);
    let suites = h.offer_12.suites();
    let mut fresh = [0u8; MAX_CLIENT_SHARE];
    let (second, shares) = if let Some(code) = req.group {
        let Some(g) = NamedGroup::from_code(code) else {
            return Err(Error::illegal(Reason::RetryGroup));
        };
        let (share, n) = KeyShare::generate(env.p, g, &mut fresh)?;
        hs_resume::share_only(&mut offer, code);
        let entry = [KeyShareEntry {
            group: code,
            key_exchange: fresh.get(..n).unwrap_or_default(),
        }];
        let second = encode(env, &mut offer, &entry, suites, req.cookie)?;
        (second, [Some(share), None, None])
    } else {
        let (entries, n) = h.drawn.entries();
        let entries = entries.get(..n).unwrap_or_default();
        let second = encode(env, &mut offer, entries, suites, req.cookie)?;
        (second, h.drawn.shares)
    };
    if conn_resume::room(out) < CCS_RECORD.len() + HEADER_LEN + second.len() {
        return Err(Error::BufferFull);
    }
    running.update(&second);
    out.extend_from_slice(&CCS_RECORD);
    push_record(out, ContentType::Handshake, TLS12, &second)?;
    let request = Retry {
        cipher_suite: req.cipher_suite,
        version: req.version,
        group: req.group,
    };
    Ok(hs_resume::retried(running, &request, shares, offer))
}

impl<'c, P: PrfProvider, V: Authenticator<P>> Dual<'c, P, V> {
    pub(super) fn new(
        provider: &'c P,
        config: Config<'c, V>,
        server: ServerName<'_>,
        cached: Option<NamedGroup>,
    ) -> Result<Self, Error> {
        Ok(Self {
            core: Core::new(provider, config, server, cached)?,
            step: Step::of(),
        })
    }
}

impl<P: Provider, V: Authenticator<P>> Dual<'_, P, V> {
    pub(super) fn input(&mut self, data: &[u8]) -> Result<usize, Error> {
        self.step.call(&mut self.core, data)
    }
}

impl<'c, P: PrfProvider, V: Authenticator<P>> Core<'c, P, V> {
    pub(super) fn new(
        provider: &'c P,
        config: Config<'c, V>,
        server: ServerName<'_>,
        cached: Option<NamedGroup>,
    ) -> Result<Self, Error> {
        if !proven::protocols_are_valid(config.alpn) || !server.is_valid() {
            return Err(Error::Config);
        }
        let env = Env {
            p: provider,
            config: &config,
            server,
            schemes: &verify::OFFERED_SCHEMES,
        };
        let hello = start(&env, cached)?;
        Ok(Self {
            provider,
            config,
            server: OwnedName::new(server),
            phase: Phase::Hello(hello),
        })
    }

    fn step(&mut self, data: &[u8]) -> Result<usize, Error> {
        assert!(ecc_field::dit::holds());
        let env = Env {
            p: self.provider,
            config: &self.config,
            server: self.server.get(),
            schemes: &verify::OFFERED_SCHEMES,
        };
        match &mut self.phase {
            Phase::Hello(_) => {}
            Phase::Tls13(c) => return c.input(&env, data),
            Phase::Tls12(c) => return c.input(&env, data),
            Phase::Failed(e, _) => return Err(*e),
            Phase::Closed(_) => return Err(Error::Closed),
        }
        let Phase::Hello(h) = core::mem::replace(&mut self.phase, Phase::Closed(Vec::new())) else {
            return Err(Error::Closed);
        };
        let (phase, used) = advance(&env, h, data);
        self.phase = phase;
        let rest = data.get(used..).unwrap_or_default();
        let more = match &mut self.phase {
            Phase::Tls13(c) if !rest.is_empty() && c.error().is_none() => c.input(&env, rest)?,
            Phase::Tls12(c) if !rest.is_empty() && c.error().is_none() => c.input(&env, rest)?,
            _ => 0,
        };
        match failure(&self.phase) {
            Some(e) => Err(e),
            None => Ok(used + more),
        }
    }
}

impl<'c, P: Provider, V: Authenticator<P>> Core<'c, P, V> {
    pub(super) fn output(&self) -> &[u8] {
        match &self.phase {
            Phase::Hello(h) => &h.out,
            Phase::Tls13(c) => c.output(),
            Phase::Tls12(c) => c.output(),
            Phase::Failed(_, out) | Phase::Closed(out) => out,
        }
    }

    pub(super) fn consume_output(&mut self, n: usize) {
        match &mut self.phase {
            Phase::Hello(h) => {
                assert!(n <= h.out.len(), "consumes only what was output");
                drop_front(&mut h.out, n);
            }
            Phase::Failed(_, out) | Phase::Closed(out) => {
                assert!(n <= out.len(), "consumes only what was output");
                drop_front(out, n);
            }
            Phase::Tls13(c) => c.consume_output(n),
            Phase::Tls12(c) => c.consume_output(n),
        }
    }

    pub(super) fn status(&self) -> Status {
        match &self.phase {
            Phase::Hello(_) => Status::Handshaking,
            Phase::Tls13(c) => c.status(),
            Phase::Tls12(c) => c.status(),
            Phase::Failed(..) => Status::Failed,
            Phase::Closed(_) => Status::Closed,
        }
    }

    pub(super) fn peer_closed(&self) -> bool {
        match &self.phase {
            Phase::Tls13(c) => c.peer_closed(),
            Phase::Tls12(c) => c.peer_closed(),
            _ => false,
        }
    }

    pub(super) fn has_plaintext(&self) -> bool {
        match &self.phase {
            Phase::Tls13(c) => c.has_plaintext(),
            Phase::Tls12(c) => c.has_plaintext(),
            _ => false,
        }
    }

    pub(super) fn error(&self) -> Option<Error> {
        failure(&self.phase)
    }

    pub(super) fn version(&self) -> Option<u16> {
        match &self.phase {
            Phase::Tls13(c) if c.is_connected() => Some(TLS13),
            Phase::Tls12(c) if c.connected().is_some() => Some(TLS12),
            _ => None,
        }
    }

    pub(super) fn negotiated_group(&self) -> Option<NamedGroup> {
        match &self.phase {
            Phase::Tls13(c) => Some(c.connected()?.group),
            Phase::Tls12(c) => Some(c.connected()?.group),
            _ => None,
        }
    }

    pub(super) fn cipher_suite(&self) -> Option<CipherSuite> {
        match &self.phase {
            Phase::Tls13(c) => Some(c.connected()?.suite),
            _ => None,
        }
    }

    pub(super) fn suite_code(&self) -> Option<u16> {
        match &self.phase {
            Phase::Tls13(c) => Some(c.connected()?.suite.code()),
            Phase::Tls12(c) => Some(c.connected()?.suite.code()),
            _ => None,
        }
    }

    pub(super) fn alpn_protocol(&self) -> Option<&'c [u8]> {
        let i = match &self.phase {
            Phase::Tls13(c) => c.connected()?.alpn?,
            Phase::Tls12(c) => c.connected()?.alpn?,
            _ => return None,
        };
        self.config.alpn.get(i).copied()
    }

    pub(super) fn export(&self, label: &[u8], context: &[u8], out: &mut [u8]) -> Result<(), Error> {
        let c = match &self.phase {
            Phase::Tls13(c) => c.connected().ok_or(Error::Closed)?,
            Phase::Tls12(c) if c.connected().is_some() => return Err(Error::Config),
            _ => return Err(Error::Closed),
        };
        match schedule::exporter(
            self.provider,
            c.suite.hash(),
            &c.exporter,
            label,
            context,
            out,
        ) {
            Ok(()) => Ok(()),
            Err(schedule::LabelError) => Err(Error::Config),
        }
    }

    pub(super) fn read(&mut self, out: &mut [u8]) -> Result<usize, Error> {
        match &mut self.phase {
            Phase::Tls13(c) => c.read(out),
            Phase::Tls12(c) => c.read(out),
            Phase::Failed(e, _) => Err(*e),
            Phase::Hello(_) | Phase::Closed(_) => Ok(0),
        }
    }

    pub(super) fn write(&mut self, data: &[u8]) -> Result<usize, Error> {
        match &mut self.phase {
            Phase::Tls13(c) => c.write(self.provider, data),
            Phase::Tls12(c) => c.write(data),
            Phase::Failed(e, _) => Err(*e),
            Phase::Hello(_) | Phase::Closed(_) => Err(Error::Closed),
        }
    }

    pub(super) fn release_buffers(&mut self) {
        match &mut self.phase {
            Phase::Tls13(c) => c.release_buffers(),
            Phase::Tls12(c) => c.release_buffers(),
            Phase::Hello(_) | Phase::Failed(..) | Phase::Closed(_) => {}
        }
    }

    pub(super) fn close(&mut self) {
        match &mut self.phase {
            Phase::Tls13(c) => c.close(),
            Phase::Tls12(c) => c.close(),
            Phase::Hello(h) => {
                let mut out = core::mem::take(&mut h.out);
                out.extend_from_slice(&alert_record(WARNING, AlertDescription::CloseNotify));
                self.phase = Phase::Closed(out);
            }
            Phase::Failed(..) | Phase::Closed(_) => {}
        }
    }
}
