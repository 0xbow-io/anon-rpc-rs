use std::collections::BTreeMap;

use rustls::ClientConnection;
use tls_client::provider::Provider;
use tls_client::verify::WebPkiVerifier;
use tls_client::{CipherSuite, Client, Config, ServerName};
use tls_client_aws_lc::AwsLc;
use tls_testkit::SERVER_NAME;
use x509_verify::cert::Certificate;
use x509_verify::path::TrustAnchor;
use x509_verify::signature::{Scheme, Verifier};

use crate::clients::{Ours, Peer, Theirs};
use crate::fixtures::{ALPN, GROUPS, fixtures, rustls_config, server_name};
use crate::input::Input;
use crate::scenario::{Mutation, Scenario};
use crate::server::{Alert, PING, PONG, Server};
use crate::steps::{Checked, Steps};
use crate::wire::{self, ct, ht};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Stage {
    Retry,
    Flight,
    Post,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Verdict {
    Connected {
        alpn: Option<Vec<u8>>,
        group: u16,
        suite: u16,
        ping: bool,
        pong: bool,
        closed: bool,
    },
    Refused {
        stage: Stage,
        alert: Alert,
    },
    Stalled {
        stage: Stage,
        alert: Alert,
    },
}

impl Verdict {
    #[must_use]
    pub fn decision(&self) -> Self {
        match self {
            Self::Connected { .. } => self.clone(),
            Self::Refused { stage, .. } => Self::Refused {
                stage: *stage,
                alert: Alert::None,
            },
            Self::Stalled { stage, .. } => Self::Stalled {
                stage: *stage,
                alert: Alert::None,
            },
        }
    }
}

fn plaintext_hello(out: &[u8]) -> Option<Vec<u8>> {
    let data: Vec<u8> = wire::records(out)
        .into_iter()
        .filter(|(t, _)| *t == ct::HANDSHAKE)
        .flat_map(|(_, b)| b)
        .collect();
    wire::messages(&data)
        .into_iter()
        .find(|m| m[0] == ht::CLIENT_HELLO)
}

fn drive(peer: &mut dyn Peer, sc: &Scenario) -> Verdict {
    let mut server = Server::new(sc);
    let first = wire::hello(&plaintext_hello(&peer.take_output()).expect("a ClientHello"));
    let mut hello = first.clone();
    let refused = |stage, alert| Verdict::Refused { stage, alert };
    let stalled = |stage, alert| Verdict::Stalled { stage, alert };
    if sc.retries() {
        let f = server.hello_retry_request(&hello);
        if !peer.feed(&f) {
            let out = peer.take_output();
            assert!(
                plaintext_hello(&out).is_none(),
                "{sc:?}: a refused HelloRetryRequest drew a second ClientHello"
            );
            return refused(Stage::Retry, server.alert(&out));
        }
        let out = peer.take_output();
        let Some(m) = plaintext_hello(&out) else {
            return stalled(Stage::Retry, server.alert(&out));
        };
        hello = wire::hello(&m);
        server.check_retried(&first, &hello);
        if sc.mutation == Mutation::SecondHrr {
            let f = server.hello_retry_request(&hello);
            if !peer.feed(&f) {
                return refused(Stage::Retry, server.alert(&peer.take_output()));
            }
            return stalled(Stage::Retry, server.alert(&peer.take_output()));
        }
    }
    let f = server.flight(&hello);
    if !peer.feed(&f) {
        return refused(Stage::Flight, server.alert(&peer.take_output()));
    }
    let out = peer.take_output();
    if !peer.connected() {
        return stalled(Stage::Flight, server.alert(&out));
    }
    if let Err(e) = server.client_finished(&out) {
        panic!("{sc:?}: the client's second flight is wrong: {e}");
    }
    let post_flight = server.post();
    if !peer.feed(&post_flight) {
        return refused(Stage::Post, server.alert(&peer.take_output()));
    }
    let read_ping = peer.received() == PING;
    let sent_pong =
        peer.send(PONG) && server.client_data(&peer.take_output()).as_deref() == Some(PONG);
    let (alpn, group, suite) = peer.negotiated();
    Verdict::Connected {
        alpn,
        group,
        suite,
        ping: read_ping,
        pong: sent_pong,
        closed: peer.closed(),
    }
}

pub fn ours<P: tls_client::prf::PrfProvider>(provider: &P, sc: &Scenario) -> (Verdict, Steps) {
    with_client(provider, sc, |client| {
        let mut peer = Ours::new(client);
        let verdict = drive(&mut peer, sc);
        (verdict, peer.client.finish())
    })
}

fn with_client<P: tls_client::prf::PrfProvider, R>(
    provider: &P,
    sc: &Scenario,
    f: impl FnOnce(Checked<'_, P, &WebPkiVerifier<'_>>) -> R,
) -> R {
    let root = Certificate::decode(&fixtures()[sc.anchor].chain.root).expect("the root decodes");
    let anchors = [TrustAnchor::from_certificate(&root).expect("the root is an anchor")];
    let verifier = WebPkiVerifier { anchors: &anchors };
    let config = Config {
        cipher_suites: &CipherSuite::ALL,
        groups: &GROUPS,
        key_shares: &GROUPS[..1],
        alpn: &ALPN,
        verifier: &verifier,
        time: sc.time.time(),
    };
    let client = Client::new(
        provider,
        config,
        ServerName::Dns(SERVER_NAME.as_bytes()),
        None,
    )
    .expect("the client starts");
    f(Checked::new(client))
}

pub fn theirs(sc: &Scenario) -> Verdict {
    let c = ClientConnection::new(rustls_config(sc.anchor, sc.time), server_name())
        .expect("rustls starts");
    drive(&mut Theirs(c), sc)
}

pub(crate) struct AcceptAll;

impl Verifier for AcceptAll {
    fn verify(&self, _: Scheme, _: &[u8], _: &[u8], _: &[u8]) -> bool {
        true
    }
}

impl tls_client::prf::PrfProvider for AcceptAll {}

impl Provider for AcceptAll {
    type Hash = <AwsLc as Provider>::Hash;
    type RecordKey = <AwsLc as Provider>::RecordKey;
    type Ecdh = <AwsLc as Provider>::Ecdh;
    type Kem = <AwsLc as Provider>::Kem;

    fn hash(&self, alg: tls_client::suite::HashAlg) -> Self::Hash {
        AwsLc.hash(alg)
    }

    fn hmac(
        &self,
        alg: tls_client::suite::HashAlg,
        key: &[u8],
        parts: [&[u8]; 3],
        out: &mut [u8; tls_client::suite::MAX_HASH_LEN],
    ) {
        AwsLc.hmac(alg, key, parts, out);
    }

    fn record_key(
        &self,
        aead: tls_client::suite::Aead,
        key: &[u8],
    ) -> Result<Self::RecordKey, tls_client::provider::ProviderError> {
        AwsLc.record_key(aead, key)
    }

    fn ecdh_generate(
        &self,
        group: tls_client::group::Ecdh,
        public: &mut [u8],
    ) -> Result<Self::Ecdh, tls_client::provider::ProviderError> {
        AwsLc.ecdh_generate(group, public)
    }

    fn kem_generate(
        &self,
        params: tls_client::group::MlKem,
        ek: &mut [u8],
    ) -> Result<Self::Kem, tls_client::provider::ProviderError> {
        AwsLc.kem_generate(params, ek)
    }

    fn fill_random(&self, out: &mut [u8]) -> Result<(), tls_client::provider::ProviderError> {
        AwsLc.fill_random(out)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Class {
    AlertChoice,
    SessionIdEcho,
    OuterType,
    EmptyHandshake,
    FragmentBuffer,
    IgnoredTicket,
    LegacyVersion,
}

pub const CLASSES: [Class; 7] = [
    Class::AlertChoice,
    Class::SessionIdEcho,
    Class::OuterType,
    Class::EmptyHandshake,
    Class::FragmentBuffer,
    Class::IgnoredTicket,
    Class::LegacyVersion,
];

pub fn classify(sc: &Scenario, ours: &Verdict, theirs: &Verdict) -> Option<Class> {
    let unexpected = Verdict::Refused {
        stage: Stage::Flight,
        alert: Alert::Code(UNEXPECTED_MESSAGE),
    };
    let illegal = Verdict::Refused {
        stage: Stage::Flight,
        alert: Alert::Code(47),
    };
    let connected = matches!(theirs, Verdict::Connected { .. });
    match (sc.mutation, ours, theirs) {
        (_, Verdict::Refused { stage: a, alert: x }, Verdict::Refused { stage: b, alert: y })
            if a == b && x != y =>
        {
            Some(Class::AlertChoice)
        }
        (Mutation::SessionId, o, _) if *o == illegal && connected => Some(Class::SessionIdEcho),
        (Mutation::WrongType, o, _) if *o == unexpected && connected => Some(Class::OuterType),
        (Mutation::EmptyHandshake, o, _) if *o == unexpected && connected => {
            Some(Class::EmptyHandshake)
        }
        (Mutation::SplitTiny, Verdict::Connected { .. }, Verdict::Refused { alert, .. })
            if *alert == Alert::None =>
        {
            Some(Class::FragmentBuffer)
        }
        (
            Mutation::NstEmpty,
            Verdict::Connected { .. },
            Verdict::Refused {
                stage: Stage::Post, ..
            },
        ) => Some(Class::IgnoredTicket),
        (Mutation::ShLegacyVersion, Verdict::Connected { .. }, t)
            if *t
                == (Verdict::Refused {
                    stage: Stage::Flight,
                    alert: Alert::Code(PROTOCOL_VERSION),
                }) =>
        {
            Some(Class::LegacyVersion)
        }
        _ => None,
    }
}

const UNEXPECTED_MESSAGE: u8 = 10;
const CERTIFICATE_EXPIRED: u8 = 45;
const PROTOCOL_VERSION: u8 = 70;

fn pinned(sc: &Scenario, ours: &Verdict) -> bool {
    let even = sc.at & 1 == 0;
    let refused = |stage, code| Verdict::Refused {
        stage,
        alert: Alert::Code(code),
    };
    let flowed = |closed: bool| match ours {
        Verdict::Connected {
            ping,
            pong,
            closed: c,
            ..
        } => *ping && *pong && *c == closed,
        _ => false,
    };
    match sc.mutation {
        Mutation::ShLegacyVersion if sc.value & 2 == 0 => flowed(false),
        Mutation::ShLegacyVersion => {
            *ours
                == Verdict::Refused {
                    stage: Stage::Flight,
                    alert: Alert::Unreadable,
                }
        }
        Mutation::CertExpired | Mutation::CertNotYetValid => {
            *ours == refused(Stage::Flight, CERTIFICATE_EXPIRED)
        }
        Mutation::HrrJoined => *ours == refused(Stage::Retry, UNEXPECTED_MESSAGE),
        Mutation::WarningAlert if even => flowed(true),
        Mutation::WarningAlert => {
            *ours
                == Verdict::Refused {
                    stage: Stage::Post,
                    alert: Alert::None,
                }
        }
        Mutation::CloseAfter => flowed(true),
        Mutation::CcsBound if even => flowed(false),
        Mutation::CcsBound => *ours == refused(Stage::Flight, UNEXPECTED_MESSAGE),
        _ => true,
    }
}

fn self_test(sc: &Scenario) {
    let connected = Verdict::Connected {
        alpn: None,
        group: 0,
        suite: 0,
        ping: true,
        pong: true,
        closed: false,
    };
    let refused = |stage| Verdict::Refused {
        stage,
        alert: Alert::Code(40),
    };
    let stalled = Verdict::Stalled {
        stage: Stage::Flight,
        alert: Alert::None,
    };
    let flagged = [
        (&connected, &refused(Stage::Flight)),
        (&refused(Stage::Flight), &connected),
        (&connected, &stalled),
        (&refused(Stage::Flight), &refused(Stage::Post)),
    ];
    for (ours, theirs) in flagged {
        assert!(
            classify(sc, ours, theirs).is_none(),
            "comparator excuses {ours:?} against {theirs:?} on {sc:?}"
        );
    }
    let other_alert = Verdict::Refused {
        stage: Stage::Flight,
        alert: Alert::Code(47),
    };
    assert_eq!(
        classify(sc, &refused(Stage::Flight), &other_alert),
        Some(Class::AlertChoice),
        "comparator flags two alerts at one stage on {sc:?}"
    );
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Counts {
    pub inputs: u64,
    pub both_connect: u64,
    pub both_refuse: u64,
    pub same_alert: u64,
    pub mutations: BTreeMap<Mutation, u64>,
    pub classes: [u64; CLASSES.len()],
    pub canary_armed: u64,
    pub canary_fired: u64,
    pub steps: Steps,
    pub digest: u64,
}

pub fn digest(mut h: u64, bytes: &[u8]) -> u64 {
    for b in bytes {
        h ^= u64::from(*b);
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

pub const DIGEST_START: u64 = 0xcbf2_9ce4_8422_2325;

pub fn compare(data: &[u8]) -> (Scenario, Verdict, Verdict, Steps) {
    let sc = Scenario::read(&mut Input::new(data));
    let (a, mut steps) = ours(&AwsLc, &sc);
    let (floor, floor_steps) = ours(&tls_testkit::FLOOR, &sc);
    steps.add(&floor_steps);
    assert_eq!(
        a, floor,
        "the providers disagree on {sc:?}:\n  aws-lc-rs   {a:?}\n  first-party {floor:?}"
    );
    let b = theirs(&sc);
    (sc, a, b, steps)
}

pub fn check(data: &[u8], counts: &mut Counts) {
    let (sc, a, b, steps) = compare(data);
    self_test(&sc);
    if counts.inputs == 0 {
        counts.digest = DIGEST_START;
    }
    counts.inputs += 1;
    *counts.mutations.entry(sc.mutation).or_default() += 1;
    let decisions = format!("{:?} {:?} {:?}", sc.mutation, a.decision(), b.decision());
    counts.digest = digest(counts.digest, decisions.as_bytes());
    counts.steps.add(&steps);
    let connected = |v: &Verdict| matches!(v, Verdict::Connected { .. });
    assert!(
        pinned(&sc, &a),
        "{sc:?}: tls-client's verdict {a:?} isn't the one RFC 9846 gives"
    );
    if sc.mutation == Mutation::None {
        assert!(
            matches!(
                a,
                Verdict::Connected {
                    ping: true,
                    pong: true,
                    ..
                }
            ),
            "an unchanged server didn't connect {sc:?}: {a:?}"
        );
        counts.steps.add(&with_client(&AwsLc, &sc, |mut client| {
            assert!(!client.take_output().is_empty(), "the ClientHello waits");
            client.finish()
        }));
    }
    if a == b {
        if connected(&a) {
            counts.both_connect += 1;
        } else {
            counts.both_refuse += 1;
            counts.same_alert += 1;
        }
    } else if let Some(c) = classify(&sc, &a, &b) {
        let i = CLASSES.iter().position(|k| *k == c).expect("listed");
        counts.classes[i] += 1;
        if !connected(&a) && !connected(&b) {
            counts.both_refuse += 1;
        }
    } else {
        panic!("unexpected disagreement on {sc:?}:\n  tls-client {a:?}\n  rustls     {b:?}");
    }
    if sc.mutation == Mutation::CvFlip {
        counts.canary_armed += 1;
        let (planted, _) = ours(&AcceptAll, &sc);
        if connected(&planted) && !connected(&b) {
            counts.canary_fired += 1;
        } else {
            panic!("the accept-all canary didn't fire on {sc:?}: {planted:?} against {b:?}");
        }
    }
}
