mod flight;
mod peers;
mod scenario;

use std::collections::BTreeMap;
use std::io::{Read, Write};
use std::sync::Arc;

use rustls::{ServerConfig, ServerConnection};
use tls_client::prf::PrfProvider;
use tls_client_aws_lc::AwsLc;

use crate::harness::AcceptAll;
use crate::input::Input;
use flight::{Flight, Framed, change_messages, change_records, message_shape, record_shape};
use peers::{
    Fault, Side, Theirs, client_config, foreign_root, from_server, link, plaintext_alert, root,
    server_config, to_server, web, web_client_config,
};
pub use scenario::{Change, Layout, Scenario, Target, Versions};

const MAX_ROUNDS: usize = 6;
const MAX_ATTEMPTS: usize = 256;
const PING: &[u8] = b"ping from the relay";
const PONG: &[u8] = b"pong from the client";
const DECRYPT_ERROR: u8 = 51;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Class {
    Sent(u8),
    Received(u8),
    Silent,
    Unreadable,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Verdict {
    Connected {
        version: u16,
        suite: u16,
        group: u16,
        leaf: Option<[u8; 32]>,
        alpn: Option<Vec<u8>>,
        echoed: bool,
    },
    Refused {
        round: usize,
        class: Class,
    },
    Stalled {
        round: usize,
    },
    Rejected {
        round: usize,
    },
}

trait Runner {
    fn flight(&mut self, round: usize) -> Option<Flight>;
    fn deliver(&mut self, round: usize, bytes: &[u8]);
    fn verdict(&self) -> Option<Verdict>;
}

struct Run<S: Side> {
    side: S,
    server: ServerConnection,
    posted: bool,
    verdict: Option<Verdict>,
}

impl<S: Side> Run<S> {
    fn new(side: S, config: &Arc<ServerConfig>) -> Self {
        Self {
            side,
            server: ServerConnection::new(config.clone()).expect("the server starts"),
            posted: false,
            verdict: None,
        }
    }

    fn server_alert(&mut self, out: &[u8]) -> Option<u8> {
        match to_server(&mut self.server, out) {
            Err(rustls::Error::AlertReceived(a)) => Some(u8::from(a)),
            _ => None,
        }
    }

    fn class(&mut self, fault: Fault, out: &[u8]) -> Class {
        let typed = match fault {
            Fault::Received(a) => return Class::Received(a),
            Fault::Sent(typed) => typed,
        };
        let wire = plaintext_alert(out).or_else(|| self.server_alert(out));
        if let Some(t) = typed {
            assert!(
                wire.is_none_or(|w| w == t),
                "the typed error's alert {t} isn't the alert {wire:?} sent"
            );
        }
        match (wire, out.is_empty()) {
            (Some(w), _) => Class::Sent(w),
            (None, true) => Class::Silent,
            (None, false) => Class::Unreadable,
        }
    }

    fn finish(&mut self) -> Verdict {
        let ping = self.side.received() == PING;
        let sent = self.side.send(PONG);
        let out = self.side.take_output();
        let mut got = Vec::new();
        let delivered = to_server(&mut self.server, &out).is_ok();
        let _ = self.server.reader().read_to_end(&mut got);
        let n = self.side.negotiated();
        Verdict::Connected {
            version: n.version,
            suite: n.suite,
            group: n.group,
            leaf: n.leaf,
            alpn: n.alpn,
            echoed: ping && sent && delivered && got == PONG,
        }
    }
}

impl<S: Side> Runner for Run<S> {
    fn flight(&mut self, round: usize) -> Option<Flight> {
        if self.verdict.is_some() {
            return None;
        }
        let out = self.side.take_output();
        if to_server(&mut self.server, &out).is_err() {
            self.verdict = Some(Verdict::Rejected { round });
            return None;
        }
        if self.side.connected() && !self.server.is_handshaking() {
            if self.posted {
                self.verdict = Some(self.finish());
                return None;
            }
            self.server
                .writer()
                .write_all(PING)
                .expect("the server buffers");
            self.posted = true;
        }
        let bytes = from_server(&mut self.server);
        if bytes.is_empty() {
            self.verdict = Some(Verdict::Stalled { round });
            return None;
        }
        Some(Flight::parse(&bytes))
    }

    fn deliver(&mut self, round: usize, bytes: &[u8]) {
        if let Err(fault) = self.side.feed(bytes) {
            let out = self.side.take_output();
            let class = self.class(fault, &out);
            self.verdict = Some(Verdict::Refused { round, class });
        }
    }

    fn verdict(&self) -> Option<Verdict> {
        self.verdict.clone()
    }
}

struct Exchanged {
    bytes: Vec<Option<Vec<u8>>>,
    applied: bool,
    even: bool,
}

fn exchange(sc: &Scenario, round: usize, flights: Vec<Option<Flight>>) -> Exchanged {
    let mut flights = flights;
    let mut applied = false;
    let mut even = true;
    if round == sc.round {
        let present: Vec<&Flight> = flights.iter().flatten().collect();
        even = flight::even(&present);
        let shape = message_shape(&present);
        for f in flights.iter_mut().flatten() {
            applied |= change_messages(sc, f, &shape);
        }
    }
    let mut framed: Vec<Option<Framed>> = flights
        .iter()
        .map(|f| f.as_ref().map(|f| Framed::new(f, sc.layout)))
        .collect();
    if round == sc.round {
        let present: Vec<&Framed> = framed.iter().flatten().collect();
        let shape = record_shape(&present);
        for f in framed.iter_mut().flatten() {
            applied |= change_records(sc, f, &shape);
        }
    }
    let bytes = framed
        .iter()
        .map(|f| f.as_ref().map(Framed::bytes))
        .collect();
    Exchanged {
        bytes,
        applied,
        even,
    }
}

#[derive(Clone, Copy)]
struct Driven {
    applied: bool,
    even: bool,
}

fn drive(sc: &Scenario, runs: &mut [&mut dyn Runner]) -> Driven {
    let mut driven = Driven {
        applied: false,
        even: true,
    };
    for round in 0..MAX_ROUNDS {
        let flights: Vec<Option<Flight>> = runs.iter_mut().map(|r| r.flight(round)).collect();
        if flights.iter().all(Option::is_none) {
            return driven;
        }
        let x = exchange(sc, round, flights);
        driven.applied |= x.applied;
        driven.even &= x.even;
        for (run, b) in runs.iter_mut().zip(x.bytes) {
            if let Some(b) = b {
                run.deliver(round, &b);
            }
        }
    }
    panic!("{sc:?}: no verdict in {MAX_ROUNDS} rounds")
}

fn verdict(run: &dyn Runner) -> Verdict {
    run.verdict().expect("every run ends with a verdict")
}

pub struct Outcome {
    pub target: Target,
    pub scenario: Scenario,
    pub ours: Verdict,
    pub theirs: Verdict,
    pub applied: bool,
    pub even: bool,
}

fn settle(
    target: Target,
    sc: &Scenario,
    a: &mut dyn Runner,
    f: &mut dyn Runner,
    t: &mut dyn Runner,
) -> Outcome {
    let driven = drive(sc, &mut [a, f, t]);
    let ours = verdict(a);
    if driven.even {
        assert_eq!(ours, verdict(f), "the providers disagree on {sc:?}");
    }
    Outcome {
        target,
        scenario: *sc,
        ours,
        theirs: verdict(t),
        applied: driven.applied,
        even: driven.even,
    }
}

fn attempt(target: Target, sc: &Scenario) -> Outcome {
    let config = server_config(sc, target);
    let floor = tls_testkit::FLOOR;
    let mut t = Run::new(Theirs::new(target, oracle(target, sc)), &config);
    match target {
        Target::Link => {
            let mut a = Run::new(link(&AwsLc), &config);
            let mut f = Run::new(link(&floor), &config);
            settle(target, sc, &mut a, &mut f, &mut t)
        }
        Target::Web => {
            let mut a = Run::new(web(&AwsLc, root(sc)), &config);
            let mut f = Run::new(web(&floor, root(sc)), &config);
            settle(target, sc, &mut a, &mut f, &mut t)
        }
    }
}

fn oracle(target: Target, sc: &Scenario) -> Arc<rustls::ClientConfig> {
    match target {
        Target::Link => client_config(),
        Target::Web => web_client_config(root(sc)),
    }
}

pub fn compare(target: Target, data: &[u8]) -> Outcome {
    let sc = Scenario::read(&mut Input::new(data));
    let mut o = attempt(target, &sc);
    for _ in 1..MAX_ATTEMPTS {
        if o.even {
            break;
        }
        o = attempt(target, &sc);
    }
    o
}

fn planted<P: PrfProvider>(
    target: Target,
    sc: &Scenario,
    provider: &P,
    trusted: &[u8],
) -> (Verdict, Verdict) {
    let config = server_config(sc, target);
    for _ in 0..MAX_ATTEMPTS {
        let mut t = Run::new(Theirs::new(target, oracle(target, sc)), &config);
        let (even, p) = match target {
            Target::Link => {
                let mut p = Run::new(link(provider), &config);
                (drive(sc, &mut [&mut p, &mut t]).even, verdict(&p))
            }
            Target::Web => {
                let mut p = Run::new(web(provider, trusted), &config);
                (drive(sc, &mut [&mut p, &mut t]).even, verdict(&p))
            }
        };
        if even {
            return (p, verdict(&t));
        }
    }
    panic!("{sc:?}: no even flights in {MAX_ATTEMPTS} attempts")
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Excuse {
    AlertChoice,
    CcsBeforeHello,
    CloseNotifyMidHandshake,
    InterleavedUserCanceled,
    EmptyHandshake,
    RetrySuite,
    LeafDecode,
    PlaintextRecordVersion,
    CiphertextVersion,
    CcsDropped,
    ServerHelloExtension,
    Tls12Group,
}

pub const EXCUSES: [Excuse; 12] = [
    Excuse::AlertChoice,
    Excuse::CcsBeforeHello,
    Excuse::CloseNotifyMidHandshake,
    Excuse::InterleavedUserCanceled,
    Excuse::EmptyHandshake,
    Excuse::RetrySuite,
    Excuse::LeafDecode,
    Excuse::PlaintextRecordVersion,
    Excuse::CiphertextVersion,
    Excuse::CcsDropped,
    Excuse::ServerHelloExtension,
    Excuse::Tls12Group,
];

const UNEXPECTED_MESSAGE: u8 = 10;
const BAD_RECORD_MAC: u8 = 20;
const BAD_CERTIFICATE: u8 = 42;
const UNKNOWN_CA: u8 = 48;
const ILLEGAL_PARAMETER: u8 = 47;
const DECODE_ERROR: u8 = 50;
const UNSUPPORTED_EXTENSION: u8 = 110;
const CLOSE_NOTIFY: u8 = 0;
const CCS_RECORD: &[u8] = &[20, 3, 3, 0, 1, 1];
const USER_CANCELED_RECORD: &[u8] = &[21, 3, 3, 0, 2, 1, 90];
const EMPTY_HANDSHAKE_RECORD: &[u8] = &[22, 3, 3, 0, 0];
const TLS12_RECORD: u16 = 0x0303;
const TLS12: u16 = 0x0303;
const SECP384R1: u16 = 0x0018;
const P384_SERVER: usize = 2;
const RECORD_MAJOR: u16 = 0xff00;
const RECORD_MAJOR_3: u16 = 0x0300;

fn refused(round: usize, alert: u8) -> Verdict {
    Verdict::Refused {
        round,
        class: Class::Sent(alert),
    }
}

fn retried(sc: &Scenario) -> bool {
    sc.versions != Versions::Tls12 && sc.group != 0
}

fn excuse_insert(sc: &Scenario, ours: &Verdict, theirs: &Verdict) -> Option<Excuse> {
    let r = sc.round;
    let connected = matches!(ours, Verdict::Connected { .. });
    let theirs_connected = matches!(theirs, Verdict::Connected { .. });
    let record = flight::inserted(sc);
    let closed = Verdict::Refused {
        round: r,
        class: Class::Received(CLOSE_NOTIFY),
    };
    if record == CCS_RECORD && connected && *theirs == refused(r, UNEXPECTED_MESSAGE) {
        Some(Excuse::CcsBeforeHello)
    } else if *ours == closed && theirs_connected {
        Some(Excuse::CloseNotifyMidHandshake)
    } else if record == USER_CANCELED_RECORD
        && *ours == refused(r, UNEXPECTED_MESSAGE)
        && theirs_connected
    {
        Some(Excuse::InterleavedUserCanceled)
    } else if record == EMPTY_HANDSHAKE_RECORD && connected && *theirs == refused(r, DECODE_ERROR) {
        Some(Excuse::EmptyHandshake)
    } else {
        None
    }
}

fn excuse_version(sc: &Scenario, ours: &Verdict, theirs: &Verdict) -> Option<Excuse> {
    let v = flight::record_version(sc);
    let r = sc.round;
    let connected = matches!(ours, Verdict::Connected { .. });
    let theirs_connected = matches!(theirs, Verdict::Connected { .. });
    if v == TLS12_RECORD {
        None
    } else if connected && *theirs == refused(r, DECODE_ERROR) {
        Some(Excuse::PlaintextRecordVersion)
    } else if v & RECORD_MAJOR == RECORD_MAJOR_3
        && *ours == refused(r, BAD_RECORD_MAC)
        && theirs_connected
    {
        Some(Excuse::CiphertextVersion)
    } else {
        None
    }
}

fn tls12_group(sc: &Scenario, ours: &Verdict, theirs: &Verdict) -> bool {
    let reached = matches!(
        theirs,
        Verdict::Connected {
            version: TLS12,
            group: SECP384R1,
            ..
        }
    );
    let offered = sc.versions == Versions::Tls12 && sc.group == P384_SERVER;
    (reached || offered) && *ours == refused(0, ILLEGAL_PARAMETER)
}

pub fn excuse(target: Target, sc: &Scenario, ours: &Verdict, theirs: &Verdict) -> Option<Excuse> {
    let r = sc.round;
    if target == Target::Web && tls12_group(sc, ours, theirs) {
        return Some(Excuse::Tls12Group);
    }
    match (sc.change, ours, theirs) {
        (
            _,
            Verdict::Refused {
                round: at,
                class: sent,
            },
            Verdict::Refused {
                round: their_at,
                class: their_sent,
            },
        ) if at == their_at && sent != their_sent => Some(Excuse::AlertChoice),
        (Change::Insert, _, _) => excuse_insert(sc, ours, theirs),
        (Change::RecordVersion, _, _) => excuse_version(sc, ours, theirs),
        (Change::Drop, Verdict::Stalled { round }, _)
            if sc.versions != Versions::Tls12
                && *round == r + 1
                && *theirs == refused(r, UNEXPECTED_MESSAGE) =>
        {
            Some(Excuse::CcsBeforeHello)
        }
        (Change::RestDrop, _, Verdict::Stalled { round })
            if *round == r + 1 && *ours == refused(r, UNEXPECTED_MESSAGE) =>
        {
            Some(Excuse::CcsDropped)
        }
        (Change::ShSuite, _, _)
            if retried(sc)
                && r == 0
                && *ours == refused(0, ILLEGAL_PARAMETER)
                && *theirs == refused(1, ILLEGAL_PARAMETER) =>
        {
            Some(Excuse::RetrySuite)
        }
        (_, _, Verdict::Rejected { round })
            if *round == r + 1 && *ours == refused(r, BAD_CERTIFICATE) =>
        {
            Some(Excuse::LeafDecode)
        }
        (Change::Flip | Change::ShAddExtension, _, Verdict::Rejected { round: 1 })
            if r == 0 && *ours == refused(0, UNSUPPORTED_EXTENSION) =>
        {
            Some(Excuse::ServerHelloExtension)
        }
        _ => None,
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Counts {
    pub inputs: u64,
    pub both_connect: u64,
    pub both_refuse: u64,
    pub both_stall: u64,
    pub changes: BTreeMap<Change, u64>,
    pub applied: BTreeMap<Change, u64>,
    pub versions: BTreeMap<u16, u64>,
    pub classes: BTreeMap<Class, u64>,
    pub excused: BTreeMap<Excuse, u64>,
    pub canary_armed: u64,
    pub canary_fired: u64,
    pub root_canary_armed: u64,
    pub root_canary_fired: u64,
    pub uneven: u64,
}

fn tally(counts: &mut Counts, o: &Outcome) {
    counts.inputs += 1;
    *counts.changes.entry(o.scenario.change).or_default() += 1;
    if o.applied {
        *counts.applied.entry(o.scenario.change).or_default() += 1;
    }
    match &o.theirs {
        Verdict::Connected { version, .. } => *counts.versions.entry(*version).or_default() += 1,
        Verdict::Refused { class, .. } => *counts.classes.entry(*class).or_default() += 1,
        Verdict::Stalled { .. } | Verdict::Rejected { .. } => {}
    }
}

fn canary(counts: &mut Counts, o: &Outcome) {
    let armed = o.scenario.change == Change::SigFlip
        && o.applied
        && connects(o.target, &o.scenario)
        && o.theirs
            == (Verdict::Refused {
                round: 0,
                class: Class::Sent(DECRYPT_ERROR),
            });
    if !armed {
        return;
    }
    counts.canary_armed += 1;
    let (p, t) = planted(o.target, &o.scenario, &AcceptAll, root(&o.scenario));
    assert!(
        p != t && excuse(o.target, &o.scenario, &p, &t).is_none(),
        "the accept-all canary didn't fire on {:?}: {p:?} against {t:?}",
        o.scenario
    );
    counts.canary_fired += 1;
}

fn root_canary(counts: &mut Counts, o: &Outcome) {
    let armed = o.target == Target::Web
        && o.scenario.change == Change::None
        && connects(o.target, &o.scenario)
        && matches!(o.theirs, Verdict::Connected { .. });
    if !armed {
        return;
    }
    counts.root_canary_armed += 1;
    let (p, t) = planted(o.target, &o.scenario, &AwsLc, foreign_root(&o.scenario));
    assert!(
        matches!(
            p,
            Verdict::Refused {
                class: Class::Sent(UNKNOWN_CA),
                ..
            }
        ) && excuse(o.target, &o.scenario, &p, &t).is_none(),
        "the foreign-root canary didn't fire on {:?}: {p:?} against {t:?}",
        o.scenario
    );
    counts.root_canary_fired += 1;
}

fn connects(target: Target, sc: &Scenario) -> bool {
    target == Target::Link || sc.versions != Versions::Tls12 || sc.group != P384_SERVER
}

pub fn check(target: Target, data: &[u8], counts: &mut Counts) {
    let o = compare(target, data);
    if !o.even {
        counts.uneven += 1;
        return;
    }
    tally(counts, &o);
    if o.scenario.change == Change::None && connects(o.target, &o.scenario) {
        assert!(
            matches!(o.ours, Verdict::Connected { echoed: true, .. }),
            "an unchanged relay didn't connect {:?}: {:?}",
            o.scenario,
            o.ours
        );
    }
    if o.ours == o.theirs {
        match o.ours {
            Verdict::Connected { .. } => counts.both_connect += 1,
            Verdict::Refused { .. } => counts.both_refuse += 1,
            Verdict::Stalled { .. } | Verdict::Rejected { .. } => counts.both_stall += 1,
        }
    } else if let Some(e) = excuse(o.target, &o.scenario, &o.ours, &o.theirs) {
        *counts.excused.entry(e).or_default() += 1;
    } else {
        panic!(
            "unexpected disagreement on {:?}:\n  tls-client {:?}\n  rustls     {:?}",
            o.scenario, o.ours, o.theirs
        );
    }
    canary(counts, &o);
    root_canary(counts, &o);
}
