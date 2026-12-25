use std::collections::{BTreeMap, BTreeSet, VecDeque};

use anon_rpc_tor::cell::{self, CIRC_ID_LEN, CIRC_ID_LEN_VERSIONS, Command, RawCell};
use anon_rpc_tor::circuit::{DESTROY_REASON_PROTOCOL, Ntor3Request};
use anon_rpc_tor::congestion::flow::{self, XonRate};
use anon_rpc_tor::crypt::{Body, SendmeTag};
use anon_rpc_tor::relay::{
    self as relay_msg, HANDSHAKE_NTOR, HANDSHAKE_NTOR_V3, RelayCell, RelayCommand,
};
use anon_rpc_tor::rng::Drbg;

use crate::identity::{Identity, certs_body};
use crate::onion::{self as service, COOKIE_LEN, ServiceLayer};
use crate::relay_crypt::HopLayer;
use crate::server::{self, Created};

const DESTROY_REASON_RESOURCELIMIT: u8 = 5;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Behavior {
    Honest,
    LieOnCreate,
    CorruptBackward,
    DataBeforeConnected,
    StrayStream,
    BadExtensions,
    Silent,
    SilentExit,
    RefusingExit,
    ThrottlingExit,
    SlowCache,
    LyingCache,
    TruncatingCache,
    ResetCache,
    RefusingCreate,
    LyingClock,
    Legacy,
}

pub const LYING_CLOCK_BEHIND_S: u64 = 3 * 24 * 3_600;
pub const LYING_CERTS_EXPIRED_S: u64 = 24 * 3_600;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Event {
    Begin {
        circuit: (usize, u32),
        exit: usize,
        host: String,
        flags: u32,
    },
    DirRequest {
        relay: usize,
        path: String,
    },
    Negotiated {
        relay: usize,
        congestion_control: bool,
        cgo: bool,
        offered: bool,
    },
    Introduce {
        relay: usize,
        accepted: bool,
    },
    Rendezvous {
        relay: usize,
    },
    OnionBegin {
        relay: usize,
    },
    Create {
        relay: usize,
    },
    Stalled {
        circuit: (usize, u32),
    },
    FirstData {
        circuit: (usize, u32),
        with_begin: bool,
    },
    FirstTurn {
        request: u64,
        overtaken: u32,
    },
    MicrodescRequest {
        with_begin: bool,
    },
    Destroyed {
        circuit: (usize, u32),
    },
    OnionCell {
        relay: usize,
        command: u8,
        data: Vec<u8>,
    },
    FlowFault {
        relay: usize,
        role: &'static str,
        fault: &'static str,
    },
}

#[derive(Clone, Debug, Default)]
pub struct DirService {
    pub docs: crate::dirauth::Docs,
    pub encodings: Vec<crate::compress::Encoding>,
}

const NO_EXTENSIONS: [u8; 1] = [0];
pub const SENDME_INC_CELLS: u8 = 31;
const CC_RESPONSE: [u8; 4] = [1, 2, 1, SENDME_INC_CELLS];
const END_REASON_DONE: u8 = 6;
const THROTTLE_FROM_BYTES: usize = 130_000;
const THROTTLE_HOLD_BYTES: usize = 250_000;
const THROTTLE_KILOBYTES_PER_S: std::num::NonZeroU32 = std::num::NonZeroU32::new(10).unwrap();
const END_REASON_MISC: u8 = 1;
const END_REASON_EXITPOLICY: u8 = 4;
const REQUEST_LEN_MAX: usize = 32_768;
const FIXED_SENDME_INC_CELLS: u32 = 100;
const STREAM_SENDME_INC_CELLS: u32 = 50;
const CIRCUIT_WINDOW_CELLS: u32 = 1_000;
const STREAM_WINDOW_CELLS: u32 = 500;
const TRUNCATED_EXTENSIONS: [u8; 1] = [1];

fn request_of(host: &str) -> Option<u64> {
    let (name, _) = host.split_once(".sim")?;
    let (_, request) = name.rsplit_once("-req")?;
    request.parse().ok()
}

fn extensions_ok(message: &[u8]) -> bool {
    let Some((&count, mut rest)) = message.split_first() else {
        return false;
    };
    for _ in 0..count {
        let Some(&[_, len]) = rest.get(..2) else {
            return false;
        };
        let Some(after) = rest.get(2 + usize::from(len)..) else {
            return false;
        };
        rest = after;
    }
    rest.is_empty()
}

pub struct Relay {
    pub identity: Identity,
    pub address: [u8; 4],
    pub behavior: Behavior,
    pub cgo: bool,
}

pub struct Hop {
    relay: usize,
    pub layer: HopLayer,
    prev: Option<usize>,
    pub next: Option<usize>,
    circ_id: u32,
    streams: Vec<u16>,
    dir_streams: BTreeMap<u16, Vec<u8>>,
    served_dir: bool,
    sendme_inc: u32,
    data_cells: u32,
    sendme_ends: Vec<u64>,
    stream_cells: BTreeMap<u16, u32>,
    waiting: BTreeMap<u16, Waiting>,
    rend_cookie: Option<[u8; COOKIE_LEN]>,
    joined: Option<Joined>,
    acks: Acks,
    held: VecDeque<(RelayCommand, u16, Vec<u8>)>,
    xoffed: BTreeSet<u16>,
    role: &'static str,
}

impl Hop {
    fn holds(&self, command: RelayCommand, stream_id: u16) -> bool {
        command == RelayCommand::Data
            && (!self.acks.open(self.sendme_inc, stream_id) || self.xoffed.contains(&stream_id))
    }
}

#[derive(Default)]
struct Acks {
    sent: u32,
    acked: u32,
    tags: VecDeque<SendmeTag>,
    stream_sent: BTreeMap<u16, u32>,
    stream_acked: BTreeMap<u16, u32>,
}

impl Acks {
    fn open(&self, inc: u32, stream: u16) -> bool {
        if self.sent - self.acked * inc >= CIRCUIT_WINDOW_CELLS {
            return false;
        }
        let sent = self.stream_sent.get(&stream).copied().unwrap_or(0);
        let acked = self.stream_acked.get(&stream).copied().unwrap_or(0);
        inc != FIXED_SENDME_INC_CELLS
            || sent - acked * STREAM_SENDME_INC_CELLS < STREAM_WINDOW_CELLS
    }

    fn sent(&mut self, inc: u32, stream: u16, tag: SendmeTag) -> Option<&'static str> {
        self.sent += 1;
        if self.sent.is_multiple_of(inc) {
            self.tags.push_back(tag);
        }
        if self.sent - self.acked * inc > CIRCUIT_WINDOW_CELLS {
            return Some("data past the circuit window without a SENDME");
        }
        if inc != FIXED_SENDME_INC_CELLS {
            return None;
        }
        let sent = self.stream_sent.entry(stream).or_default();
        *sent += 1;
        let acked = self.stream_acked.get(&stream).copied().unwrap_or(0);
        (*sent - acked * STREAM_SENDME_INC_CELLS > STREAM_WINDOW_CELLS)
            .then_some("data past a stream window without a SENDME")
    }

    fn sendme(&mut self, inc: u32, stream: u16, data: &[u8]) -> Option<&'static str> {
        if stream != 0 {
            if inc != FIXED_SENDME_INC_CELLS {
                return Some("a stream SENDME at a hop with congestion control");
            }
            let acked = self.stream_acked.entry(stream).or_default();
            *acked += 1;
            let sent = self.stream_sent.get(&stream).copied().unwrap_or(0);
            return (*acked * STREAM_SENDME_INC_CELLS > sent)
                .then_some("a stream SENDME before its window");
        }
        let Some(expected) = self.tags.pop_front() else {
            return Some("a circuit SENDME before its window");
        };
        self.acked += 1;
        match relay_msg::parse_sendme(data) {
            Ok(Some(tag)) if tag == expected.as_slice() => None,
            Ok(Some(_)) => Some("a circuit SENDME with another cell's tag"),
            Ok(None) | Err(_) => Some("a circuit SENDME without a tag"),
        }
    }
}

struct Waiting {
    request: u64,
    overtaken: BTreeMap<u16, u32>,
}

pub struct Joined {
    layer: ServiceLayer,
    streams: Vec<u16>,
    data_cells: u32,
    acks: Acks,
}

pub struct Link {
    pub relay: usize,
    pub from_client: Vec<u8>,
    pub to_client: Vec<u8>,
    pub arrived: Vec<u8>,
    pub open: bool,
    pub circuits: BTreeMap<u32, usize>,
    carried: bool,
    extended: bool,
    taken: usize,
    written_from: BTreeMap<u64, usize>,
    last_cell_ms: Option<u64>,
    user_circuit_ms: Option<u64>,
    pub fed: u64,
    pub out_moved: u64,
    sends: VecDeque<(usize, u64)>,
}

impl Link {
    pub fn new(relay: usize) -> Self {
        Self {
            relay,
            from_client: Vec::new(),
            to_client: Vec::new(),
            arrived: Vec::new(),
            open: false,
            circuits: BTreeMap::new(),
            carried: false,
            extended: false,
            taken: 0,
            written_from: BTreeMap::new(),
            last_cell_ms: None,
            user_circuit_ms: None,
            fed: 0,
            out_moved: 0,
            sends: VecDeque::new(),
        }
    }

    pub fn note_first_write(&mut self, request: u64) {
        let sent = self.taken + self.from_client.len();
        self.written_from.entry(request).or_insert(sent);
    }

    pub fn note_send(&mut self) {
        let end = self.taken + self.from_client.len();
        self.sends.push_back((end, self.fed));
    }

    fn fed_at_send(&mut self) -> u64 {
        // Bound: each turn removes one send the relay has read past.
        while self.sends.front().is_some_and(|&(end, _)| end < self.taken) {
            self.sends.pop_front();
        }
        self.sends.front().map_or(self.fed, |&(_, fed)| fed)
    }

    fn out_end(&self) -> u64 {
        self.out_moved + self.to_client.len() as u64
    }

    fn overtakes(&self, request: u64) -> bool {
        self.written_from
            .get(&request)
            .is_some_and(|from| self.taken > *from)
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct PaddingLog {
    pub cells: u64,
    pub negotiations: u64,
    pub faults: Vec<String>,
}

pub const PAD_SLACK_MS: u64 = 20;
pub const CWND_INIT_CELLS: u32 = 124;
pub const GAMMA_CELLS_MAX: u32 = 248;
pub const GROWTH_PER_SENDME_CELLS_MAX: u32 = 16;
const WINDOW_FAULTS_KEPT_MAX: usize = 8;

#[expect(
    clippy::struct_excessive_bools,
    reason = "each flag is an independent fact, not a state"
)]
pub struct Network {
    pub relays: Vec<Relay>,
    pub hops: Vec<Option<Hop>>,
    pub rng: Drbg,
    pub now_s: u64,
    pub now_ms: u64,
    pub pad_window_ms: (u64, u64),
    pub pad_slack_ms: u64,
    pub padding: PaddingLog,
    pub dir: DirService,
    pub events: Vec<Event>,
    pub refused_creates_ms: Vec<(usize, u64)>,
    pub onion: Option<crate::onion::Service>,
    pending_back: Vec<(usize, RelayCommand, u16, Vec<u8>)>,
    last_cc: bool,
    last_cgo: bool,
    begun_now: BTreeSet<(usize, u16)>,
    fed: BTreeSet<(usize, u16)>,
    throttled: BTreeMap<(usize, u16), usize>,
    pub held_xoffs: Vec<(usize, u16)>,
    pub refuse_extends: bool,
    pub police_window: bool,
    pub window_faults: Vec<String>,
}

pub const CELLS_PER_STEP_MAX: usize = 8_192;

impl Network {
    pub fn new(relays: Vec<Relay>, rng: Drbg, now_s: u64) -> Self {
        Self {
            relays,
            hops: Vec::new(),
            rng,
            now_s,
            now_ms: 0,
            pad_window_ms: (
                u64::from(anon_rpc_tor::client::ITO_LOW_MS_DEFAULT),
                u64::from(anon_rpc_tor::client::ITO_HIGH_MS_DEFAULT),
            ),
            pad_slack_ms: PAD_SLACK_MS,
            padding: PaddingLog::default(),
            dir: DirService::default(),
            events: Vec::new(),
            refused_creates_ms: Vec::new(),
            onion: None,
            pending_back: Vec::new(),
            last_cc: false,
            last_cgo: false,
            begun_now: BTreeSet::new(),
            fed: BTreeSet::new(),
            throttled: BTreeMap::new(),
            held_xoffs: Vec::new(),
            refuse_extends: false,
            police_window: false,
            window_faults: Vec::new(),
        }
    }

    pub fn release_xoffs(&mut self, link: &mut Link) -> bool {
        let held = std::mem::take(&mut self.held_xoffs);
        let mut released = false;
        for (at, stream_id) in held {
            let first = self.first_hop(at);
            if link.circuits.values().any(|hop| *hop == first) {
                let xon = flow::encode_xon(XonRate::Unlimited);
                self.send_back(link, at, RelayCommand::Xon, stream_id, &xon);
                released = true;
            } else {
                self.held_xoffs.push((at, stream_id));
            }
        }
        released
    }

    fn throttle(&mut self, link: &mut Link, at: usize, stream_id: u16, len: usize) {
        let count = self.throttled.entry((at, stream_id)).or_insert(0);
        let before = *count;
        *count += len;
        let after = *count;
        if before < THROTTLE_FROM_BYTES && after >= THROTTLE_FROM_BYTES {
            let rate = XonRate::Limited(THROTTLE_KILOBYTES_PER_S);
            self.send_back(
                link,
                at,
                RelayCommand::Xoff,
                stream_id,
                &flow::encode_xoff(),
            );
            self.send_back(
                link,
                at,
                RelayCommand::Xon,
                stream_id,
                &flow::encode_xon(rate),
            );
        }
        if before < THROTTLE_HOLD_BYTES && after >= THROTTLE_HOLD_BYTES {
            self.send_back(
                link,
                at,
                RelayCommand::Xoff,
                stream_id,
                &flow::encode_xoff(),
            );
            self.held_xoffs.push((at, stream_id));
        }
    }

    pub fn relay_by_ed(&self, ed_id: &[u8; 32]) -> Option<usize> {
        self.relays
            .iter()
            .position(|relay| &relay.identity.ed_id() == ed_id)
    }

    pub fn relay_by_rsa(&self, rsa_id: &[u8; 20]) -> Option<usize> {
        self.relays
            .iter()
            .position(|relay| &relay.identity.rsa_id() == rsa_id)
    }

    pub fn serve(&mut self, link: &mut Link) {
        self.begun_now.clear();
        let mut from = 0;
        for _ in 0..CELLS_PER_STEP_MAX {
            let circ_id_len = if link.open {
                CIRC_ID_LEN
            } else {
                CIRC_ID_LEN_VERSIONS
            };
            let decoded = cell::decode(&link.from_client[from..], circ_id_len)
                .expect("the client sends cells the codec reads");
            let Some((raw, used)) = decoded else {
                link.from_client.drain(..from);
                return self.flush_pending(link);
            };
            let (circ_id, command, body) = (raw.circ_id, raw.command, raw.body.to_owned());
            from += used;
            link.taken += used;
            self.judge_padding(link, command, &body);
            self.on_cell(
                link,
                &RawCell {
                    circ_id,
                    command,
                    body: &body,
                },
            );
        }
        panic!("more than {CELLS_PER_STEP_MAX} cells in one step");
    }

    pub fn judge_silence(&mut self, link: &Link) {
        let (_, high_ms) = self.pad_window_ms;
        let Some(last_ms) = link.last_cell_ms.filter(|_| link.user_circuit_ms.is_some()) else {
            return;
        };
        let gap_ms = self.now_ms.saturating_sub(last_ms);
        if gap_ms > high_ms + self.pad_slack_ms {
            self.padding.faults.push(format!(
                "relay {}: a channel with user circuits was silent for {gap_ms} ms from {last_ms} ms, past nf_ito_high {high_ms} ms",
                link.relay
            ));
        }
    }

    fn judge_padding(&mut self, link: &mut Link, command: Command, body: &[u8]) {
        self.judge_silence(link);
        let (low_ms, _) = self.pad_window_ms;
        match command {
            Command::Padding => {
                self.padding.cells += 1;
                let gap_ms = link
                    .last_cell_ms
                    .map_or(u64::MAX, |last_ms| self.now_ms.saturating_sub(last_ms));
                if link.user_circuit_ms.is_none() {
                    self.padding.faults.push(format!(
                        "relay {}: padding at {} ms on a channel that carries no user circuit",
                        link.relay, self.now_ms
                    ));
                } else if gap_ms + self.pad_slack_ms < low_ms {
                    self.padding.faults.push(format!(
                        "relay {}: padding at {} ms, {gap_ms} ms after the last cell, under nf_ito_low {low_ms} ms",
                        link.relay, self.now_ms
                    ));
                }
            }
            Command::PaddingNegotiate => self.answer_negotiation(link, body),
            Command::Create2 => {
                link.user_circuit_ms.get_or_insert(self.now_ms);
            }
            _ => {}
        }
        link.last_cell_ms = Some(self.now_ms);
    }

    fn answer_negotiation(&mut self, link: &Link, body: &[u8]) {
        const VERSION: u8 = 0;
        const STOP: u8 = 1;
        const START: u8 = 2;
        self.padding.negotiations += 1;
        let well_formed = matches!(body, [VERSION, STOP | START, ..] if body.len() >= 6);
        if !well_formed {
            self.padding.faults.push(format!(
                "relay {}: a PADDING_NEGOTIATE body that padding-spec does not define",
                link.relay
            ));
        }
    }

    pub fn on_cell(&mut self, link: &mut Link, raw: &RawCell<'_>) {
        match raw.command {
            Command::Versions => self.open_link(link),
            Command::CreateFast | Command::Create2 => self.create(link, raw),
            Command::Relay | Command::RelayEarly => {
                if let Some(&hop) = link.circuits.get(&raw.circ_id) {
                    let mut body: Body = raw.body.try_into().expect("a fixed cell body");
                    self.forward(link, hop, &mut body, raw.command as u8);
                }
            }
            Command::Destroy => {
                if let Some(hop) = link.circuits.remove(&raw.circ_id) {
                    self.check_acknowledged(hop);
                    self.drop_chain(hop);
                    self.events.push(Event::Destroyed {
                        circuit: (link.relay, raw.circ_id),
                    });
                }
            }
            _ => {}
        }
    }

    fn open_link(&mut self, link: &mut Link) {
        assert!(!link.open, "the client sent VERSIONS twice");
        let relay = &self.relays[link.relay];
        let out = &mut link.to_client;
        cell::encode_var(
            0,
            Command::Versions,
            &[0, 4, 0, 5],
            CIRC_ID_LEN_VERSIONS,
            out,
        );
        cell::encode_var(
            0,
            Command::Certs,
            &certs_body(&relay.identity.certs()),
            CIRC_ID_LEN,
            out,
        );
        let mut challenge = self.rng.array::<32>().to_vec();
        challenge.extend_from_slice(&[0, 1, 0, 3]);
        cell::encode_var(0, Command::AuthChallenge, &challenge, CIRC_ID_LEN, out);
        let claimed_s = if relay.behavior == Behavior::LyingClock {
            self.now_s - LYING_CLOCK_BEHIND_S
        } else {
            self.now_s
        };
        let mut netinfo = u32::try_from(claimed_s)
            .expect("time fits")
            .to_be_bytes()
            .to_vec();
        netinfo.extend_from_slice(&[4, 4, 192, 0, 2, 1, 1, 4, 4]);
        netinfo.extend_from_slice(&relay.address);
        cell::encode_fixed(0, Command::Netinfo, &netinfo, out);
        link.open = true;
    }

    fn handshake(&mut self, relay: usize, htype: Option<u16>, onionskin: &[u8]) -> Option<Created> {
        self.last_cc = false;
        self.last_cgo = false;
        let identity = &self.relays[relay].identity;
        let mut created = match htype {
            None => server::fast(onionskin, &mut self.rng),
            Some(HANDSHAKE_NTOR) => server::ntor(identity, onionskin, &mut self.rng),
            Some(HANDSHAKE_NTOR_V3) if self.relays[relay].behavior == Behavior::Legacy => {
                self.events.push(Event::FlowFault {
                    relay,
                    role: "legacy",
                    fault: "an ntor v3 handshake, which its protocols don't list",
                });
                None
            }
            Some(HANDSHAKE_NTOR_V3) => self.ntor3(relay, onionskin),
            Some(_) => None,
        }?;
        if self.relays[relay].behavior == Behavior::LieOnCreate {
            created.reply[0] ^= 1;
        }
        Some(created)
    }

    fn ntor3(&mut self, relay: usize, onionskin: &[u8]) -> Option<Created> {
        let bad = self.relays[relay].behavior == Behavior::BadExtensions;
        let offered = self.relays[relay].cgo;
        let requested = std::cell::Cell::new(None);
        let answer = |client: &[u8]| {
            if !extensions_ok(client) {
                return None;
            }
            let request = Ntor3Request::of(client)?;
            if request == Ntor3Request::Cgo && !offered {
                return None;
            }
            requested.set(Some(request));
            Some(match (bad, request.congestion_control()) {
                (true, _) => TRUNCATED_EXTENSIONS.to_vec(),
                (false, true) => CC_RESPONSE.to_vec(),
                (false, false) => NO_EXTENSIONS.to_vec(),
            })
        };
        let identity = &self.relays[relay].identity;
        let created = server::ntor3(identity, onionskin, &answer, &mut self.rng);
        let request = requested.get().unwrap_or(Ntor3Request::Plain);
        self.last_cc = request.congestion_control();
        self.last_cgo = request == Ntor3Request::Cgo;
        self.events.push(Event::Negotiated {
            relay,
            congestion_control: self.last_cc,
            cgo: self.last_cgo,
            offered,
        });
        created
    }

    fn create(&mut self, link: &mut Link, raw: &RawCell<'_>) {
        if self.relays[link.relay].behavior == Behavior::Silent {
            return;
        }
        if self.relays[link.relay].behavior == Behavior::RefusingCreate
            && raw.command == Command::Create2
        {
            self.refused_creates_ms.push((link.relay, self.now_ms));
            cell::encode_fixed(
                raw.circ_id,
                Command::Destroy,
                &[DESTROY_REASON_RESOURCELIMIT],
                &mut link.to_client,
            );
            return;
        }
        let (htype, onionskin) = if raw.command == Command::CreateFast {
            (None, raw.body)
        } else {
            let htype = u16::from_be_bytes([raw.body[0], raw.body[1]]);
            let len = usize::from(u16::from_be_bytes([raw.body[2], raw.body[3]]));
            (Some(htype), &raw.body[4..4 + len])
        };
        let Some(created) = self.handshake(link.relay, htype, onionskin) else {
            cell::encode_fixed(
                raw.circ_id,
                Command::Destroy,
                &[DESTROY_REASON_PROTOCOL],
                &mut link.to_client,
            );
            return;
        };
        let hop = self.push_hop(link.relay, &created, None, raw.circ_id);
        link.circuits.insert(raw.circ_id, hop);
        link.carried = true;
        self.events.push(Event::Create { relay: link.relay });
        if htype.is_none() {
            cell::encode_fixed(
                raw.circ_id,
                Command::CreatedFast,
                &created.reply,
                &mut link.to_client,
            );
        } else {
            let mut body = u16::try_from(created.reply.len())
                .expect("short reply")
                .to_be_bytes()
                .to_vec();
            body.extend_from_slice(&created.reply);
            cell::encode_fixed(raw.circ_id, Command::Created2, &body, &mut link.to_client);
        }
    }

    fn push_hop(
        &mut self,
        relay: usize,
        created: &Created,
        prev: Option<usize>,
        circ_id: u32,
    ) -> usize {
        self.hops.push(Some(Hop {
            relay,
            layer: HopLayer::new(&created.material, self.last_cgo),
            prev,
            next: None,
            circ_id,
            streams: Vec::new(),
            dir_streams: BTreeMap::new(),
            served_dir: false,
            sendme_inc: if self.last_cc {
                u32::from(SENDME_INC_CELLS)
            } else {
                FIXED_SENDME_INC_CELLS
            },
            data_cells: 0,
            sendme_ends: Vec::new(),
            stream_cells: BTreeMap::new(),
            waiting: BTreeMap::new(),
            rend_cookie: None,
            joined: None,
            acks: Acks::default(),
            held: VecDeque::new(),
            xoffed: BTreeSet::new(),
            role: "middle",
        }));
        self.hops.len() - 1
    }

    pub fn hop(&mut self, index: usize) -> &mut Hop {
        self.hops[index].as_mut().expect("a live hop")
    }

    fn forward(&mut self, link: &mut Link, first: usize, body: &mut Body, ad: u8) {
        let mut at = first;
        for _ in 0..self.hops.len() {
            if let Some(tag) = self.hop(at).layer.decrypt_forward(ad, body) {
                let data = self
                    .hop(at)
                    .layer
                    .format()
                    .decode(body)
                    .ok()
                    .filter(|cell| cell.command == RelayCommand::Data as u8)
                    .map(|cell| cell.stream_id);
                self.handle(link, at, body);
                if let Some(stream) = data
                    && self.hops[at].is_some()
                {
                    self.count_data(link, at, &tag);
                    self.count_stream_data(link, at, stream);
                }
                return;
            }
            let Some(next) = self.hop(at).next else {
                if self.hop(at).joined.is_some() {
                    return self.deliver_to_service(link, first, at, body);
                }
                self.destroy_from_first(link, first);
                return;
            };
            at = next;
        }
        panic!("a hop chain longer than every hop");
    }

    pub fn destroy_from_first(&mut self, link: &mut Link, first: usize) {
        let circ_id = self.hop(first).circ_id;
        link.circuits.remove(&circ_id);
        self.drop_chain(first);
        cell::encode_fixed(
            circ_id,
            Command::Destroy,
            &[DESTROY_REASON_PROTOCOL],
            &mut link.to_client,
        );
    }

    fn check_acknowledged(&mut self, first: usize) {
        let mut at = Some(first);
        for _ in 0..self.hops.len() {
            let Some(index) = at else { return };
            let Some(hop) = self.hops[index].as_ref() else {
                return;
            };
            let unacked = !hop.acks.tags.is_empty()
                || hop
                    .joined
                    .as_ref()
                    .is_some_and(|joined| !joined.acks.tags.is_empty());
            at = hop.next;
            if unacked {
                self.flow_fault(index, Some("a full window the client never acknowledged"));
            }
        }
    }

    fn drop_chain(&mut self, first: usize) {
        let mut at = Some(first);
        for _ in 0..self.hops.len() {
            let Some(index) = at else { return };
            at = self.hops[index].take().and_then(|hop| hop.next);
        }
    }

    pub fn holds_no_path(&self, link: &Link) -> bool {
        link.open
            && link.carried
            && !link.extended
            && link.circuits.values().all(|&first| {
                self.hops
                    .get(first)
                    .and_then(Option::as_ref)
                    .is_none_or(|hop| hop.next.is_none() && hop.served_dir)
            })
    }

    pub fn handle(&mut self, link: &mut Link, at: usize, body: &Body) {
        let format = self.hop(at).layer.format();
        let cell = format.decode(body).expect("the client frames relay cells");
        let (command, stream_id, data) = (cell.command, cell.stream_id, cell.data.to_vec());
        let role = match RelayCommand::from_u8(command) {
            Some(RelayCommand::BeginDir) => Some("directory"),
            Some(RelayCommand::Begin) => Some("exit"),
            Some(RelayCommand::EstablishRendezvous) => Some("rendezvous"),
            Some(RelayCommand::Introduce1) => Some("introduction"),
            _ => None,
        };
        if let Some(role) = role {
            self.hop(at).role = role;
        }
        match RelayCommand::from_u8(command) {
            Some(RelayCommand::Extend2) => self.extend(link, at, &data),
            Some(RelayCommand::BeginDir) => {
                self.hop(at).dir_streams.insert(stream_id, Vec::new());
                self.hop(at).served_dir = true;
                self.begun_now.insert((at, stream_id));
                self.send_back(link, at, RelayCommand::Connected, stream_id, &[]);
            }
            Some(RelayCommand::Data) if self.hop(at).dir_streams.contains_key(&stream_id) => {
                let first = self
                    .hop(at)
                    .dir_streams
                    .get(&stream_id)
                    .is_some_and(Vec::is_empty);
                if first && data.starts_with(b"GET /tor/micro/d/") {
                    let with_begin = self.begun_now.contains(&(at, stream_id));
                    self.events.push(Event::MicrodescRequest { with_begin });
                }
                self.dir_data(link, at, stream_id, &data);
            }
            Some(RelayCommand::Begin) => {
                self.log_begin(link, at, stream_id, &data);
                let relay = self.hop(at).relay;
                if self.relays[relay].behavior == Behavior::SilentExit {
                    return;
                }
                if self.relays[relay].behavior == Behavior::RefusingExit {
                    let reason = [END_REASON_EXITPOLICY];
                    return self.send_back(link, at, RelayCommand::End, stream_id, &reason);
                }
                self.hop(at).streams.push(stream_id);
                self.begun_now.insert((at, stream_id));
                if self.relays[relay].behavior == Behavior::DataBeforeConnected {
                    self.send_back(link, at, RelayCommand::Data, stream_id, b"early");
                }
                let mut connected = [192, 0, 2, 80].to_vec();
                connected.extend_from_slice(&300u32.to_be_bytes());
                self.send_back(link, at, RelayCommand::Connected, stream_id, &connected);
            }
            Some(RelayCommand::Data) => {
                if self.hop(at).streams.contains(&stream_id) {
                    self.log_turn(link, at, stream_id);
                    if self.fed.insert((at, stream_id)) {
                        let with_begin = self.begun_now.contains(&(at, stream_id));
                        let first = self.first_hop(at);
                        let circuit = (link.relay, self.hop(first).circ_id);
                        self.events.push(Event::FirstData {
                            circuit,
                            with_begin,
                        });
                    }
                    let relay = self.hop(at).relay;
                    if self.relays[relay].behavior == Behavior::ThrottlingExit {
                        self.throttle(link, at, stream_id, data.len());
                    }
                    self.send_back(link, at, RelayCommand::Data, stream_id, &data);
                    if self.relays[relay].behavior == Behavior::StrayStream {
                        self.send_back(link, at, RelayCommand::Data, stream_id ^ 0x8000, b"stray");
                    }
                }
            }
            Some(RelayCommand::End) => self.client_end(link, at, stream_id),
            Some(RelayCommand::EstablishRendezvous) => {
                self.log_onion(at, command, &data);
                self.establish_rendezvous(link, at, &data);
            }
            Some(RelayCommand::Introduce1) => {
                self.log_onion(at, command, &data);
                self.introduce(link, at, &data);
            }
            Some(RelayCommand::Sendme) => {
                let hop = self.hop(at);
                let fault = hop.acks.sendme(hop.sendme_inc, stream_id, &data);
                self.flow_fault(at, fault);
                self.release_held(link, at);
            }
            Some(command @ (RelayCommand::Xoff | RelayCommand::Xon)) => {
                self.client_xon_xoff(link, at, command, stream_id, &data);
            }
            _ => {}
        }
    }

    fn client_end(&mut self, link: &mut Link, at: usize, stream_id: u16) {
        self.fed.remove(&(at, stream_id));
        let hop = self.hop(at);
        hop.streams.retain(|&s| s != stream_id);
        hop.dir_streams.remove(&stream_id);
        hop.stream_cells.remove(&stream_id);
        hop.waiting.remove(&stream_id);
        if hop.xoffed.remove(&stream_id) {
            self.release_held(link, at);
        }
    }

    fn client_xon_xoff(
        &mut self,
        link: &mut Link,
        at: usize,
        command: RelayCommand,
        stream_id: u16,
        data: &[u8],
    ) {
        let hop = self.hop(at);
        let parsed = if command == RelayCommand::Xoff {
            flow::parse_xoff(data).is_ok()
        } else {
            flow::parse_xon(data).is_ok()
        };
        let fault = if hop.sendme_inc == FIXED_SENDME_INC_CELLS {
            Some("an XON or XOFF at a hop without congestion control")
        } else if !hop.streams.contains(&stream_id) || !parsed {
            Some("an XON or XOFF for no open stream")
        } else {
            None
        };
        if fault.is_some() {
            return self.flow_fault(at, fault);
        }
        if command == RelayCommand::Xoff {
            hop.xoffed.insert(stream_id);
        } else {
            hop.xoffed.remove(&stream_id);
            self.release_held(link, at);
        }
    }

    fn flow_fault(&mut self, at: usize, fault: Option<&'static str>) {
        if let Some(fault) = fault {
            let hop = self.hop(at);
            let (relay, role) = (hop.relay, hop.role);
            let role = if hop.joined.is_some() {
                "joined rendezvous"
            } else {
                role
            };
            self.events.push(Event::FlowFault { relay, role, fault });
        }
    }

    fn extend(&mut self, link: &mut Link, at: usize, data: &[u8]) {
        link.extended = true;
        if self.refuse_extends {
            let first = self.first_hop(at);
            return self.destroy_from_first(link, first);
        }
        let mut pos = 1;
        let mut target = None;
        for _ in 0..data[0] {
            let (kind, len) = (data[pos], usize::from(data[pos + 1]));
            let value = &data[pos + 2..pos + 2 + len];
            match kind {
                2 => target = target.or_else(|| self.relay_by_rsa(value.try_into().ok()?)),
                3 => target = target.or_else(|| self.relay_by_ed(value.try_into().ok()?)),
                _ => {}
            }
            pos += 2 + len;
        }
        let htype = u16::from_be_bytes([data[pos], data[pos + 1]]);
        let len = usize::from(u16::from_be_bytes([data[pos + 2], data[pos + 3]]));
        let onionskin = data[pos + 4..pos + 4 + len].to_vec();
        if target.is_some_and(|relay| self.relays[relay].behavior == Behavior::Silent) {
            let first = self.first_hop(at);
            let circ_id = self.hop(first).circ_id;
            self.events.push(Event::Stalled {
                circuit: (link.relay, circ_id),
            });
            return;
        }
        let created =
            target.and_then(|relay| Some((relay, self.handshake(relay, Some(htype), &onionskin)?)));
        let Some((relay, created)) = created else {
            self.send_back(
                link,
                at,
                RelayCommand::Truncated,
                0,
                &[DESTROY_REASON_PROTOCOL],
            );
            return;
        };
        let next = self.push_hop(relay, &created, Some(at), 0);
        self.hop(at).next = Some(next);
        let mut reply = u16::try_from(created.reply.len())
            .expect("short reply")
            .to_be_bytes()
            .to_vec();
        reply.extend_from_slice(&created.reply);
        self.send_back(link, at, RelayCommand::Extended2, 0, &reply);
    }

    pub fn send_back(
        &mut self,
        link: &mut Link,
        from: usize,
        command: RelayCommand,
        stream_id: u16,
        data: &[u8],
    ) {
        let flow = matches!(
            command,
            RelayCommand::Sendme | RelayCommand::Xon | RelayCommand::Xoff
        );
        let hop = self.hop(from);
        let blocked = hop.holds(command, stream_id)
            || hop.held.iter().any(|(_, held_id, _)| *held_id == stream_id);
        if blocked && !flow {
            hop.held.push_back((command, stream_id, data.to_vec()));
            return;
        }
        self.send_now(link, from, command, stream_id, data);
    }

    fn release_held(&mut self, link: &mut Link, at: usize) {
        let mut stuck: BTreeSet<u16> = BTreeSet::new();
        for _ in 0..self.hop(at).held.len() {
            let hop = self.hop(at);
            let Some((command, stream_id, data)) = hop.held.pop_front() else {
                return;
            };
            if stuck.contains(&stream_id) || hop.holds(command, stream_id) {
                stuck.insert(stream_id);
                hop.held.push_back((command, stream_id, data));
                continue;
            }
            self.send_now(link, at, command, stream_id, &data);
        }
    }

    fn send_now(
        &mut self,
        link: &mut Link,
        from: usize,
        command: RelayCommand,
        stream_id: u16,
        data: &[u8],
    ) {
        let format = self.hop(from).layer.format();
        let mut body = format
            .encode(command, stream_id, data, &mut self.rng)
            .expect("the relay frames what its hop's format carries");
        let tag = self.hop(from).layer.originate(&mut body);
        if command == RelayCommand::Data {
            let hop = self.hop(from);
            let fault = hop.acks.sent(hop.sendme_inc, stream_id, tag);
            self.flow_fault(from, fault);
        }
        self.carry_back(link, from, body);
    }

    fn carry_back(&mut self, link: &mut Link, from: usize, mut body: Body) {
        let mut at = from;
        for _ in 0..self.hops.len() {
            let relay = self.hop(at).relay;
            if self.relays[relay].behavior == Behavior::CorruptBackward {
                body[20] ^= 0x40;
            }
            let Some(prev) = self.hop(at).prev else {
                let circ_id = self.hop(at).circ_id;
                cell::encode_fixed(circ_id, Command::Relay, &body, &mut link.to_client);
                return;
            };
            at = prev;
            self.hop(at).layer.encrypt_backward(&mut body);
        }
        panic!("a hop chain longer than every hop");
    }

    pub fn count_data(&mut self, link: &mut Link, at: usize, tag: &anon_rpc_tor::crypt::SendmeTag) {
        let hop = self.hop(at);
        hop.data_cells += 1;
        if self.police_window {
            self.police_upload(link, at);
        }
        let hop = self.hop(at);
        if !hop.data_cells.is_multiple_of(hop.sendme_inc) {
            return;
        }
        self.send_back(link, at, RelayCommand::Sendme, 0, &relay_msg::sendme(tag));
        let end = link.out_end();
        self.hop(at).sendme_ends.push(end);
    }

    fn police_upload(&mut self, link: &mut Link, at: usize) {
        let fed_at_send = link.fed_at_send();
        let relay = self.hop(at).relay;
        let hop = self.hop(at);
        if hop.sendme_inc != u32::from(SENDME_INC_CELLS) {
            return;
        }
        let delivered = hop.sendme_ends.partition_point(|&end| end <= fed_at_send);
        let delivered = u32::try_from(delivered).expect("few SENDMEs");
        let inflight_cells = hop.data_cells.saturating_sub(delivered * hop.sendme_inc);
        let bound_cells =
            CWND_INIT_CELLS + GAMMA_CELLS_MAX + delivered * GROWTH_PER_SENDME_CELLS_MAX;
        if inflight_cells > bound_cells && self.window_faults.len() < WINDOW_FAULTS_KEPT_MAX {
            self.window_faults.push(format!(
                "relay {relay}: the client had {inflight_cells} DATA cells in flight on one circuit after {delivered} SENDMEs reached it, past the Vegas bound of {bound_cells}"
            ));
        }
    }

    pub fn count_stream_data(&mut self, link: &mut Link, at: usize, stream: u16) {
        let hop = self.hop(at);
        if hop.sendme_inc != FIXED_SENDME_INC_CELLS || !hop.streams.contains(&stream) {
            return;
        }
        let cells = hop.stream_cells.entry(stream).or_insert(0);
        *cells += 1;
        if cells.is_multiple_of(STREAM_SENDME_INC_CELLS) {
            self.send_back(link, at, RelayCommand::Sendme, stream, &[]);
        }
    }

    fn first_hop(&mut self, at: usize) -> usize {
        let mut first = at;
        for _ in 0..self.hops.len() {
            match self.hop(first).prev {
                Some(prev) => first = prev,
                None => return first,
            }
        }
        panic!("a hop chain longer than every hop");
    }

    fn log_turn(&mut self, link: &Link, at: usize, stream_id: u16) {
        let hop = self.hop(at);
        let turn = hop.waiting.remove(&stream_id);
        let queued = hop.waiting.values_mut();
        for waiting in queued.filter(|waiting| link.overtakes(waiting.request)) {
            *waiting.overtaken.entry(stream_id).or_insert(0) += 1;
        }
        if let Some(Waiting { request, overtaken }) = turn {
            let overtaken = overtaken.into_values().max().unwrap_or(0);
            self.events.push(Event::FirstTurn { request, overtaken });
        }
    }

    fn log_begin(&mut self, link: &Link, at: usize, stream_id: u16, data: &[u8]) {
        let end = data
            .iter()
            .position(|&byte| byte == 0)
            .unwrap_or(data.len());
        let host = String::from_utf8_lossy(&data[..end]).into_owned();
        let flags = data.get(end + 1..end + 5).map_or(0, |bytes| {
            u32::from_be_bytes(bytes.try_into().expect("four bytes"))
        });
        let first = self.first_hop(at);
        let circ_id = self.hop(first).circ_id;
        let exit = self.hop(at).relay;
        if let Some(request) = request_of(&host) {
            let overtaken = BTreeMap::new();
            let waiting = Waiting { request, overtaken };
            self.hop(at).waiting.insert(stream_id, waiting);
        }
        self.events.push(Event::Begin {
            circuit: (link.relay, circ_id),
            exit,
            host,
            flags,
        });
    }

    fn dir_data(&mut self, link: &mut Link, at: usize, stream_id: u16, data: &[u8]) {
        let Some(buffer) = self.hop(at).dir_streams.get_mut(&stream_id) else {
            return;
        };
        buffer.extend_from_slice(data);
        assert!(
            buffer.len() <= REQUEST_LEN_MAX,
            "an oversized directory request"
        );
        let Some(end) = buffer.windows(4).position(|window| window == b"\r\n\r\n") else {
            return;
        };
        let request = String::from_utf8_lossy(&buffer[..end]).into_owned();
        let path = request
            .split(' ')
            .nth(1)
            .expect("a request line names a path")
            .to_owned();
        assert!(
            !path.starts_with(anon_rpc_tor::onion::desc::FETCH_PATH_PREFIX)
                || accept_encoding(&request) == Some(ANONYMIZED_ENCODINGS),
            "an onion descriptor request admits only the encodings every client has"
        );
        let relay = self.hop(at).relay;
        self.events.push(Event::DirRequest {
            relay,
            path: path.clone(),
        });
        let behavior = self.relays[relay].behavior;
        if behavior == Behavior::SlowCache {
            return;
        }
        if behavior == Behavior::ResetCache {
            self.hop(at).dir_streams.remove(&stream_id);
            self.send_back(link, at, RelayCommand::End, stream_id, &[END_REASON_MISC]);
            return;
        }
        let accepted = accept_encoding(&request).unwrap_or_default().to_owned();
        let response = self.dir_response(relay, &path, &accepted);
        let response = if behavior == Behavior::TruncatingCache {
            response[..response.len() / 2].to_vec()
        } else {
            response
        };
        let data_max = self.hop(at).layer.format().data_max(RelayCommand::Data);
        for chunk in response.chunks(data_max) {
            self.send_back(link, at, RelayCommand::Data, stream_id, chunk);
        }
        self.hop(at).dir_streams.remove(&stream_id);
        self.send_back(link, at, RelayCommand::End, stream_id, &[END_REASON_DONE]);
    }

    fn dir_body(&self, relay: usize, path: &str) -> Option<String> {
        if path.starts_with(anon_rpc_tor::onion::desc::FETCH_PATH_PREFIX) {
            let service = self.onion.as_ref()?;
            return service.serves(relay, path).map(String::from);
        }
        let docs = &self.dir.docs;
        if path == "/tor/status-vote/current/consensus-microdesc" {
            let mut consensus = docs.consensus.clone();
            if self.relays[relay].behavior == Behavior::LyingCache {
                consensus = consensus.replacen("Bandwidth=", "Bandwidth=9", 1);
            }
            return Some(consensus);
        }
        if path.starts_with("/tor/keys/fp-sk/") || path.starts_with("/tor/keys/fp/") {
            return Some(docs.certs.clone());
        }
        let wanted = path.strip_prefix("/tor/micro/d/")?;
        let mut body = String::new();
        for name in wanted.split('-') {
            let digest = ct_base64::decode(name.as_bytes(), ct_base64::Alphabet::StandardUnpadded)
                .expect("the client names digests in unpadded Base64");
            let digest: [u8; 32] = digest.try_into().expect("a microdescriptor digest");
            if let Some(text) = docs.microdescs.get(&digest) {
                body.push_str(text);
            }
        }
        Some(body)
    }

    fn dir_response(&self, relay: usize, path: &str, accepted: &str) -> Vec<u8> {
        let Some(body) = self.dir_body(relay, path) else {
            return b"HTTP/1.0 404 Not found\r\n\r\n".to_vec();
        };
        let encoding = self
            .dir
            .encodings
            .get(relay)
            .copied()
            .unwrap_or(crate::compress::Encoding::Identity);
        let encoding = match encoding.header() {
            Some(name) if !accepted.split(',').any(|offer| offer.trim() == name) => {
                crate::compress::Encoding::Deflate
            }
            _ => encoding,
        };
        let mut out = b"HTTP/1.0 200 OK\r\n".to_vec();
        if let Some(name) = encoding.header() {
            out.extend_from_slice(format!("Content-Encoding: {name}\r\n").as_bytes());
        }
        out.extend_from_slice(b"\r\n");
        out.extend_from_slice(&crate::compress::encode(encoding, body.as_bytes()));
        out
    }
}

const ANONYMIZED_ENCODINGS: &str = "deflate, identity";

fn accept_encoding(request: &str) -> Option<&str> {
    request.split("\r\n").find_map(|line| {
        let (name, value) = line.split_once(':')?;
        name.eq_ignore_ascii_case("accept-encoding")
            .then_some(value.trim())
    })
}

const ACK_SUCCESS: u16 = 0;
const ACK_NOT_RECOGNIZED: u16 = 1;
const ACK_CANT_RELAY: u16 = 3;

impl Network {
    fn flush_pending(&mut self, link: &mut Link) {
        let mine: Vec<usize> = link.circuits.values().copied().collect();
        let pending = std::mem::take(&mut self.pending_back);
        for (hop, command, stream_id, data) in pending {
            let live = self.hops.get(hop).is_some_and(Option::is_some);
            if live && mine.contains(&self.first_hop(hop)) {
                self.send_back(link, hop, command, stream_id, &data);
            } else if live {
                self.pending_back.push((hop, command, stream_id, data));
            }
        }
    }

    fn log_onion(&mut self, at: usize, command: u8, data: &[u8]) {
        let relay = self.hop(at).relay;
        self.events.push(Event::OnionCell {
            relay,
            command,
            data: data.to_vec(),
        });
    }

    fn establish_rendezvous(&mut self, link: &mut Link, at: usize, data: &[u8]) {
        let Ok(cookie) = <[u8; COOKIE_LEN]>::try_from(data) else {
            let first = self.first_hop(at);
            return self.destroy_from_first(link, first);
        };
        self.hop(at).rend_cookie = Some(cookie);
        self.send_back(link, at, RelayCommand::RendezvousEstablished, 0, &[]);
    }

    fn introduce(&mut self, link: &mut Link, at: usize, data: &[u8]) {
        let relay = self.hop(at).relay;
        let auth_key = data.get(23..55).unwrap_or_default();
        let found = self.onion.as_ref().and_then(|onion| {
            let intro = onion.intro_at(relay, auth_key)?;
            Some((intro, onion.behavior))
        });
        let status = match found {
            None => ACK_NOT_RECOGNIZED,
            Some((_, service::Behavior::IntroRefused)) => ACK_CANT_RELAY,
            Some(_) => ACK_SUCCESS,
        };
        self.events.push(Event::Introduce {
            relay,
            accepted: status == ACK_SUCCESS,
        });
        let mut ack = status.to_be_bytes().to_vec();
        ack.push(0);
        self.send_back(link, at, RelayCommand::IntroduceAck, 0, &ack);
        if let Some((intro, service::Behavior::Honest | service::Behavior::Large)) = found {
            self.rendezvous(intro, data);
        }
    }

    fn rendezvous(&mut self, intro: usize, data: &[u8]) {
        let Some(onion) = self.onion.as_ref() else {
            return;
        };
        let Some(introduction) = onion.introduce(intro, data, &mut self.rng) else {
            return;
        };
        let wanted = introduction.rend_ed;
        let found = (0..self.hops.len()).find(|&index| {
            self.hops[index].as_ref().is_some_and(|hop| {
                hop.rend_cookie == Some(introduction.cookie)
                    && wanted.is_none_or(|ed| self.relays[hop.relay].identity.ed_id() == ed)
            })
        });
        let Some(at) = found else {
            return;
        };
        let relay = self.hop(at).relay;
        self.events.push(Event::Rendezvous { relay });
        let hop = self.hop(at);
        hop.rend_cookie = None;
        hop.joined = Some(Joined {
            layer: ServiceLayer::new(&introduction.material),
            streams: Vec::new(),
            data_cells: 0,
            acks: Acks::default(),
        });
        self.pending_back.push((
            at,
            RelayCommand::Rendezvous2,
            0,
            introduction.reply.to_vec(),
        ));
    }

    fn deliver_to_service(&mut self, link: &mut Link, first: usize, at: usize, body: &mut Body) {
        let joined = self.hop(at).joined.as_mut().expect("a joined hop");
        let Some(tag) = joined.layer.decrypt_forward(body) else {
            return self.destroy_from_first(link, first);
        };
        let cell = RelayCell::decode(body).expect("the client frames relay cells");
        let (command, stream_id, data) = (cell.command, cell.stream_id, cell.data.to_vec());
        match RelayCommand::from_u8(command) {
            Some(RelayCommand::Begin) => {
                let relay = self.hop(at).relay;
                self.events.push(Event::OnionBegin { relay });
                self.joined(at).streams.push(stream_id);
                self.send_from_service(link, at, RelayCommand::Connected, stream_id, &[]);
            }
            Some(RelayCommand::Data) if self.joined(at).streams.contains(&stream_id) => {
                self.send_from_service(link, at, RelayCommand::Data, stream_id, &data);
                self.service_data(link, at, &tag);
            }
            Some(RelayCommand::End) => self.joined(at).streams.retain(|&s| s != stream_id),
            Some(RelayCommand::Sendme) => {
                let fault = self
                    .joined(at)
                    .acks
                    .sendme(FIXED_SENDME_INC_CELLS, stream_id, &data);
                self.flow_fault(at, fault);
            }
            _ => {}
        }
    }

    fn joined(&mut self, at: usize) -> &mut Joined {
        self.hop(at).joined.as_mut().expect("a joined hop")
    }

    fn service_data(&mut self, link: &mut Link, at: usize, tag: &anon_rpc_tor::crypt::SendmeTag) {
        let joined = self.joined(at);
        joined.data_cells += 1;
        if joined.data_cells.is_multiple_of(FIXED_SENDME_INC_CELLS) {
            let body = relay_msg::sendme(tag);
            self.send_from_service(link, at, RelayCommand::Sendme, 0, &body);
        }
    }

    fn send_from_service(
        &mut self,
        link: &mut Link,
        at: usize,
        command: RelayCommand,
        stream_id: u16,
        data: &[u8],
    ) {
        let mut body = relay_msg::encode(command, stream_id, data, &mut self.rng);
        let tag = self.joined(at).layer.originate(&mut body);
        if command == RelayCommand::Data {
            let fault = self
                .joined(at)
                .acks
                .sent(FIXED_SENDME_INC_CELLS, stream_id, tag);
            self.flow_fault(at, fault);
        }
        self.hop(at).layer.encrypt_backward(&mut body);
        self.carry_back(link, at, body);
    }
}
