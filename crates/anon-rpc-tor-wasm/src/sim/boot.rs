use std::boxed::Box;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::format;
use std::string::{String, ToString};
use std::vec::Vec;

use anon_rpc_tor::dir::{self, Consensus, flags};
use anon_rpc_tor::path::state::decode_guards;
use anon_rpc_tor::rng::{Drbg, SEED_LEN};

use super::fixture::{raw_frame, stored_zip};
use super::{Draw, Fault, Fixture, drbg};
use crate::bootstrap;
use crate::client::{GUARDS_KEY, TUNNEL_STALL_MS};
use crate::driver::{Action, Driver, Event, StreamId};
use crate::gateway::Gateway;
use crate::http::{Request, Scheme};
use crate::provider;
use crate::pulse::{ANSWER_MS_MAX, SILENCE_MS_MAX};

pub const BOOT_RUN_MS: u64 = 10 * 60_000;
pub const BOOT_EVENTS_MAX: usize = 200_000;
const GUARD_BYTES_MAX: u64 = 64;
const DEAD_MS_MAX: u64 = ANSWER_MS_MAX + 2 * SILENCE_MS_MAX;
const CUT_FROM: u64 = 0xd8;
const CUT_SPAN: u64 = 0x10;
const OK_HEAD: &[u8] = b"HTTP/1.1 200 OK\r\n\r\n";
const REFUSAL: &[u8] = b"HTTP/1.1 502 Bad Gateway\r\ncontent-length: 0\r\n\r\n";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Tunnels {
    Refuse,
    Silent,
    SilentAfterOk,
    DeadGateway,
}

fn fetch() -> Event {
    let request = Request {
        method: "GET".to_string(),
        scheme: Scheme::Http,
        host: "echo.test".to_string(),
        port: 80,
        authority: "echo.test".to_string(),
        target: "/".to_string(),
        headers: Vec::new(),
        body: Vec::new(),
    };
    Event::Fetch {
        call: 1,
        request: Ok(Box::new(request)),
        isolation: None,
    }
}

struct World<'f> {
    fixture: &'f Fixture,
    archive: Vec<u8>,
    tunnels: Tunnels,
    now_ms: u64,
    wake_ms: Option<u64>,
    events: VecDeque<Event>,
    guards: Option<Vec<u8>>,
    asked: BTreeMap<StreamId, Vec<u8>>,
    open_ms: BTreeMap<StreamId, u64>,
    dials: BTreeMap<String, usize>,
    late: Option<StreamId>,
    archives: usize,
    failed: bool,
    fetched: bool,
    dead_ms: Option<u64>,
    hung_up_ms: Option<u64>,
    asked_alive: usize,
}

impl<'f> World<'f> {
    fn new(fixture: &'f Fixture, tunnels: Tunnels) -> Self {
        Self {
            fixture,
            archive: fixture.archive_response(Fault::Healthy),
            tunnels,
            now_ms: fixture.valid_after_s * 1_000,
            wake_ms: None,
            events: VecDeque::new(),
            guards: None,
            asked: BTreeMap::new(),
            open_ms: BTreeMap::new(),
            dials: BTreeMap::new(),
            late: None,
            archives: 0,
            failed: false,
            fetched: false,
            dead_ms: None,
            hung_up_ms: None,
            asked_alive: 0,
        }
    }

    fn run(&mut self, drbg: &mut Drbg) -> Result<Driver, String> {
        let gateways = Gateway::list(&["192.0.2.0:443:uEiSimGateway0"])
            .map_err(|error| format!("{error:?}"))?;
        let seed: [u8; SEED_LEN] = drbg.array();
        let mut driver = Driver::new(gateways, &provider::SIM, &seed, self.now_ms);
        let end_ms = self.now_ms + BOOT_RUN_MS;
        for _ in 0..BOOT_EVENTS_MAX {
            // Bound: the driver holds a bounded number of actions, and handling one adds none.
            while let Some(action) = driver.poll() {
                self.act(action);
            }
            if self.failed || driver.is_done() {
                return Ok(driver);
            }
            if driver.is_usable() && !self.fetched && self.tunnels != Tunnels::Refuse {
                self.fetched = true;
                self.dead_ms = (self.tunnels == Tunnels::DeadGateway).then_some(self.now_ms);
                self.events.push_back(fetch());
            }
            if let Some(event) = self.events.pop_front() {
                driver.handle(self.now_ms, event);
                continue;
            }
            match self.wake_ms.take() {
                Some(at_ms) if at_ms <= end_ms => {
                    self.now_ms = self.now_ms.max(at_ms);
                    driver.handle(self.now_ms, Event::Tick);
                }
                _ => return Ok(driver),
            }
        }
        Err(format!("the run went past {BOOT_EVENTS_MAX} events"))
    }

    fn act(&mut self, action: Action) {
        match action {
            Action::Open { stream, tunnel, .. } => {
                if tunnel {
                    self.open_ms.insert(stream, self.now_ms);
                } else {
                    self.asked.insert(stream, Vec::new());
                }
                if self.dead_ms.is_none() {
                    self.events.push_back(Event::Opened { stream });
                }
            }
            Action::Write { stream, bytes } => self.write(stream, &bytes),
            Action::CloseWrite { stream } => self.answer(stream),
            Action::Close { stream } => {
                if let Some(open_ms) = self.open_ms.remove(&stream)
                    && self.now_ms > open_ms + TUNNEL_STALL_MS
                {
                    self.late.get_or_insert(stream);
                }
            }
            Action::HangUp { .. } => {
                self.hung_up_ms.get_or_insert(self.now_ms);
                self.dead_ms = None;
                let asked = core::mem::take(&mut self.asked).into_keys();
                let held = core::mem::take(&mut self.open_ms).into_keys().chain(asked);
                self.events
                    .extend(held.map(|stream| Event::Reset { stream }));
            }
            Action::Load { key } => {
                let value = self.guards.clone().filter(|_| key == GUARDS_KEY);
                self.events.push_back(Event::Loaded {
                    key: key.to_string(),
                    result: Ok(value),
                });
            }
            Action::Store { key, bytes } => {
                if key == GUARDS_KEY {
                    self.guards = Some(bytes);
                }
                self.stored(key);
            }
            Action::StoreShared { key, .. } | Action::Remove { key } => self.stored(key),
            Action::WakeAt { at_ms } => self.wake_ms = Some(at_ms),
            Action::Failed { .. } => self.failed = true,
            _ => {}
        }
    }

    fn stored(&mut self, key: &str) {
        self.events.push_back(Event::Stored {
            key: key.to_string(),
            result: Ok(()),
        });
    }

    fn write(&mut self, stream: StreamId, bytes: &[u8]) {
        if self.dead_ms.is_some() {
            return;
        }
        if let Some(asked) = self.asked.get_mut(&stream) {
            asked.extend_from_slice(bytes);
            return;
        }
        let Some(rest) = bytes.strip_prefix(b"CONNECT ") else {
            return;
        };
        let target = rest.split(|&byte| byte == b' ').next().unwrap_or_default();
        *self
            .dials
            .entry(String::from_utf8_lossy(target).to_string())
            .or_default() += 1;
        let reply = match self.tunnels {
            Tunnels::Refuse | Tunnels::DeadGateway => REFUSAL,
            Tunnels::SilentAfterOk => OK_HEAD,
            Tunnels::Silent => return,
        };
        self.events.push_back(Event::Received {
            stream,
            bytes: reply.to_vec(),
        });
    }

    fn answer(&mut self, stream: StreamId) {
        let Some(asked) = self.asked.remove(&stream) else {
            return;
        };
        let bytes = if asked.starts_with(b"GET /metadata.json") {
            self.asked_alive += usize::from(self.fetched);
            self.fixture.metadata(Fault::Healthy)
        } else {
            self.archives += 1;
            self.archive.clone()
        };
        self.events.push_back(Event::Received { stream, bytes });
        self.events.push_back(Event::Ended { stream });
    }
}

fn judge_silence(fixture: &Fixture, tunnels: Tunnels, drbg: &mut Drbg) -> Result<(), String> {
    let mut world = World::new(fixture, tunnels);
    let driver = world.run(drbg)?;
    let open = world
        .open_ms
        .values()
        .any(|&open_ms| world.now_ms > open_ms + TUNNEL_STALL_MS);
    if open || world.late.is_some() {
        return Err(format!(
            "a tunnel with no handshake outlived {TUNNEL_STALL_MS} ms"
        ));
    }
    if !driver.is_usable() || world.dials.values().all(|&count| count < 2) {
        return Err(format!(
            "no relay was dialed again after {} dials",
            world.dials.len()
        ));
    }
    if world.hung_up_ms.is_some() || world.asked_alive == 0 {
        return Err(format!(
            "hung up {:?} on a gateway that answered {} requests",
            world.hung_up_ms, world.asked_alive
        ));
    }
    Ok(())
}

fn judge_dead_gateway(fixture: &Fixture, drbg: &mut Drbg) -> Result<(), String> {
    let mut world = World::new(fixture, Tunnels::DeadGateway);
    let start_ms = world.now_ms;
    world.run(drbg)?;
    let hung_up_ms = world
        .hung_up_ms
        .ok_or_else(|| String::from("its connection was kept"))?;
    if hung_up_ms > start_ms + DEAD_MS_MAX || world.dials.is_empty() {
        return Err(format!(
            "hung up after {} ms, then dialed {} relays",
            hung_up_ms - start_ms,
            world.dials.len()
        ));
    }
    Ok(())
}

fn judge_guards(fixture: &Fixture, drbg: &mut Drbg) -> Result<(), String> {
    let mut world = World::new(fixture, Tunnels::Refuse);
    let len = 1 + drbg.draw(GUARD_BYTES_MAX);
    let bytes: Vec<u8> = (0..len)
        .map(|_| u8::try_from(drbg.draw(256)).unwrap_or(0))
        .collect();
    world.guards = Some(bytes);
    let driver = world.run(drbg)?;
    let readable = world
        .guards
        .as_deref()
        .is_some_and(|bytes| decode_guards(bytes).is_ok());
    if !driver.is_usable() || !readable || world.archives != 1 {
        return Err(format!(
            "usable {}, readable guards {readable}, {} archives asked",
            driver.is_usable(),
            world.archives
        ));
    }
    Ok(())
}

fn part_archive(fixture: &Fixture, from: u64) -> Result<Vec<u8>, String> {
    let text = |bytes| core::str::from_utf8(bytes).map_err(|error| format!("{error}"));
    let consensus = Consensus::parse(text(&fixture.consensus)?).map_err(|e| format!("{e:?}"))?;
    let cut: BTreeSet<[u8; 32]> = consensus
        .relays
        .iter()
        .filter(|relay| relay.flags & flags::GUARD != 0 && relay.flags & flags::EXIT == 0)
        .filter(|relay| u64::from(relay.rsa_identity[0]) >= from)
        .map(|relay| relay.md_digest)
        .collect();
    let kept: String = dir::microdescs(text(&fixture.microdescs)?)
        .filter(|document| !cut.contains(&dir::microdesc_digest(document.text)))
        .map(|document| document.text)
        .collect();
    Ok(stored_zip(&[
        (bootstrap::CONSENSUS_NAME, &fixture.consensus),
        (bootstrap::CERTS_NAME, &fixture.certs),
        (bootstrap::MICRODESCS_NAME, kept.as_bytes()),
    ]))
}

fn judge_part(fixture: &Fixture, drbg: &mut Drbg) -> Result<(), String> {
    let mut world = World::new(fixture, Tunnels::Refuse);
    let archive = part_archive(fixture, CUT_FROM + drbg.draw(CUT_SPAN))?;
    let frame = raw_frame(&archive);
    world.archive = format!(
        "HTTP/1.1 200 OK\r\nx-decompressed-content-length: {}\r\ncontent-length: {}\r\n\r\n",
        archive.len(),
        frame.len()
    )
    .into_bytes();
    world.archive.extend_from_slice(&frame);
    let driver = world.run(drbg)?;
    if world.archives == 0 || world.dials.is_empty() {
        return Err(String::from(
            "the client never asked a relay for what the archive lacks",
        ));
    }
    let sampled = world
        .guards
        .iter()
        .flat_map(|bytes| bytes.split(|&byte| byte == b'\n'))
        .filter(|line| line.starts_with(b"g "))
        .count();
    if driver.is_usable() || sampled > 0 {
        return Err(format!(
            "usable {} with {sampled} guard lines from an archive that left relays out",
            driver.is_usable()
        ));
    }
    Ok(())
}

pub fn judge_boot(seed: u64, fixture: &Fixture) -> Result<(), String> {
    let mut drbg = drbg(seed, b'b');
    let fail = |what: &str, why| format!("boot seed {seed}, {what}: {why}");
    for tunnels in [Tunnels::Silent, Tunnels::SilentAfterOk] {
        judge_silence(fixture, tunnels, &mut drbg).map_err(|why| fail("silent relays", why))?;
    }
    judge_dead_gateway(fixture, &mut drbg).map_err(|why| fail("a dead gateway", why))?;
    judge_guards(fixture, &mut drbg).map_err(|why| fail("damaged guards", why))?;
    judge_part(fixture, &mut drbg).map_err(|why| fail("a part archive", why))
}
