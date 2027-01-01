use alloc::collections::VecDeque;
use alloc::string::String;
use alloc::vec::Vec;

use crate::claim::{self, IDS_MAX, WAIT_MS_MAX};
use crate::directory::{Directory, Node};
use crate::exit_rules::check_target;
use crate::kind::{Error, Kind};
use crate::payload::{
    self, FORWARD_FRAGMENT_OVERHEAD, PART_DATA_MAX, TUNNEL_ID_LEN, TunnelReply, TunnelRequest,
    decode_service_response, decode_tunnel_reply,
};
use crate::rng::{Drbg, SEED_LEN};
use crate::route::{self, Avoid, Route};
use crate::sphinx::{self, DELIVERY_ID_LEN, PAYLOAD_MAX};
use crate::surb::{self, Recovery, Surb};
use crate::topology::LAYER_EXIT;
use crate::tunnel::{Again, Exchange, Heard, RTT_FIRST_MS, Tunnel};
use ecc_field::dit;

pub const TUNNELS_MAX: usize = 32;
pub const PENDING_MAX: usize = 1_024;
pub const QUEUE_MAX: usize = 512;
pub const CLAIMS_MAX: usize = 8;
pub const ACKS_MAX: usize = IDS_MAX;
pub const PENDING_TTL_MS: u64 = 90_000;
pub const CLAIMS_LONG_MAX: usize = CLAIMS_MAX - 2;
pub const CLAIM_WAIT_MS: u32 = WAIT_MS_MAX;
pub const CLAIM_SHORT_WAIT_MS: u32 = 1_000;
pub const RECLAIM_MS: u64 = 10;
pub const RESTED_CLAIM_MS: u64 = 500;
pub const SUPERSEDED_MS: u64 = 2_000;
pub const RESTED_IDS_MAX: usize = 2;
pub const REDIALS_MAX: u32 = 1;
pub const REDIAL_MS_MIN: u64 = 250;
pub const REDIAL_MS_MAX: u64 = 1_000;
pub const PROBE_MS_MAX: u64 = 3_000;
pub const PACES_MAX: usize = 8;
pub const PACE_GAP_MS: u64 = 50;
pub const PACE_GAP_MS_MIN: u64 = 10;
pub const PACE_GAP_MS_MAX: u64 = 1_000;
pub const BUSY_PAUSE_MS: u64 = 500;
pub const LEFT_CLAIM_MS: u64 = 1_000;
pub const FRAGMENT_DATA: usize = PAYLOAD_MAX - FORWARD_FRAGMENT_OVERHEAD;
pub const FRAGMENTS_MAX: usize = 8;
const _: () =
    assert!(crate::tunnel::EXCHANGE_DATA_MAX + 32 * 1024 <= FRAGMENTS_MAX * FRAGMENT_DATA);

type Id = [u8; DELIVERY_ID_LEN];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Handle {
    slot: usize,
    generation: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Purpose {
    Packet,
    Claim,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Request {
    pub token: u64,
    pub host: String,
    pub purpose: Purpose,
    pub body: Vec<u8>,
    pub wait_ms: u32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Answer<'a> {
    Accepted,
    Batch(&'a [u8]),
    Empty,
    Busy(&'a [u8]),
    Refused,
    Unreachable,
}

struct Slot {
    tunnel: Tunnel,
    generation: u64,
    exit: usize,
    released: bool,
    noticed: bool,
    rested_ms: Option<u64>,
    seq: u32,
    asked: bool,
    reclaim_ms: u64,
}

impl Slot {
    fn claims_at(&self, seq: u32) -> Option<u64> {
        if sim_canary!("claims-pile-up") {
            return Some(0);
        }
        if self.released || seq != self.seq {
            return None;
        }
        Some(match self.rested_ms {
            Some(rested) => rested + RESTED_CLAIM_MS,
            None => self.reclaim_ms,
        })
    }
}

#[derive(Clone, Copy)]
struct Sent {
    slot: Option<usize>,
    entry: usize,
}

struct Pace {
    entry: usize,
    gap_ms: u64,
    next_ms: u64,
    claims_ms: u64,
    token: u64,
}

struct Pending {
    id: Id,
    slot: usize,
    generation: u64,
    seq: u32,
    entry: usize,
    born_ms: u64,
    claimed: bool,
    recovery: Recovery,
}

struct Claim {
    token: u64,
    entry: usize,
    ids: Vec<Id>,
    long: bool,
}

pub struct Client {
    rng: Drbg,
    nodes: Vec<Node>,
    difficulty: u32,
    route: Route,
    avoid_exits: Avoid,
    pinned_exit: bool,
    avoid_gateways: Avoid,
    slots: Vec<Option<Slot>>,
    pending: Vec<Pending>,
    queue: VecDeque<(Request, Sent)>,
    in_flight: Vec<(u64, Sent)>,
    claims: Vec<Claim>,
    acks: Vec<(usize, Id)>,
    next_token: u64,
    next_generation: u64,
    route_failures: u32,
    failed_token: u64,
    hold_until_ms: u64,
    left_claim_ms: u64,
    probe_until_ms: Option<u64>,
    paces: Vec<Pace>,
    rtt_ms: u64,
    last_active_ms: u64,
    polled_ms: u64,
}

impl Client {
    pub fn new(directory: &Directory, seed: &[u8; SEED_LEN], now_ms: u64) -> Result<Client, Error> {
        let _dit = dit::Guard::set();
        let mut rng = if sim_canary!("client-ignores-seed") {
            Drbg::new(&[0; SEED_LEN])
        } else {
            Drbg::new(seed)
        };
        let nodes = directory.nodes.clone();
        let exit = route::choose_exit(&nodes, &Avoid::default(), &mut rng)?;
        let route = route::choose_gateway(&nodes, exit, &Avoid::default(), &mut rng)?;
        Ok(Client {
            rng,
            nodes,
            difficulty: directory.pow_difficulty,
            route,
            avoid_exits: Avoid::default(),
            pinned_exit: false,
            avoid_gateways: Avoid::default(),
            slots: Vec::new(),
            pending: Vec::new(),
            queue: VecDeque::new(),
            in_flight: Vec::new(),
            claims: Vec::new(),
            acks: Vec::new(),
            next_token: 1,
            next_generation: 1,
            route_failures: 0,
            failed_token: 0,
            hold_until_ms: 0,
            left_claim_ms: 0,
            probe_until_ms: None,
            paces: Vec::new(),
            rtt_ms: RTT_FIRST_MS,
            last_active_ms: now_ms,
            polled_ms: now_ms,
        })
    }

    pub fn route(&self) -> Route {
        self.route
    }

    pub fn nodes(&self) -> &[Node] {
        &self.nodes
    }

    pub fn last_active_ms(&self) -> u64 {
        self.last_active_ms
    }

    pub fn open(&mut self, host: &str, port: u16, now_ms: u64) -> Result<Handle, Error> {
        let _dit = dit::Guard::set();
        check_target(host, port)
            .map_err(|refusal| Error::new(Kind::ExitRefused, refusal.sentence()))?;
        self.reap();
        if self.idle() {
            self.gateway_works();
        }
        let free = self.slots.iter().position(Option::is_none);
        let slot = match free {
            Some(slot) => slot,
            None if self.slots.len() < TUNNELS_MAX => {
                self.slots.push(None);
                self.slots.len() - 1
            }
            None => {
                return Err(Error::new(
                    Kind::ClientLimit,
                    "this client holds its most tunnels",
                ));
            }
        };
        let generation = self.next_generation;
        self.next_generation += 1;
        let id: [u8; TUNNEL_ID_LEN] = self.rng.array();
        let tunnel = Tunnel::new(id, String::from(host), port, self.rtt_ms, now_ms);
        if let Some(place) = self.slots.get_mut(slot) {
            *place = Some(Slot {
                tunnel,
                generation,
                exit: self.route.exit,
                released: false,
                noticed: false,
                rested_ms: None,
                seq: 0,
                asked: false,
                reclaim_ms: 0,
            });
        }
        self.last_active_ms = now_ms;
        Ok(Handle { slot, generation })
    }

    pub fn has_room(&self) -> bool {
        self.slots.len() < TUNNELS_MAX
            || self.slots.iter().any(|place| {
                place
                    .as_ref()
                    .is_none_or(|slot| slot.released && slot.tunnel.finished())
            })
    }

    fn reap(&mut self) {
        for place in &mut self.slots {
            let done = place
                .as_ref()
                .is_some_and(|slot| slot.released && slot.tunnel.finished());
            if done {
                *place = None;
            }
        }
    }

    pub fn tunnel(&self, handle: Handle) -> Option<&Tunnel> {
        let slot = self.slots.get(handle.slot)?.as_ref()?;
        (slot.generation == handle.generation).then_some(&slot.tunnel)
    }

    pub fn tunnel_mut(&mut self, handle: Handle, now_ms: u64) -> Option<&mut Tunnel> {
        self.last_active_ms = now_ms;
        let slot = self.slots.get_mut(handle.slot)?.as_mut()?;
        (slot.generation == handle.generation).then_some(&mut slot.tunnel)
    }

    pub fn set_resting(&mut self, handle: Handle, rested_ms: Option<u64>, now_ms: u64) {
        if let Some(Some(slot)) = self.slots.get_mut(handle.slot)
            && slot.generation == handle.generation
        {
            if slot.rested_ms.is_some() && rested_ms.is_none() {
                slot.reclaim_ms = now_ms + RECLAIM_MS;
            }
            slot.rested_ms = rested_ms;
        }
    }

    pub fn release(&mut self, handle: Handle, now_ms: u64) {
        let _dit = dit::Guard::set();
        let Some(Some(slot)) = self.slots.get_mut(handle.slot) else {
            return;
        };
        if slot.generation != handle.generation || slot.released {
            return;
        }
        slot.released = true;
        let exit = slot.exit;
        let teardown = slot.tunnel.teardown();
        slot.tunnel
            .set_failed(Error::new(Kind::StreamTimeout, "the tunnel was closed"));
        if let Some(exchange) = teardown {
            let _ = self.send(handle.slot, exit, &exchange, now_ms);
        }
        self.pending.retain(|pending| pending.slot != handle.slot);
    }

    pub fn idle(&self) -> bool {
        self.slots
            .iter()
            .flatten()
            .all(|slot| slot.released || slot.tunnel.finished())
    }
}

impl Client {
    fn token(&mut self) -> u64 {
        let token = self.next_token;
        self.next_token += 1;
        token
    }

    fn surbs(
        &mut self,
        count: u32,
        (slot, generation, seq): (usize, u64, u32),
        now_ms: u64,
    ) -> Result<Vec<Surb>, Error> {
        self.expire(now_ms);
        if self.pending.len() + count as usize > PENDING_MAX {
            let slots = &self.slots;
            self.pending.retain(|pending| {
                let place = slots.get(pending.slot).and_then(Option::as_ref);
                place.is_some_and(|slot| slot.seq == pending.seq)
            });
        }
        let mut blocks = Vec::new();
        for _ in 0..count {
            if self.pending.len() >= PENDING_MAX
                && !sim_canary!("full-client-keeps-old-reply-blocks")
            {
                self.drop_oldest_block();
            }
            let back = self.route.back(&self.nodes).ok_or(Error::new(
                Kind::DirectoryStale,
                "the route names a member the directory lacks",
            ))?;
            if self.pending.len() >= PENDING_MAX {
                return Err(Error::new(
                    Kind::ReplyBlocksExhausted,
                    "this client holds its most reply blocks",
                ));
            }
            let (block, recovery) =
                surb::new_v2(&back, self.difficulty, &mut self.rng).map_err(|_| {
                    Error::new(Kind::DirectoryUntrusted, "a member's route is unusable")
                })?;
            self.pending.push(Pending {
                id: recovery.delivery_id,
                slot,
                generation,
                seq,
                entry: self.route.entry,
                born_ms: now_ms,
                claimed: false,
                recovery,
            });
            blocks.push(block);
        }
        Ok(blocks)
    }

    fn drop_oldest_block(&mut self) {
        let mut held = [0_usize; TUNNELS_MAX];
        for pending in &self.pending {
            if let Some(held) = held.get_mut(pending.slot) {
                *held += 1;
            }
        }
        let fullest = held
            .iter()
            .enumerate()
            .max_by_key(|(_, held)| **held)
            .map(|(slot, _)| slot);
        let oldest = self
            .pending
            .iter()
            .enumerate()
            .filter(|(_, pending)| Some(pending.slot) == fullest)
            .min_by_key(|(_, pending)| pending.born_ms)
            .map(|(at, _)| at);
        if let Some(at) = oldest {
            self.pending.remove(at);
        }
    }

    fn expire(&mut self, now_ms: u64) {
        let slots = &self.slots;
        self.pending.retain(|pending| {
            let place = slots.get(pending.slot).and_then(Option::as_ref);
            let live = place.is_some_and(|slot| slot.seq == pending.seq);
            let ttl_ms = if live { PENDING_TTL_MS } else { SUPERSEDED_MS };
            now_ms.saturating_sub(pending.born_ms) <= ttl_ms
        });
    }

    fn send(
        &mut self,
        slot: usize,
        exit: usize,
        exchange: &Exchange,
        now_ms: u64,
    ) -> Result<(), Error> {
        let generation = match self.slots.get_mut(slot) {
            Some(Some(place)) => {
                place.reclaim_ms = now_ms;
                place.asked = true;
                place.seq = exchange.seq;
                place.generation
            }
            _ => return Ok(()),
        };
        let blocks = self.surbs(exchange.surbs, (slot, generation, exchange.seq), now_ms)?;
        let tunnel_id = match self.slots.get(slot) {
            Some(Some(place)) => place.tunnel.id,
            _ => return Ok(()),
        };
        let host = self
            .slots
            .get(slot)
            .and_then(Option::as_ref)
            .map(|place| (String::from(place.tunnel.host.as_str()), place.tunnel.port));
        let request = TunnelRequest {
            tunnel_id,
            seq: exchange.seq,
            open: if exchange.open {
                host.as_ref().map(|(name, port)| (name.as_str(), *port))
            } else {
                None
            },
            ack_offset: exchange.ack_offset,
            data: &exchange.data,
            close: exchange.close,
            hold_ms: exchange.hold_ms,
        };
        let mut inner = Vec::new();
        request.encode(&mut inner);
        let mut body = Vec::new();
        payload::encode_anonymous_request(&inner, &blocks, &mut body);
        self.packets(&body, Some(slot), exit)
    }

    fn packets(&mut self, body: &[u8], slot: Option<usize>, exit: usize) -> Result<(), Error> {
        let route = Route { exit, ..self.route };
        let host = self
            .nodes
            .get(route.entry)
            .and_then(|node| node.member.ingress_host())
            .map(String::from)
            .ok_or(Error::new(
                Kind::GatewayUnavailable,
                "the entry has no HTTPS ingress",
            ))?;
        let mut parts: Vec<Vec<u8>> = Vec::new();
        if body.len() <= PAYLOAD_MAX {
            parts.push(body.to_vec());
        } else {
            let total = body.len().div_ceil(FRAGMENT_DATA);
            if total > FRAGMENTS_MAX {
                return Err(Error::new(
                    Kind::ClientLimit,
                    "one exchange needs too many packets",
                ));
            }
            let message_id = self.rng.u64();
            for (at, chunk) in body.chunks(FRAGMENT_DATA).enumerate() {
                let mut part = Vec::new();
                let (total, at) = (
                    u32::try_from(total).unwrap_or(0),
                    u32::try_from(at).unwrap_or(0),
                );
                payload::encode_forward_fragment(message_id, total, at, chunk, &mut part);
                parts.push(part);
            }
        }
        for part in parts {
            if self.queue.len() >= QUEUE_MAX {
                return Err(Error::new(
                    Kind::ClientLimit,
                    "this client's packet queue is full",
                ));
            }
            let hops = route.forward(&self.nodes).ok_or(Error::new(
                Kind::DirectoryStale,
                "the route names a member the directory lacks",
            ))?;
            let packet = sphinx::build_forward(&hops, &part, self.difficulty, &mut self.rng)
                .map_err(|_| {
                    Error::new(Kind::DirectoryUntrusted, "a member's route is unusable")
                })?;
            let request = Request {
                token: 0,
                host: host.clone(),
                purpose: Purpose::Packet,
                body: packet,
                wait_ms: 0,
            };
            let sent = Sent {
                slot,
                entry: route.entry,
            };
            self.queue.push_back((request, sent));
        }
        Ok(())
    }
}

impl Client {
    pub fn poll_request(&mut self, now_ms: u64) -> Option<Request> {
        let _dit = dit::Guard::set();
        self.polled_ms = now_ms;
        if now_ms < self.hold_until_ms || self.probe_until_ms.is_some_and(|until| now_ms < until) {
            return None;
        }
        self.drive_tunnels(now_ms);
        let request = if let Some((mut request, sent)) = self.next_packet(now_ms) {
            request.token = self.token();
            self.in_flight.push((request.token, sent));
            Some(request)
        } else {
            self.poll_claim(now_ms)
        };
        let probes = request.is_some()
            && self.route_failures > REDIALS_MAX
            && !sim_canary!("redials-never-pause");
        self.probe_until_ms = probes.then(|| now_ms.saturating_add(PROBE_MS_MAX));
        request
    }

    fn next_packet(&mut self, now_ms: u64) -> Option<(Request, Sent)> {
        let paces = &self.paces;
        let at = self.queue.iter().position(|(_, sent)| {
            let mut paces = paces.iter();
            !paces.any(|pace| pace.entry == sent.entry && now_ms < pace.next_ms)
        })?;
        let next = self.queue.remove(at)?;
        if let Some(pace) = self.pace_of(next.1.entry) {
            pace.next_ms = now_ms.saturating_add(pace.gap_ms);
        }
        Some(next)
    }

    fn pace_of(&mut self, entry: usize) -> Option<&mut Pace> {
        self.paces.iter_mut().find(|pace| pace.entry == entry)
    }

    fn paced_at(&self) -> Option<u64> {
        let paces = self.paces.iter().filter(|pace| {
            let mut queue = self.queue.iter();
            queue.any(|(_, sent)| sent.entry == pace.entry)
        });
        paces.map(|pace| pace.next_ms).min()
    }

    fn pace_eases(&mut self, entry: usize, token: u64) {
        if let Some(pace) = self.pace_of(entry)
            && token >= pace.token
        {
            pace.gap_ms -= (pace.gap_ms / 32).max(1);
            if pace.gap_ms < PACE_GAP_MS_MIN {
                self.paces.retain(|pace| pace.entry != entry);
            }
        }
    }

    fn slow_down(&mut self, entry: usize, token: u64, now_ms: u64) {
        let next_token = self.next_token;
        if self.pace_of(entry).is_none() {
            if self.paces.len() >= PACES_MAX {
                self.paces.remove(0);
            }
            self.paces.push(Pace {
                entry,
                gap_ms: PACE_GAP_MS / 2,
                next_ms: 0,
                claims_ms: 0,
                token: 0,
            });
        }
        if let Some(pace) = self.pace_of(entry)
            && token >= pace.token
        {
            pace.token = next_token;
            pace.gap_ms = (pace.gap_ms * 2).min(PACE_GAP_MS_MAX);
            pace.next_ms = now_ms.saturating_add(BUSY_PAUSE_MS);
        }
    }

    fn packet_refused(&mut self, sent: Sent, token: u64, body: &[u8], now_ms: u64) {
        self.gateway_works();
        self.slow_down(sent.entry, token, now_ms);
        let host = self
            .nodes
            .get(sent.entry)
            .and_then(|node| node.member.ingress_host().map(String::from));
        match host.filter(|_| self.queue.len() < QUEUE_MAX) {
            Some(host) => self.queue.push_front((
                Request {
                    token: 0,
                    host,
                    purpose: Purpose::Packet,
                    body: body.to_vec(),
                    wait_ms: 0,
                },
                sent,
            )),
            None => self.packet_lost(sent, now_ms),
        }
        if sent.entry == self.route.entry {
            self.leave_gateway();
        }
    }

    fn gateway_works(&mut self) {
        self.route_failures = 0;
        self.hold_until_ms = 0;
        self.probe_until_ms = None;
    }

    fn drive_tunnels(&mut self, now_ms: u64) {
        for slot in 0..self.slots.len() {
            let Some(Some(place)) = self.slots.get_mut(slot) else {
                continue;
            };
            if place.released || place.rested_ms.is_some() {
                continue;
            }
            let exit = place.exit;
            if !self.paces.is_empty() {
                let mut queue = self.queue.iter();
                if queue.any(|(_, sent)| sent.slot == Some(slot)) {
                    place.tunnel.on_queued(now_ms);
                }
            }
            let exchange = place.tunnel.poll_exchange(now_ms);
            match exchange.as_ref().map(|exchange| exchange.again) {
                Some(Again::NewMixes) if !sim_canary!("route-keeps-dead-mix") => {
                    self.route = route::change_mixes(&self.nodes, self.route, &mut self.rng);
                }
                Some(Again::NewGateway) => self.leave_gateway(),
                _ => {}
            }
            if let Some(exchange) = exchange
                && let Err(error) = self.send(slot, exit, &exchange, now_ms)
                && let Some(Some(place)) = self.slots.get_mut(slot)
            {
                place.tunnel.set_failed(error);
            }
            self.notice(slot);
        }
    }

    fn notice(&mut self, slot: usize) {
        let Some(Some(place)) = self.slots.get_mut(slot) else {
            return;
        };
        let Some(error) = place.tunnel.failure() else {
            return;
        };
        if place.noticed {
            return;
        }
        place.noticed = true;
        let exit = place.exit;
        if matches!(
            error.kind,
            Kind::ExitUnavailable | Kind::StreamTimeout | Kind::ReplyBlocksExhausted
        ) {
            self.reroute(exit);
        }
    }

    fn reroute(&mut self, exit: usize) {
        self.exit_failed(exit);
        if self.route.exit != exit {
            return;
        }
        let exit = if self.pinned_exit {
            exit
        } else {
            match route::choose_exit(&self.nodes, &self.avoid_exits, &mut self.rng) {
                Ok(exit) => exit,
                Err(_) => return,
            }
        };
        let mut avoid = Avoid::default();
        if !sim_canary!("route-keeps-dead-mix") {
            for at in [self.route.mix, self.route.mix_back] {
                if let Some(node) = self.nodes.get(at) {
                    avoid.add(node.member.address);
                }
            }
        }
        if let Ok(route) = route::choose_gateway(&self.nodes, exit, &avoid, &mut self.rng) {
            self.route = route;
        }
    }

    pub fn reply_ids(&self) -> impl Iterator<Item = &Id> {
        self.pending.iter().map(|pending| &pending.id)
    }

    pub fn tunnel_ids(&self) -> impl Iterator<Item = &[u8; TUNNEL_ID_LEN]> {
        self.slots.iter().flatten().map(|slot| &slot.tunnel.id)
    }

    fn entry_to_claim(&self, now_ms: u64) -> Option<(usize, bool)> {
        let mut expected = None;
        let mut rested = None;
        for pending in self.pending.iter().filter(|pending| !pending.claimed) {
            let Some(Some(slot)) = self.slots.get(pending.slot) else {
                continue;
            };
            if now_ms < self.entry_claims_at(pending.entry) {
                continue;
            }
            if slot.asked {
                return Some((pending.entry, true));
            }
            if slot.claims_at(pending.seq).is_none_or(|at| now_ms < at) {
                continue;
            }
            if slot.rested_ms.is_none() {
                let patient = now_ms >= slot.reclaim_ms + u64::from(CLAIM_SHORT_WAIT_MS);
                expected = match expected {
                    Some((entry, before)) => Some((entry, before && patient)),
                    None => Some((pending.entry, patient)),
                };
            } else {
                rested = rested.or(Some((pending.entry, true)));
            }
        }
        expected.or(rested.filter(|_| self.claims.is_empty() || sim_canary!("claims-pile-up")))
    }

    fn entry_claims_at(&self, entry: usize) -> u64 {
        let paced = self.paces.iter().find(|pace| pace.entry == entry);
        let paced_ms = paced.map_or(0, |pace| pace.claims_ms);
        if entry == self.route.entry {
            paced_ms
        } else {
            self.left_claim_ms.max(paced_ms)
        }
    }

    fn claim_ids(&mut self, entry: usize) -> Vec<Id> {
        let mut ids = Vec::new();
        let slots = &self.slots;
        let live = |pending: &Pending| {
            let place = slots.get(pending.slot).and_then(Option::as_ref);
            !pending.claimed && place.is_some_and(|slot| slot.seq == pending.seq)
        };
        if !sim_canary!("claims-leave-out-the-newest") {
            self.pending.sort_by_key(|pending| !live(pending));
        }
        let mut rested = [0_usize; TUNNELS_MAX];
        for pending in self
            .pending
            .iter_mut()
            .filter(|pending| pending.entry == entry)
        {
            if ids.len() >= IDS_MAX {
                break;
            }
            let resting = self
                .slots
                .get(pending.slot)
                .and_then(Option::as_ref)
                .is_some_and(|slot| slot.rested_ms.is_some());
            if resting && let Some(listed) = rested.get_mut(pending.slot) {
                if *listed >= RESTED_IDS_MAX {
                    continue;
                }
                *listed += 1;
            }
            pending.claimed = true;
            ids.push(pending.id);
            if let Some(Some(slot)) = self.slots.get_mut(pending.slot) {
                slot.asked = false;
            }
        }
        ids
    }

    fn poll_claim(&mut self, now_ms: u64) -> Option<Request> {
        if self.claims.len() >= CLAIMS_MAX {
            return None;
        }
        self.expire(now_ms);
        let (entry, patient) = self.entry_to_claim(now_ms)?;
        let ids = self.claim_ids(entry);
        let mut acks = Vec::new();
        self.acks.retain(|(at, id)| {
            if *at == entry && acks.len() < ACKS_MAX {
                acks.push(*id);
                false
            } else {
                true
            }
        });
        let host = self
            .nodes
            .get(entry)?
            .member
            .ingress_host()
            .map(String::from)?;
        let token = self.token();
        let held = self.claims.iter().filter(|claim| claim.long).count();
        let long = (patient && held < CLAIMS_LONG_MAX) || sim_canary!("every-claim-waits-long");
        let wait_ms = if long {
            CLAIM_WAIT_MS
        } else {
            CLAIM_SHORT_WAIT_MS
        };
        let body = claim::claim_body(&ids, &acks, wait_ms);
        self.claims.push(Claim {
            token,
            entry,
            ids,
            long,
        });
        Some(Request {
            token,
            host,
            purpose: Purpose::Claim,
            body,
            wait_ms,
        })
    }

    pub fn deadline(&self) -> Option<u64> {
        let held_ms = self.probe_until_ms.unwrap_or(0).max(self.hold_until_ms);
        self.slots
            .iter()
            .flatten()
            .filter(|slot| !slot.released && slot.rested_ms.is_none())
            .filter_map(|slot| slot.tunnel.deadline())
            .chain(self.reclaim_at())
            .chain(self.paced_at())
            .chain((held_ms > self.polled_ms).then_some(held_ms))
            .map(|at| at.max(held_ms))
            .min()
    }

    fn reclaim_at(&self) -> Option<u64> {
        self.pending
            .iter()
            .filter(|pending| !pending.claimed)
            .filter_map(|pending| {
                let slot = self.slots.get(pending.slot)?.as_ref()?;
                let at = slot.claims_at(pending.seq)?;
                Some(at.max(self.entry_claims_at(pending.entry)))
            })
            .filter(|at| *at > self.polled_ms)
            .min()
    }

    pub fn wants_to_send(&self) -> bool {
        !self.queue.is_empty()
    }
}

impl Client {
    pub fn on_answer(&mut self, token: u64, answer: &Answer<'_>, now_ms: u64) {
        let _dit = dit::Guard::set();
        if let Some(at) = self
            .in_flight
            .iter()
            .position(|(token_sent, _)| *token_sent == token)
        {
            let (_, sent) = self.in_flight.swap_remove(at);
            if let Answer::Busy(body) = answer
                && !sim_canary!("busy-gateway-counts-as-lost")
            {
                return self.packet_refused(sent, token, body, now_ms);
            }
            if matches!(
                answer,
                Answer::Busy(_) | Answer::Refused | Answer::Unreachable
            ) {
                self.packet_lost(sent, now_ms);
                self.gateway_failed(sent.entry, token, now_ms);
                return;
            }
            self.gateway_works();
            self.pace_eases(sent.entry, token);
            if let Some(Some(place)) = sent.slot.and_then(|slot| self.slots.get_mut(slot)) {
                place.tunnel.on_accepted(now_ms);
            }
            return;
        }
        let Some(at) = self.claims.iter().position(|claim| claim.token == token) else {
            return;
        };
        let claim = self.claims.swap_remove(at);
        match answer {
            Answer::Batch(body) => self.on_batch(claim.entry, token, body, now_ms),
            Answer::Empty | Answer::Accepted => self.gateway_works(),
            Answer::Busy(_) => {
                self.slow_down(claim.entry, token, now_ms);
                if let Some(pace) = self.pace_of(claim.entry) {
                    pace.claims_ms = now_ms.saturating_add(BUSY_PAUSE_MS);
                }
            }
            Answer::Refused | Answer::Unreachable => {
                for place in self.slots_waiting_at(claim.entry) {
                    place.tunnel.on_deaf();
                }
                self.gateway_failed(claim.entry, token, now_ms);
                if claim.entry != self.route.entry {
                    self.left_claim_ms = now_ms.saturating_add(LEFT_CLAIM_MS);
                }
            }
        }
        let claims = &self.claims;
        for pending in &mut self.pending {
            if claim.ids.contains(&pending.id) {
                pending.claimed = !sim_canary!("claims-pile-up")
                    && claims.iter().any(|open| open.ids.contains(&pending.id));
            }
        }
    }

    fn slots_waiting_at(&mut self, entry: usize) -> impl Iterator<Item = &mut Slot> {
        let pending = &self.pending;
        self.slots
            .iter_mut()
            .enumerate()
            .filter_map(move |(at, place)| {
                let place = place.as_mut().filter(|place| place.rested_ms.is_none())?;
                let waits = pending.iter().any(|pending| {
                    pending.slot == at && pending.entry == entry && pending.seq == place.seq
                });
                waits.then_some(place)
            })
    }

    fn packet_lost(&mut self, sent: Sent, now_ms: u64) {
        if let Some(Some(place)) = sent.slot.and_then(|slot| self.slots.get_mut(slot)) {
            place.tunnel.on_lost(now_ms);
        }
    }

    fn on_batch(&mut self, entry: usize, token: u64, body: &[u8], now_ms: u64) {
        let Ok(mut batch) = claim::read_batch(body) else {
            self.gateway_failed(entry, token, now_ms);
            return;
        };
        // Bound: a batch holds at most `IDS_MAX` items, checked by `read_batch`.
        while let Ok(Some(item)) = batch.next_item() {
            if self.acks.len() < PENDING_MAX {
                self.acks.push((entry, item.id));
            }
            let Some(at) = self
                .pending
                .iter()
                .position(|pending| pending.id == item.id)
            else {
                continue;
            };
            let pending = self.pending.remove(at);
            self.on_reply(&pending, item.data, now_ms);
        }
        self.gateway_works();
    }

    fn on_reply(&mut self, pending: &Pending, data: &[u8], now_ms: u64) {
        let mut body = data.to_vec();
        let Ok(len) = pending.recovery.open(&mut body) else {
            return;
        };
        let Some(message) = body.get(..len) else {
            return;
        };
        let Ok((_, fragment)) = decode_service_response(message) else {
            return;
        };
        if fragment.total != 1 || fragment.sequence != 0 || fragment.fec.is_some() {
            return;
        }
        let Ok(reply) = decode_tunnel_reply(fragment.data) else {
            return;
        };
        let Some(Some(slot)) = self.slots.get_mut(pending.slot) else {
            return;
        };
        if slot.generation != pending.generation {
            return;
        }
        let exit = slot.exit;
        if matches!(&reply, TunnelReply::Data { data, .. } if data.len() < PART_DATA_MAX) {
            slot.reclaim_ms = now_ms + RECLAIM_MS;
        }
        let heard = slot.tunnel.on_reply(&reply, now_ms);
        if let Some(rtt_ms) = slot.tunnel.opening_rtt_ms() {
            self.rtt_ms = rtt_ms;
        }
        match heard {
            Heard::Nothing => {}
            Heard::Reopen => self.reopen(pending.slot, now_ms),
            Heard::Failed(error) => {
                if let Some(Some(place)) = self.slots.get_mut(pending.slot) {
                    place.noticed = true;
                }
                if error.kind == Kind::ExitUnavailable {
                    self.reroute(exit);
                }
            }
        }
    }

    fn reopen(&mut self, slot: usize, now_ms: u64) {
        let Some(Some(place)) = self.slots.get(slot) else {
            return;
        };
        let failed = place.exit;
        self.exit_failed(failed);
        let exit = if self.route.exit == failed {
            match route::choose_exit(&self.nodes, &self.avoid_exits, &mut self.rng) {
                Ok(exit) => exit,
                Err(error) => {
                    if let Some(Some(place)) = self.slots.get_mut(slot) {
                        place.tunnel.set_failed(error);
                    }
                    return;
                }
            }
        } else {
            self.route.exit
        };
        self.route.exit = exit;
        let id: [u8; TUNNEL_ID_LEN] = self.rng.array();
        if let Some(Some(place)) = self.slots.get_mut(slot) {
            place.exit = exit;
            if !place.tunnel.reopen(id, now_ms) {
                place.tunnel.set_failed(Error::new(
                    Kind::ExitUnavailable,
                    "every exit refused the tunnel",
                ));
            }
        }
    }

    fn exit_failed(&mut self, exit: usize) {
        if let Some(node) = self.nodes.get(exit) {
            self.avoid_exits.add(node.member.address);
        }
    }

    pub fn failed_exits(&self) -> &[[u8; 20]] {
        self.avoid_exits.list()
    }

    fn gateway_failed(&mut self, entry: usize, token: u64, now_ms: u64) {
        let known = token < self.failed_token || entry != self.route.entry;
        if known || sim_canary!("route-keeps-dead-gateway") {
            return;
        }
        self.failed_token = self.next_token;
        self.route_failures = self.route_failures.saturating_add(1);
        if self.route_failures <= REDIALS_MAX {
            return;
        }
        if !sim_canary!("redials-never-pause") {
            let doublings = (self.route_failures - REDIALS_MAX - 1).min(REDIAL_MS_MAX.ilog2());
            let wait_ms = (REDIAL_MS_MIN << doublings).min(REDIAL_MS_MAX);
            self.hold_until_ms = now_ms.saturating_add(wait_ms);
        }
        let (left, kept) = core::mem::take(&mut self.queue)
            .into_iter()
            .partition::<VecDeque<_>, _>(|(_, sent)| sent.entry == entry);
        self.queue = kept;
        for (_, sent) in left {
            self.packet_lost(sent, now_ms);
        }
        for place in self.slots_waiting_at(entry) {
            place.tunnel.on_gateway_left(now_ms);
        }
        self.leave_gateway();
    }

    fn leave_gateway(&mut self) {
        if let Some(node) = self.nodes.get(self.route.entry) {
            self.avoid_gateways.add(node.member.address);
        }
        if let Ok(route) = route::choose_gateway(
            &self.nodes,
            self.route.exit,
            &self.avoid_gateways,
            &mut self.rng,
        ) {
            self.route = route;
        }
    }
}

impl Client {
    pub fn avoid_exits(&mut self, addresses: &[[u8; 20]]) {
        for address in addresses.iter().take(route::AVOID_MAX) {
            self.avoid_exits.add(*address);
        }
        if self.pinned_exit {
            return;
        }
        let current = self
            .nodes
            .get(self.route.exit)
            .map(|node| node.member.address);
        if current.is_some_and(|address| self.avoid_exits.contains(&address)) {
            let exit = self.route.exit;
            self.reroute(exit);
        }
    }
}

impl Client {
    pub fn pin_exit(&mut self, address: &[u8; 20]) -> Result<(), Error> {
        let exit = self
            .nodes
            .iter()
            .position(|node| route::usable(node, LAYER_EXIT) && node.member.address == *address)
            .ok_or(Error::new(
                Kind::ExitUnavailable,
                "the pinned exit is not an eligible exit",
            ))?;
        self.route = route::choose_gateway(&self.nodes, exit, &Avoid::default(), &mut self.rng)?;
        self.pinned_exit = true;
        Ok(())
    }
}
