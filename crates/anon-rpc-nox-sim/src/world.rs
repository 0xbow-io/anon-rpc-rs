use std::collections::BTreeMap;

use anon_rpc_nox::claim::{self, Item};
use anon_rpc_nox::json;
use anon_rpc_nox::payload::{
    REASSEMBLED_MAX, RELAYER_PADDED_MAX, Relayer, decode_padded_relayer, decode_tunnel_request,
};
use anon_rpc_nox::primitives::sha256_two;
use anon_rpc_nox::rng::Drbg;
use anon_rpc_nox::sphinx::node::{Peeled, peel};
use anon_rpc_nox::sphinx::{DELIVERY_ID_LEN, HEADER_LEN, PACKET_LEN};
use anon_rpc_nox::surb::Surb;
use anon_rpc_nox::topology::{LAYER_ENTRY, LAYER_EXIT};

use crate::exit::{Behavior, Exit, FLUSH_MS, Sealed};
use crate::members::{Member, host_of};

pub const STORE_MAX: usize = 4_096;
pub const FRAGMENT_SETS_MAX: usize = 64;
pub const SURBS_DECODED_MAX: usize = 64;

#[derive(Clone, Copy, Debug, Default)]
pub struct Faults {
    pub drop_per_mille: u64,
    pub duplicate_per_mille: u64,
    pub jitter_ms: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Reply {
    Accepted,
    Batch(Vec<u8>),
    Empty,
    Refused,
    Unreachable,
}

enum Event {
    Packet {
        node: usize,
        packet: Vec<u8>,
    },
    Answer {
        client: usize,
        token: u64,
        reply: Reply,
    },
    Flush {
        node: usize,
    },
    Wake,
}

struct Waiting {
    client: usize,
    token: u64,
    entry: usize,
    ids: Vec<[u8; DELIVERY_ID_LEN]>,
    until: u64,
}

struct Stored {
    id: [u8; DELIVERY_ID_LEN],
    body: Vec<u8>,
    claimed: bool,
}

type FragmentSet = (usize, u64, Vec<Option<Vec<u8>>>);
type ClaimRequest = (Vec<[u8; DELIVERY_ID_LEN]>, Vec<[u8; DELIVERY_ID_LEN]>, u32);

pub struct World {
    pub members: Vec<Member>,
    pub faults: Faults,
    pub lose_hop: Option<u64>,
    pub dead: Vec<bool>,
    pub claims_down: bool,
    rng: Drbg,
    events: BTreeMap<(u64, u64), Event>,
    order: u64,
    exits: Vec<Option<Exit>>,
    stores: Vec<Vec<Stored>>,
    waiting: Vec<Waiting>,
    fragments: Vec<FragmentSet>,
    pub digest: [u8; 32],
    pub delivered_replies: u64,
    pub wasted_bytes: u64,
    pub uploaded_again: u64,
}

impl World {
    pub fn new(
        members: Vec<Member>,
        faults: Faults,
        seed: &[u8; 64],
        behaviors: &[Behavior],
    ) -> World {
        let count = members.len();
        let mut exits = Vec::new();
        let mut exit_index = 0;
        for member in &members {
            if member.layer == LAYER_EXIT {
                let behavior = behaviors.get(exit_index).copied().unwrap_or_default();
                exits.push(Some(Exit::new(behavior)));
                exit_index += 1;
            } else {
                exits.push(None);
            }
        }
        World {
            members,
            faults,
            lose_hop: None,
            dead: vec![false; count],
            claims_down: false,
            rng: Drbg::new(seed),
            events: BTreeMap::new(),
            order: 0,
            exits,
            stores: (0..count).map(|_| Vec::new()).collect(),
            waiting: Vec::new(),
            fragments: Vec::new(),
            digest: [0; 32],
            delivered_replies: 0,
            wasted_bytes: 0,
            uploaded_again: 0,
        }
    }

    pub fn replace(&mut self, at: usize, member: Member) {
        let exit = member.layer == LAYER_EXIT;
        if let Some(slot) = self.members.get_mut(at) {
            *slot = member;
        }
        if let Some(slot) = self.exits.get_mut(at) {
            *slot = exit.then(|| Exit::new(Behavior::default()));
        }
        if let Some(store) = self.stores.get_mut(at) {
            store.clear();
        }
    }

    fn note(&mut self, tag: &[u8], value: u64) {
        let mut line = tag.to_vec();
        line.extend_from_slice(&value.to_be_bytes());
        self.digest = sha256_two(&self.digest, &line);
    }

    fn at(&mut self, when: u64, event: Event) {
        self.order += 1;
        self.events.insert((when, self.order), event);
    }

    fn latency(&mut self) -> u64 {
        5 + self.rng.below(self.faults.jitter_ms.max(1) + 20)
    }

    pub fn next_at(&self) -> Option<u64> {
        let event = self.events.keys().next().map(|(when, _)| *when);
        let claim = self.waiting.iter().map(|waiting| waiting.until).min();
        let hold = self
            .exits
            .iter()
            .flatten()
            .filter_map(Exit::next_hold)
            .min();
        [event, claim, hold].into_iter().flatten().min()
    }

    fn node_by_host(&self, host: &str) -> Option<usize> {
        self.members
            .iter()
            .position(|member| host_of(&member.ingress) == host && member.layer == LAYER_ENTRY)
    }

    fn node_by_url(&self, url: &[u8]) -> Option<usize> {
        self.members
            .iter()
            .position(|member| member.url.as_bytes() == url)
    }

    fn hop(&mut self, node: usize, packet: Vec<u8>, now_ms: u64) {
        if self.dead.get(node).copied().unwrap_or(true) {
            return;
        }
        if let Some(left) = self.lose_hop {
            self.lose_hop = left.checked_sub(1);
            if left == 0 {
                self.note(b"lose", now_ms);
                return;
            }
        }
        if self.rng.below(1_000) < self.faults.drop_per_mille {
            self.note(b"drop", now_ms);
            return;
        }
        if self.rng.below(1_000) < self.faults.duplicate_per_mille {
            let when = now_ms + self.latency();
            self.at(
                when,
                Event::Packet {
                    node,
                    packet: packet.clone(),
                },
            );
        }
        let when = now_ms + self.latency();
        self.at(when, Event::Packet { node, packet });
    }

    pub fn post_packet(
        &mut self,
        client: usize,
        token: u64,
        host: &str,
        packet: Vec<u8>,
        now_ms: u64,
    ) {
        let node = self.node_by_host(host);
        let alive = node.is_some_and(|node| !self.dead.get(node).copied().unwrap_or(true));
        let when = now_ms + self.latency();
        let reply = match node {
            Some(node) if alive && packet.len() == PACKET_LEN => {
                self.hop(node, packet, now_ms);
                Reply::Accepted
            }
            Some(_) if alive => Reply::Refused,
            _ => Reply::Unreachable,
        };
        self.at(
            when,
            Event::Answer {
                client,
                token,
                reply,
            },
        );
    }

    pub fn post_claim(&mut self, client: usize, token: u64, host: &str, body: &[u8], now_ms: u64) {
        let node = self.node_by_host(host).filter(|_| !self.claims_down);
        let when = now_ms + self.latency();
        let Some(entry) = node.filter(|node| !self.dead.get(*node).copied().unwrap_or(true)) else {
            self.at(
                when,
                Event::Answer {
                    client,
                    token,
                    reply: Reply::Unreachable,
                },
            );
            return;
        };
        let Some((ids, acks, wait_ms)) = parse_claim(body) else {
            self.at(
                when,
                Event::Answer {
                    client,
                    token,
                    reply: Reply::Refused,
                },
            );
            return;
        };
        if let Some(store) = self.stores.get_mut(entry) {
            store.retain(|stored| !acks.contains(&stored.id));
        }
        let until = now_ms + u64::from(wait_ms);
        self.waiting.push(Waiting {
            client,
            token,
            entry,
            ids,
            until,
        });
        self.at(when, Event::Wake);
    }

    pub fn step(&mut self, now_ms: u64) -> Vec<(usize, u64, Reply)> {
        let mut answers = Vec::new();
        // Bound: each turn removes one event that is due; the queue is finite.
        while let Some((&(when, order), _)) = self.events.iter().next() {
            if when > now_ms {
                break;
            }
            let Some(event) = self.events.remove(&(when, order)) else {
                break;
            };
            self.handle(event, when, &mut answers);
        }
        self.flush_exits(now_ms);
        self.answer_claims(now_ms, &mut answers);
        answers
    }

    fn handle(&mut self, event: Event, when: u64, answers: &mut Vec<(usize, u64, Reply)>) {
        match event {
            Event::Packet { node, packet } => self.process(node, packet, when),
            Event::Answer {
                client,
                token,
                reply,
            } => {
                self.note(b"answer", token);
                answers.push((client, token, reply));
            }
            Event::Flush { node } => self.flush_exit(node, when),
            Event::Wake => {}
        }
    }

    fn process(&mut self, node: usize, mut packet: Vec<u8>, now_ms: u64) {
        if self.dead.get(node).copied().unwrap_or(true) {
            return;
        }
        let Some(secret) = self.members.get(node).map(|member| member.secret) else {
            return;
        };
        let Ok(peeled) = peel(&secret, &mut packet) else {
            self.note(b"bad-mac", now_ms);
            return;
        };
        self.note(b"peel", node as u64);
        match peeled {
            Peeled::Relay { next, .. } => {
                if let Some(next) = self.node_by_url(&next) {
                    self.hop(next, packet, now_ms);
                }
            }
            Peeled::Final {
                v2: true,
                delivery_id,
            } => self.store(node, delivery_id, &packet),
            Peeled::Final { v2: false, .. } => self.exit_body(node, &packet[HEADER_LEN..], now_ms),
        }
    }

    fn store(&mut self, node: usize, id: [u8; DELIVERY_ID_LEN], packet: &[u8]) {
        let Some(store) = self.stores.get_mut(node) else {
            return;
        };
        if store.len() >= STORE_MAX || store.iter().any(|stored| stored.id == id) {
            return;
        }
        let body = packet.get(HEADER_LEN..).unwrap_or_default().to_vec();
        store.push(Stored {
            id,
            body,
            claimed: false,
        });
        self.delivered_replies += 1;
    }

    fn exit_body(&mut self, node: usize, body: &[u8], now_ms: u64) {
        match decode_padded_relayer(body, RELAYER_PADDED_MAX) {
            Ok(Relayer::AnonymousRequest {
                inner,
                surbs,
                count,
            }) => {
                self.exit_request(node, inner, surbs, count, now_ms);
            }
            Ok(Relayer::Fragment(fragment)) => {
                let Some(joined) = self.reassemble(
                    node,
                    fragment.message_id,
                    fragment.total,
                    fragment.sequence,
                    fragment.data,
                ) else {
                    return;
                };
                if let Ok(Relayer::AnonymousRequest {
                    inner,
                    surbs,
                    count,
                }) = decode_padded_relayer(&joined, REASSEMBLED_MAX)
                {
                    self.exit_request(node, inner, surbs, count, now_ms);
                }
            }
            Err(_) => self.note(b"exit-undecodable", now_ms),
        }
    }

    fn reassemble(
        &mut self,
        node: usize,
        id: u64,
        total: u32,
        sequence: u32,
        data: &[u8],
    ) -> Option<Vec<u8>> {
        let total = usize::try_from(total)
            .ok()
            .filter(|total| *total > 0 && *total <= 16)?;
        let found = self
            .fragments
            .iter()
            .position(|(n, m, _)| *n == node && *m == id);
        let at = if let Some(at) = found {
            at
        } else {
            if self.fragments.len() >= FRAGMENT_SETS_MAX {
                self.fragments.remove(0);
            }
            self.fragments.push((node, id, vec![None; total]));
            self.fragments.len() - 1
        };
        let parts = &mut self.fragments.get_mut(at)?.2;
        *parts.get_mut(usize::try_from(sequence).ok()?)? = Some(data.to_vec());
        if parts.iter().any(Option::is_none) {
            return None;
        }
        let (_, _, parts) = self.fragments.swap_remove(at);
        Some(parts.into_iter().flatten().flatten().collect())
    }

    fn exit_request(&mut self, node: usize, inner: &[u8], surbs: &[u8], count: usize, now_ms: u64) {
        let Ok(request) = decode_tunnel_request(inner) else {
            self.note(b"exit-bad-request", now_ms);
            return;
        };
        let mut blocks = Vec::new();
        let mut rest = surbs;
        for _ in 0..count.min(SURBS_DECODED_MAX) {
            let Some((surb, used)) = Surb::decode(rest) else {
                return;
            };
            blocks.push(surb);
            rest = rest.get(used..).unwrap_or_default();
        }
        let Some(Some(exit)) = self.exits.get_mut(node) else {
            return;
        };
        let sealed = exit.request(request, blocks, now_ms);
        self.wasted_bytes += std::mem::take(&mut exit.wasted);
        self.uploaded_again += std::mem::take(&mut exit.uploaded_again);
        self.send_sealed(sealed, now_ms);
        let when = now_ms + FLUSH_MS;
        self.at(when, Event::Flush { node });
    }

    fn send_sealed(&mut self, sealed: Vec<Sealed>, now_ms: u64) {
        for item in sealed {
            if let Some(next) = self.node_by_url(&item.first_hop) {
                self.hop(next, item.packet, now_ms);
            }
        }
    }

    fn flush_exit(&mut self, node: usize, now_ms: u64) {
        if self.dead.get(node).copied().unwrap_or(true) {
            return;
        }
        let Some(Some(exit)) = self.exits.get_mut(node) else {
            return;
        };
        let sealed = exit.flush(now_ms);
        self.send_sealed(sealed, now_ms);
    }

    fn flush_exits(&mut self, now_ms: u64) {
        for node in 0..self.exits.len() {
            let due = self
                .exits
                .get(node)
                .and_then(Option::as_ref)
                .and_then(Exit::next_hold)
                .is_some_and(|hold| hold <= now_ms);
            if due {
                self.flush_exit(node, now_ms);
            }
        }
    }

    fn answer_claims(&mut self, now_ms: u64, answers: &mut Vec<(usize, u64, Reply)>) {
        let mut at = 0;
        // Bound: each turn either removes one waiting claim or moves past it.
        while at < self.waiting.len() {
            let waiting = &self.waiting[at];
            let store = self.stores.get_mut(waiting.entry);
            let ready: Vec<(bool, [u8; DELIVERY_ID_LEN], Vec<u8>)> = store
                .map(|store| {
                    store
                        .iter_mut()
                        .filter(|stored| waiting.ids.contains(&stored.id))
                        .take(claim::IDS_MAX)
                        .map(|stored| {
                            let item = (stored.claimed, stored.id, stored.body.clone());
                            stored.claimed = true;
                            item
                        })
                        .collect()
                })
                .unwrap_or_default();
            if ready.is_empty() && waiting.until > now_ms {
                at += 1;
                continue;
            }
            let waiting = self.waiting.swap_remove(at);
            let reply = if ready.is_empty() {
                Reply::Empty
            } else {
                let items: Vec<Item<'_>> = ready
                    .iter()
                    .map(|(reclaimed, id, data)| Item {
                        reclaimed: *reclaimed,
                        id: *id,
                        data,
                    })
                    .collect();
                let mut out = Vec::new();
                claim::write_batch(&items, &mut out);
                Reply::Batch(out)
            };
            self.note(b"claim", waiting.token);
            answers.push((waiting.client, waiting.token, reply));
        }
    }

    pub fn exit_sessions(&self) -> usize {
        self.exits
            .iter()
            .flatten()
            .map(|exit| exit.sessions.len())
            .sum()
    }
}

fn parse_claim(body: &[u8]) -> Option<ClaimRequest> {
    let doc = json::parse(body).ok()?;
    let root = doc.root();
    let list = |key: &str| -> Option<Vec<[u8; DELIVERY_ID_LEN]>> {
        root.get(key)?
            .children()
            .map(|item| claim::decode_hex(item.str()?.as_bytes()))
            .collect()
    };
    let ids = list("surb_ids")?;
    let acks = list("ack").unwrap_or_default();
    if root.get("encoding")?.str()? != "binary" || ids.len() > claim::IDS_MAX {
        return None;
    }
    let wait = root
        .get("wait_ms")?
        .u64()?
        .min(u64::from(claim::WAIT_MS_MAX));
    Some((ids, acks, u32::try_from(wait).ok()?))
}
