use std::collections::BTreeMap;
use std::net::{IpAddr, Ipv4Addr, SocketAddr};

use anon_rpc_nym::dns::{Answer, DnsError, Family, Query, RESPONSE_LEN_MAX};
use anon_rpc_nym::kind::Kind;
use anon_rpc_nym::rng::Drbg;
use channel::oneshot;
use tcpip::Stack;
use tcpip::udp::UdpId;

use super::{Actor, now};
use crate::bounds::{
    LOOKUP_FULL_MS, LOOKUP_MS_MAX, LOOKUP_RETRY_MS, LOOKUP_SENDS_MAX, LOOKUPS_MAX,
    NAMES_CACHED_MAX, PROBE_ACKS, PROBE_MS_MAX, PROBE_MS_MIN, TTL_SECONDS_MAX, TTL_SECONDS_MIN,
};
use crate::failure::Failure;

const PORT: u16 = 53;
pub(super) const RESOLVERS: [IpAddr; 2] = [
    IpAddr::V4(Ipv4Addr::new(1, 1, 1, 1)),
    IpAddr::V4(Ipv4Addr::new(8, 8, 8, 8)),
];

pub(crate) type Found = Result<Vec<IpAddr>, Failure>;

struct Cached {
    addresses: Vec<IpAddr>,
    until_ms: u64,
}

struct Asked {
    host: String,
    query: Query,
    since_ms: u64,
    due_ms: u64,
    sent: u32,
    replies: Vec<oneshot::Sender<Found>>,
}

struct Probed {
    since_ms: u64,
    acks: u64,
    patience_ms: u64,
    answered: bool,
}

pub(super) enum Probe {
    Waiting,
    Answered,
    Failed,
}

#[derive(Default)]
pub(super) struct Names {
    cache: BTreeMap<String, Cached>,
    asked: Vec<Asked>,
    socket: Option<UdpId>,
    probe: Option<Probed>,
}

fn query(rng: &mut Drbg, host: &str, family: Family) -> Result<Query, Failure> {
    let id = u16::from_le_bytes(rng.array());
    Query::new(id, host, family).map_err(|error| failure(host, error))
}

fn failure(host: &str, error: DnsError) -> Failure {
    match error {
        DnsError::Name => {
            let detail = format!("{host} is not a host name");
            Failure::nym(Kind::InvalidStreamTarget, detail)
        }
        DnsError::NotFound => {
            Failure::nym(Kind::RemoteHostNotFound, format!("{host} does not exist"))
        }
        DnsError::NotOurs | DnsError::Malformed | DnsError::Failed(_) => {
            let detail = format!("the resolver could not answer for {host}: {error:?}");
            Failure::nym(Kind::RemoteHostNotFound, detail)
        }
    }
}

impl Asked {
    fn finish(self, found: &Found) {
        for reply in self.replies {
            let _ = reply.send(found.clone());
        }
    }

    fn send(&mut self, stack: &mut Stack, socket: UdpId, now_ms: u64) {
        let turn = usize::try_from(self.sent).unwrap_or(0) % RESOLVERS.len();
        let Some(resolver) = RESOLVERS.get(turn) else {
            return;
        };
        let remote = SocketAddr::new(*resolver, PORT);
        let sent = stack.udp_send(socket, remote, self.query.bytes()).is_ok();
        self.sent += u32::from(sent);
        let wait_ms = if sent {
            LOOKUP_RETRY_MS
        } else {
            LOOKUP_FULL_MS
        };
        self.due_ms = now_ms.saturating_add(wait_ms);
    }
}

impl Names {
    pub(super) fn is_serving(&self) -> bool {
        self.asked.iter().any(|asked| !asked.replies.is_empty())
    }

    pub(super) fn ask(
        &mut self,
        host: &str,
        reply: Option<oneshot::Sender<Found>>,
        rng: &mut Drbg,
        now_ms: u64,
    ) {
        self.cache.retain(|_, held| held.until_ms > now_ms);
        let known = self.cache.get(host).map(|held| Ok(held.addresses.clone()));
        let full = self.asked.len() >= LOOKUPS_MAX;
        let refused = full.then_some(Err(Failure::Full("lookups")));
        let held = self.asked.iter_mut().find(|asked| asked.host == host);
        if let (None, Some(asked)) = (&known, held) {
            asked.replies.extend(reply);
            return;
        }
        let found = match (known.or(refused), query(rng, host, Family::V4)) {
            (Some(found), _) => found,
            (None, Err(failure)) => Err(failure),
            (None, Ok(query)) => {
                self.asked.push(Asked {
                    host: host.to_owned(),
                    query,
                    since_ms: now_ms,
                    due_ms: now_ms,
                    sent: 0,
                    replies: reply.into_iter().collect(),
                });
                return;
            }
        };
        if let Some(reply) = reply {
            let _ = reply.send(found);
        }
    }

    fn open(&mut self, stack: &mut Stack, now_ms: u64, probe: Probed) -> Result<(), Kind> {
        let socket = stack.udp_bind().map_err(|_| Kind::ExitUnavailable)?;
        self.socket = Some(socket);
        self.cache.clear();
        for asked in &mut self.asked {
            (asked.sent, asked.due_ms) = (0, now_ms);
        }
        self.probe = Some(probe);
        Ok(())
    }

    pub(super) fn exit_lost(&mut self) {
        self.socket = None;
        self.probe = None;
    }

    pub(super) fn refuse(&self, remote: SocketAddr) -> bool {
        self.probe.is_some() && remote.port() == PORT && RESOLVERS.contains(&remote.ip())
    }

    pub(super) fn poll(&mut self, stack: Option<&mut Stack>, rng: &mut Drbg, now_ms: u64) -> bool {
        let mut progressed = false;
        if let (Some(stack), Some(socket)) = (stack, self.socket) {
            let mut message = [0u8; RESPONSE_LEN_MAX];
            // Bound: the socket queues at most UDP_QUEUE_DATAGRAMS_MAX datagrams.
            for _ in 0..tcpip::udp::UDP_QUEUE_DATAGRAMS_MAX {
                let Ok(Some((len, from))) = stack.udp_recv(socket, &mut message) else {
                    break;
                };
                progressed = true;
                let known = from.port() == PORT && RESOLVERS.contains(&from.ip());
                if known || sim_canary!("lookup-from-anyone") {
                    let message = message.get(..len).unwrap_or_default();
                    self.hear(message, rng, now_ms);
                }
            }
            for asked in &mut self.asked {
                let again = asked.sent == 0 || !sim_canary!("lookup-never-retried");
                if asked.due_ms <= now_ms && asked.sent < LOOKUP_SENDS_MAX && again {
                    asked.send(stack, socket, now_ms);
                    progressed = true;
                }
            }
        }
        self.expire(now_ms) | progressed
    }

    fn expire(&mut self, now_ms: u64) -> bool {
        let late = |asked: &mut Asked| now_ms.saturating_sub(asked.since_ms) >= LOOKUP_MS_MAX;
        let expired: Vec<_> = self.asked.extract_if(.., late).collect();
        let progressed = !expired.is_empty();
        for asked in expired {
            let detail = format!("no resolver answered for {} in time", asked.host);
            asked.finish(&Err(Failure::nym(Kind::StreamTimeout, detail)));
        }
        progressed
    }

    fn hear(&mut self, message: &[u8], rng: &mut Drbg, now_ms: u64) {
        let heard = self.asked.iter().enumerate().find_map(|(at, asked)| {
            let read = asked.query.read(message);
            let ours = read != Err(DnsError::NotOurs) || sim_canary!("lookup-any-answer");
            ours.then_some((at, read))
        });
        let Some((at, read)) = heard else {
            return;
        };
        if let Some(probe) = &mut self.probe {
            probe.answered = true;
        }
        let mut asked = self.asked.swap_remove(at);
        let found = match read {
            Ok(answer) if !answer.addresses.is_empty() => {
                self.keep(&asked.host, &answer, now_ms);
                Ok(answer.addresses)
            }
            Ok(_) if asked.query.family() == Family::V4 => {
                match query(rng, &asked.host, Family::V6) {
                    Ok(query) => {
                        (asked.query, asked.sent, asked.due_ms) = (query, 0, now_ms);
                        return self.asked.push(asked);
                    }
                    Err(failure) => Err(failure),
                }
            }
            Ok(_) => {
                let detail = format!("{} has no address", asked.host);
                Err(Failure::nym(Kind::RemoteHostNotFound, detail))
            }
            Err(DnsError::Malformed | DnsError::Failed(_)) if asked.sent < LOOKUP_SENDS_MAX => {
                asked.due_ms = now_ms;
                return self.asked.push(asked);
            }
            Err(error) => Err(failure(&asked.host, error)),
        };
        asked.finish(&found);
    }

    fn keep(&mut self, host: &str, answer: &Answer, now_ms: u64) {
        if self.cache.len() >= NAMES_CACHED_MAX {
            self.cache.pop_first();
        }
        let ttl = answer.ttl_seconds.clamp(TTL_SECONDS_MIN, TTL_SECONDS_MAX);
        let held = Cached {
            addresses: answer.addresses.clone(),
            until_ms: now_ms.saturating_add(u64::from(ttl) * 1_000),
        };
        self.cache.insert(host.to_owned(), held);
    }

    pub(super) fn poll_probe(&mut self, now_ms: u64, acks: u64) -> Probe {
        let Some(probe) = &self.probe else {
            return Probe::Waiting;
        };
        if probe.answered {
            self.probe = None;
            return Probe::Answered;
        }
        let waited = now_ms.saturating_sub(probe.since_ms);
        let mixnet_works = acks.saturating_sub(probe.acks) >= PROBE_ACKS;
        let silent = waited >= probe.patience_ms && mixnet_works;
        let gives_up = silent || waited >= PROBE_MS_MAX;
        if gives_up && !sim_canary!("dead-exit-waits-for-boot") {
            return Probe::Failed;
        }
        Probe::Waiting
    }

    pub(super) fn deadline_ms(&self, now_ms: u64) -> u64 {
        let probe = self.probe.as_ref().map(|probe| {
            let early = probe.since_ms.saturating_add(probe.patience_ms);
            let late = probe.since_ms.saturating_add(PROBE_MS_MAX);
            if early > now_ms { early } else { late }
        });
        let asked = self.asked.iter().map(|asked| {
            let ends_ms = asked.since_ms.saturating_add(LOOKUP_MS_MAX);
            let sends = self.socket.is_some() && asked.sent < LOOKUP_SENDS_MAX;
            if sends {
                asked.due_ms.min(ends_ms)
            } else {
                ends_ms
            }
        });
        asked.chain(probe).min().unwrap_or(u64::MAX)
    }
}

impl Actor {
    pub(super) fn open_probe(&mut self) -> Result<(), Kind> {
        let now_ms = self.net.now_ms();
        let mut patience_ms = self.exits.patience_ms(now_ms);
        if sim_canary!("dead-exit-waits-for-slow-acks") {
            patience_ms = self.core.round_trip() / super::NANOS_PER_MS;
        }
        let probe = Probed {
            since_ms: now_ms,
            acks: self.core.counters().cover_acks,
            patience_ms: patience_ms.clamp(PROBE_MS_MIN, PROBE_MS_MAX),
            answered: false,
        };
        let stack = self.stack.as_mut().ok_or(Kind::ExitUnavailable)?;
        self.names.open(stack, now_ms, probe)?;
        if self.names.asked.is_empty() {
            self.names.ask(&self.probe, None, &mut self.rng, now_ms);
        }
        Ok(())
    }

    pub(super) fn poll_names(&mut self) -> bool {
        let now_ms = now(&*self.net).nanos / super::NANOS_PER_MS;
        self.names.poll(self.stack.as_mut(), &mut self.rng, now_ms)
    }
}
