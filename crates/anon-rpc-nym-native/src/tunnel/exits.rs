use anon_rpc_nym::kind::Kind;
use anon_rpc_nym::rng::Drbg;
use anon_rpc_nym::route::{ExitNode, Topology};

use super::{Actor, Phase, Status, now};
use crate::bounds::{BOOT_MS_MAX, EXITS_AVOIDED_MAX, EXITS_TRIED_MAX, PROBE_MS_MAX, PROBE_MS_MIN};
use crate::failure::Failure;

pub(super) struct Exits {
    avoid: Vec<[u8; 32]>,
    current: Option<[u8; 32]>,
    tried: u32,
    asked_ms: u64,
}

impl Exits {
    pub(super) fn avoiding(mut avoid: Vec<[u8; 32]>) -> Exits {
        avoid.truncate(EXITS_AVOIDED_MAX);
        Exits {
            avoid,
            current: None,
            tried: 0,
            asked_ms: 0,
        }
    }

    fn pick(&mut self, topology: &Topology, rng: &mut Drbg) -> Option<ExitNode> {
        // Bound: each pass forgets one of at most EXITS_AVOIDED_MAX exits.
        loop {
            let picked = self.pick_unavoided(topology, rng);
            if picked.is_some() || self.avoid.is_empty() || sim_canary!("avoided-exits-lost") {
                return picked;
            }
            self.avoid.remove(0);
        }
    }

    fn pick_unavoided(&self, topology: &Topology, rng: &mut Drbg) -> Option<ExitNode> {
        let usable = |exit: &&ExitNode| !self.avoid.contains(&exit.recipient.gateway);
        let total: u64 = topology.exits.iter().filter(usable).map(weight).sum();
        if total == 0 {
            return None;
        }
        let mut at = rng.below(total);
        for exit in topology.exits.iter().filter(usable) {
            match at.checked_sub(weight(exit)) {
                Some(rest) => at = rest,
                None => return Some(*exit),
            }
        }
        None
    }

    pub(super) fn patience_ms(&self, now_ms: u64) -> u64 {
        let connect_ms = now_ms.saturating_sub(self.asked_ms);
        let trip_ms = connect_ms.saturating_add(connect_ms / 2);
        let doublings = if sim_canary!("patience-never-grows") {
            0
        } else {
            self.tried.saturating_sub(2).min(EXITS_TRIED_MAX)
        };
        trip_ms.clamp(PROBE_MS_MIN, PROBE_MS_MAX) << doublings
    }

    fn fail_current(&mut self) -> Option<[u8; 32]> {
        let failed = self.current.take()?;
        if self.avoid.len() == EXITS_AVOIDED_MAX {
            self.avoid.remove(0);
        }
        self.avoid.push(failed);
        Some(failed)
    }
}

fn weight(exit: &ExitNode) -> u64 {
    u64::from(exit.weight)
}

impl Actor {
    pub(super) fn next_exit(&mut self) {
        if self.exits.tried >= EXITS_TRIED_MAX {
            let detail = format!("{EXITS_TRIED_MAX} exits in a row failed");
            return self.end(Failure::nym(Kind::ExitUnavailable, detail));
        }
        self.exits.tried += 1;
        let Some(exit) = self.exits.pick(&self.topology, &mut self.rng) else {
            let detail = "the directory lists no usable exit";
            return self.end(Failure::nym(Kind::ExitUnavailable, detail));
        };
        self.exits.current = Some(exit.recipient.gateway);
        self.exits.asked_ms = self.net.now_ms();
        if let Err(kind) = self.core.connect_exit(&exit, now(&*self.net)) {
            self.end(Failure::nym(
                kind,
                "the exit request did not fit the send queue",
            ));
        }
    }

    pub(super) fn exit_failed(&mut self, kind: Kind) {
        if let Some(failed) = self.exits.fail_current() {
            self.report(Status::ExitFailed(failed));
        }
        self.stack = None;
        self.streams.end_all(Some(kind));
        self.names.exit_lost();
        if self.phase == Phase::Ready {
            self.exits.tried = 0;
            self.report(Status::Rebooting);
            self.phase = Phase::Booting {
                deadline_ms: self.net.now_ms().saturating_add(BOOT_MS_MAX),
            };
        }
        self.next_exit();
    }
}
