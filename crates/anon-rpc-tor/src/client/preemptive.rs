use super::circ::{CircId, Purpose};
use super::{Client, Transport};
use crate::kind::Kind;
use crate::path::guard::{GuardUsage, GuardUsageKind, RetryDelay};

pub(crate) const PREEMPTIVE_CIRCUITS: usize = 2;
pub(crate) const PREEMPTIVE_PORT: u16 = 443;
pub(crate) const PREEMPTIVE_INTERVAL_MS: u64 = 10_000;
pub(crate) const PREEMPTIVE_TRIES_MAX: u32 = 16;
pub(crate) const PREEMPTIVE_LOOK_MS: u64 = 60_000;
const PREEMPTIVE_RETRY_BASE_MS: u32 = 100;
const PREEMPTIVE_BACKOFF_BASE_MS: u32 = 10_000;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Slot {
    Spare,
    Building {
        circ: CircId,
        failures: u32,
        delay: RetryDelay,
    },
    Waiting {
        at_ms: u64,
        failures: u32,
        delay: RetryDelay,
    },
    Built,
    Failed,
}

impl Slot {
    fn settled(self) -> bool {
        matches!(self, Slot::Spare | Slot::Built | Slot::Failed)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Look {
    deadline_ms: u64,
    topup_ms: u64,
    slots: [Slot; PREEMPTIVE_CIRCUITS],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Preemptive {
    next_look_ms: u64,
    backoff: RetryDelay,
    look: Option<Look>,
}

impl Preemptive {
    pub(crate) fn new() -> Self {
        Self {
            next_look_ms: 0,
            backoff: RetryDelay::from_ms(PREEMPTIVE_BACKOFF_BASE_MS),
            look: None,
        }
    }

    pub(crate) fn wake_ms(&self) -> u64 {
        let Some(look) = &self.look else {
            return self.next_look_ms;
        };
        look.slots
            .iter()
            .filter_map(|slot| match slot {
                Slot::Waiting { at_ms, .. } => Some(*at_ms),
                Slot::Building { .. } => Some(look.deadline_ms),
                _ => None,
            })
            .chain([look.topup_ms])
            .min()
            .unwrap_or(look.deadline_ms)
    }
}

impl<T: Transport> Client<T> {
    pub(crate) fn keep_preemptive(&mut self) {
        if !self.boot.is_usable() {
            return;
        }
        let now_ms = self.now.mono_ms;
        let mut preemptive = self.boot.preemptive;
        let mut look = match preemptive.look {
            Some(look) => look,
            None if now_ms >= preemptive.next_look_ms => self.start_look(now_ms),
            None => return,
        };
        for slot in &mut look.slots {
            *slot = match *slot {
                Slot::Building { .. } | Slot::Waiting { .. } if now_ms >= look.deadline_ms => {
                    Slot::Failed
                }
                Slot::Waiting {
                    at_ms,
                    failures,
                    delay,
                } if now_ms >= at_ms => self.try_preemptive(failures, delay, look.deadline_ms),
                other => other,
            };
        }
        if now_ms >= look.topup_ms && now_ms < look.deadline_ms {
            self.top_up(&mut look, now_ms);
        }
        preemptive.look = Some(look);
        self.boot.preemptive = preemptive;
        self.end_look_if_settled();
    }

    fn spare_count(&self, now_ms: u64) -> usize {
        self.circs
            .iter()
            .filter(|(_, circ)| circ.isolation.is_none() && circ.streams == 0)
            .filter(|(_, circ)| circ.purpose == Purpose::Exit)
            .filter(|(_, circ)| circ.dirty_since_ms.is_none_or(|since| now_ms >= since))
            .count()
    }

    fn top_up(&mut self, look: &mut Look, now_ms: u64) {
        let missing = PREEMPTIVE_CIRCUITS.saturating_sub(self.spare_count(now_ms));
        let claimed = look
            .slots
            .iter_mut()
            .filter(|slot| matches!(slot, Slot::Spare | Slot::Built));
        for slot in claimed.take(missing) {
            let delay = RetryDelay::from_ms(PREEMPTIVE_RETRY_BASE_MS);
            *slot = self.try_preemptive(0, delay, look.deadline_ms);
        }
        look.topup_ms = now_ms.saturating_add(PREEMPTIVE_INTERVAL_MS);
    }

    fn start_look(&mut self, now_ms: u64) -> Look {
        let spare = self.spare_count(now_ms);
        let deadline_ms = now_ms.saturating_add(PREEMPTIVE_LOOK_MS);
        let mut slots = [Slot::Spare; PREEMPTIVE_CIRCUITS];
        for slot in slots.iter_mut().skip(spare) {
            let delay = RetryDelay::from_ms(PREEMPTIVE_RETRY_BASE_MS);
            *slot = self.try_preemptive(0, delay, deadline_ms);
        }
        Look {
            deadline_ms,
            topup_ms: now_ms.saturating_add(PREEMPTIVE_INTERVAL_MS),
            slots,
        }
    }

    fn try_preemptive(&mut self, failures: u32, delay: RetryDelay, deadline_ms: u64) -> Slot {
        match self.launch_exit(None, PREEMPTIVE_PORT) {
            Ok(circ) => Slot::Building {
                circ,
                failures,
                delay,
            },
            Err(Kind::TransientFailure) => {
                let usage = GuardUsage {
                    kind: GuardUsageKind::Data,
                    avoid: &[],
                };
                let retry_at_ms = self.guards.next_retry_ms(&usage);
                self.preemptive_failed(failures, delay, retry_at_ms, deadline_ms)
            }
            Err(_) => Slot::Failed,
        }
    }

    fn preemptive_failed(
        &mut self,
        failures: u32,
        mut delay: RetryDelay,
        retry_at_ms: Option<u64>,
        deadline_ms: u64,
    ) -> Slot {
        let failures = failures.saturating_add(1);
        if failures >= PREEMPTIVE_TRIES_MAX || sim_canary!("client-preemptive-waits-for-the-look") {
            return Slot::Failed;
        }
        let now_ms = self.now.mono_ms;
        let at_ms = retry_at_ms
            .filter(|at_ms| *at_ms > now_ms)
            .unwrap_or_else(|| {
                now_ms.saturating_add(u64::from(delay.next_ms_first_fixed(&mut self.rng)))
            });
        Slot::Waiting {
            at_ms: at_ms.min(deadline_ms),
            failures,
            delay,
        }
    }

    pub(crate) fn preemptive_built(&mut self, id: CircId) {
        self.settle_preemptive(id, true);
    }

    pub(crate) fn preemptive_lost(&mut self, id: CircId) {
        self.settle_preemptive(id, false);
    }

    fn settle_preemptive(&mut self, id: CircId, built: bool) {
        let Some(mut look) = self.boot.preemptive.look else {
            return;
        };
        for slot in &mut look.slots {
            if let Slot::Building {
                circ,
                failures,
                delay,
            } = *slot
                && circ == id
            {
                *slot = if built {
                    Slot::Built
                } else {
                    self.preemptive_failed(failures, delay, None, look.deadline_ms)
                };
            }
        }
        self.boot.preemptive.look = Some(look);
        self.end_look_if_settled();
    }

    fn end_look_if_settled(&mut self) {
        let Some(look) = self.boot.preemptive.look else {
            return;
        };
        if !look.slots.iter().all(|slot| slot.settled()) {
            return;
        }
        let now_ms = self.now.mono_ms;
        let built = look.slots.contains(&Slot::Built);
        let failed = look.slots.contains(&Slot::Failed);
        let preemptive = &mut self.boot.preemptive;
        preemptive.look = None;
        preemptive.next_look_ms = if built || !failed {
            preemptive.backoff.reset();
            now_ms.saturating_add(PREEMPTIVE_INTERVAL_MS)
        } else {
            now_ms.saturating_add(u64::from(
                preemptive.backoff.next_ms_first_fixed(&mut self.rng),
            ))
        };
    }
}
