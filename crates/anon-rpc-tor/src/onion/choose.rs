use alloc::collections::BTreeMap;
use alloc::vec::Vec;

use crate::dirclient::HeadError;
use crate::kind::Kind;
use crate::onion::desc::DescError;
use crate::onion::keys::KEY_LEN;
use crate::onion::rend::{AckStatus, RendError};
use crate::rng::Drbg;

pub const DESC_FETCH_ATTEMPTS: usize = 6;
pub const INTRO_REND_ATTEMPTS: usize = 6;
pub const HSDIR_REQUERY_INTERVAL_S: u64 = 900;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum RetryTime {
    Immediate,
    AfterWaiting,
    AfterMs(u64),
    AtMs(u64),
    Never,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ChooseError {
    NoUsableHsDirs,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FetchFailure {
    Timeout,
    Circuit(Kind),
    Stream(Kind),
    HttpStatus(u16),
    Head(HeadError),
    Descriptor(DescError),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AttemptFailure {
    UnusableIntro(RendError),
    RendezvousCircuitObtain(Kind, RetryTime),
    RendezvousEstablishTimeout,
    RendezvousEstablish(Kind),
    IntroductionCircuitObtain(Kind, RetryTime),
    IntroductionExchange(Kind),
    IntroductionFailed(AckStatus),
    IntroductionTimeout,
    RendezvousCompletionTimeout,
    RendezvousCompletionCircuitError(Kind),
    RendezvousCompletionHandshake,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Experience {
    Success { duration_ms: u64 },
    Failed { retry: RetryTime, duration_ms: u64 },
}

pub fn hsdir_attempts(
    hsdirs: &[[u8; KEY_LEN]],
    requery_at_s: &BTreeMap<[u8; KEY_LEN], u64>,
    now_s: u64,
) -> Result<Vec<[u8; KEY_LEN]>, ChooseError> {
    let usable: Vec<[u8; KEY_LEN]> = hsdirs
        .iter()
        .filter(|id| requery_at_s.get(*id).is_none_or(|&at_s| at_s <= now_s))
        .copied()
        .collect();
    if usable.is_empty() {
        return Err(ChooseError::NoUsableHsDirs);
    }
    Ok(usable
        .iter()
        .cycle()
        .take(DESC_FETCH_ATTEMPTS)
        .copied()
        .collect())
}

pub fn requery_at_s(now_s: u64) -> u64 {
    now_s.saturating_add(HSDIR_REQUERY_INTERVAL_S)
}

type IntroSortKey = (u8, Option<Experience>, u32);

pub fn intro_attempts(experiences: &[Option<Experience>], rng: &mut Drbg) -> Vec<usize> {
    let mut keyed: Vec<(IntroSortKey, usize)> = experiences
        .iter()
        .enumerate()
        .map(|(index, experience)| {
            let rank = match experience {
                Some(Experience::Success { .. }) => 0,
                None => 1,
                Some(Experience::Failed { .. }) => 2,
            };
            let sort_rand = u32::from_be_bytes(rng.array::<4>());
            ((rank, *experience, sort_rand), index)
        })
        .collect();
    crate::order::sort_by_key(&mut keyed, |&(key, index)| (key, index));
    keyed
        .iter()
        .map(|(_, index)| *index)
        .cycle()
        .take(INTRO_REND_ATTEMPTS)
        .collect()
}

pub fn should_refetch(failures: &[AttemptFailure]) -> bool {
    failures.contains(&AttemptFailure::IntroductionFailed(
        AckStatus::NotRecognized,
    ))
}

pub fn ack_retry_time(status: AckStatus) -> RetryTime {
    match status {
        AckStatus::Success | AckStatus::BadMessageFormat => RetryTime::Never,
        AckStatus::NotRecognized | AckStatus::CantRelay | AckStatus::Unknown(_) => {
            RetryTime::AfterWaiting
        }
    }
}

pub fn attempt_retry_time(failure: &AttemptFailure) -> RetryTime {
    match failure {
        AttemptFailure::UnusableIntro(_) | AttemptFailure::RendezvousCompletionHandshake => {
            RetryTime::Never
        }
        AttemptFailure::RendezvousCircuitObtain(_, retry)
        | AttemptFailure::IntroductionCircuitObtain(_, retry) => *retry,
        AttemptFailure::IntroductionFailed(status) => ack_retry_time(*status),
        AttemptFailure::RendezvousEstablishTimeout
        | AttemptFailure::RendezvousEstablish(_)
        | AttemptFailure::IntroductionExchange(_)
        | AttemptFailure::IntroductionTimeout
        | AttemptFailure::RendezvousCompletionTimeout
        | AttemptFailure::RendezvousCompletionCircuitError(_) => RetryTime::AfterWaiting,
    }
}

pub fn fetch_failures_kind(failures: &[FetchFailure]) -> Option<Kind> {
    failures
        .iter()
        .max_by_key(|failure| failure.rank())
        .map(|failure| failure.kind())
}

pub fn attempt_failures_kind(failures: &[AttemptFailure]) -> Option<Kind> {
    failures
        .iter()
        .max_by_key(|failure| failure.rank())
        .map(AttemptFailure::kind)
}
