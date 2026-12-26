use os_entropy::{EntropyError, MAX_ENTROPY_CALLS};

use crate::input::{Answer, Input, Poll};
use crate::system::{Outcome, limit, stream};

const EPERM: i32 = 1;
const EINTR: i32 = 4;
const EAGAIN: i32 = 11;
const ENOSYS: i32 = 38;

struct Phase {
    result: Result<(), EntropyError>,
    requests: Vec<usize>,
    written: usize,
}

pub fn expected(input: &Input) -> Outcome {
    let answers = |from: usize| {
        let script = input.script.get(from..).unwrap_or(&[]);
        script
            .iter()
            .copied()
            .chain(core::iter::repeat(Answer::Full))
    };
    if let Some(limit) = limit(input.platform) {
        return whole(input.length, limit, answers(0));
    }
    let first = counted(input.length, answers(0));
    let refused = matches!(first.result, Err(EntropyError::Failed(EPERM | ENOSYS)));
    if !refused {
        return outcome(input.length, first.result, 0, first.requests, false, 0);
    }
    if let Some(code) = input.random_error {
        let result = Err(EntropyError::Failed(code));
        return outcome(input.length, result, 0, first.requests, false, 0);
    }
    let (seeded, polls) = wait(input);
    if let Err(error) = seeded {
        return outcome(input.length, Err(error), 0, first.requests, false, polls);
    }
    if let Some(code) = input.open_error {
        let result = Err(EntropyError::Failed(code));
        return outcome(input.length, result, 0, first.requests, true, polls);
    }
    let second = counted(input.length, answers(first.requests.len()));
    let requests = [first.requests, second.requests].concat();
    outcome(
        input.length,
        second.result,
        first.written,
        requests,
        true,
        polls,
    )
}

fn wait(input: &Input) -> (Result<(), EntropyError>, usize) {
    let answers = input
        .polls
        .iter()
        .copied()
        .chain(core::iter::repeat(Poll::Seeded));
    for (made, answer) in answers.take(MAX_ENTROPY_CALLS).enumerate() {
        match answer {
            Poll::Seeded => return (Ok(()), made + 1),
            Poll::Empty | Poll::Error(EINTR | EAGAIN) => {}
            Poll::Error(code) => return (Err(EntropyError::Failed(code)), made + 1),
        }
    }
    (Err(EntropyError::Exhausted), MAX_ENTROPY_CALLS)
}

fn whole(length: usize, limit: usize, answers: impl Iterator<Item = Answer>) -> Outcome {
    let mut requests = vec![limit; length / limit];
    requests.extend(Some(length % limit).filter(|&rest| rest != 0));
    let failure =
        answers
            .take(requests.len())
            .enumerate()
            .find_map(|(call, answer)| match answer {
                Answer::Full => None,
                Answer::Short(_) | Answer::Over(_) => Some((call, 0)),
                Answer::Error(code) => Some((call, code)),
            });
    let result = match failure {
        Some((call, code)) => {
            requests.truncate(call + 1);
            Err(EntropyError::Failed(code))
        }
        None => Ok(()),
    };
    outcome(length, result, 0, requests, false, 0)
}

fn counted(length: usize, answers: impl Iterator<Item = Answer>) -> Phase {
    let mut missing = length;
    let mut requests = Vec::new();
    let mut failure = None;
    for answer in answers.take(MAX_ENTROPY_CALLS) {
        if missing == 0 || failure.is_some() {
            break;
        }
        requests.push(missing);
        match answer {
            Answer::Full => missing = 0,
            Answer::Short(count) => missing -= count.min(missing - 1),
            Answer::Over(_) => {
                missing = 0;
                failure = Some(0);
            }
            Answer::Error(EINTR) => {}
            Answer::Error(code) => failure = Some(code),
        }
    }
    let result = match failure {
        Some(code) => Err(EntropyError::Failed(code)),
        None if missing == 0 => Ok(()),
        None => Err(EntropyError::Exhausted),
    };
    Phase {
        result,
        requests,
        written: length - missing,
    }
}

fn outcome(
    length: usize,
    result: Result<(), EntropyError>,
    from: usize,
    requests: Vec<usize>,
    opened: bool,
    polls: usize,
) -> Outcome {
    Outcome {
        result,
        bytes: result
            .is_ok()
            .then(|| (from..from + length).map(stream).collect()),
        requests,
        opened,
        polls,
    }
}
