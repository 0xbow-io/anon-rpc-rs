use os_entropy::{EntropyError, MAX_ENTROPY_CALLS};

use crate::harness::Counts;
use crate::input::{Answer, Input};
use crate::system::{Outcome, limit, run};

const EINTR: i32 = 4;
const REFUSALS: [i32; 2] = [1, 38];

pub fn run_all(input: &Input, expected: &Outcome, counts: &mut Counts) {
    let first = input.script.first().copied().unwrap_or(Answer::Full);
    let asks = input.length > 0;
    if let Some(limit) = limit(input.platform) {
        let armed = asks && first != Answer::Full;
        counts.canary(0, armed, || failure_ignored(input, limit), expected);
        counts.canary(1, input.length > limit, || no_chunks(input), expected);
        return;
    }
    let short = matches!(first, Answer::Short(_));
    counts.canary(2, asks && short, || one_call(input), expected);
    let over = matches!(first, Answer::Over(_));
    counts.canary(3, asks && over, || count_clamped(input), expected);
    let interrupted = first == Answer::Error(EINTR);
    counts.canary(
        4,
        asks && interrupted,
        || interruption_fails(input),
        expected,
    );
    let refused = matches!(first, Answer::Error(code) if REFUSALS.contains(&code));
    let falls_back = asks && refused && input.random_error.is_none();
    counts.canary(5, falls_back, || no_fallback(input), expected);
    let starved = !expected.opened && expected.result == Err(EntropyError::Exhausted);
    counts.canary(6, starved, || one_call_too_many(input), expected);
    let unseeded = !expected.opened && expected.polls > 0;
    counts.canary(7, unseeded, || unseeded_read(input), expected);
}

fn failure_ignored(input: &Input, limit: usize) -> Outcome {
    run(input, |bytes, system| {
        for chunk in bytes.chunks_mut(limit) {
            let _ = system.borrow_mut().whole(chunk);
        }
        Ok(())
    })
}

fn no_chunks(input: &Input) -> Outcome {
    run(input, |bytes, system| {
        let filled = system.borrow_mut().whole(bytes);
        filled.map_err(EntropyError::Failed)
    })
}

fn one_call(input: &Input) -> Outcome {
    run(input, |bytes, system| {
        let answered = system.borrow_mut().counted(bytes);
        answered.map(|_| ()).map_err(EntropyError::Failed)
    })
}

fn loose(input: &Input, calls: usize, stop: impl Fn(i32) -> bool) -> Outcome {
    run(input, |bytes, system| {
        let mut at = 0;
        for _ in 0..calls {
            if at == bytes.len() {
                return Ok(());
            }
            match system.borrow_mut().counted(&mut bytes[at..]) {
                Ok(count) => at = bytes.len().min(at + count),
                Err(code) if stop(code) => return Err(EntropyError::Failed(code)),
                Err(_) => {}
            }
        }
        if at == bytes.len() {
            Ok(())
        } else {
            Err(EntropyError::Exhausted)
        }
    })
}

fn count_clamped(input: &Input) -> Outcome {
    loose(input, MAX_ENTROPY_CALLS, |code| code != EINTR)
}

fn interruption_fails(input: &Input) -> Outcome {
    loose(input, MAX_ENTROPY_CALLS, |_| true)
}

fn no_fallback(input: &Input) -> Outcome {
    loose(input, MAX_ENTROPY_CALLS, |code| code != EINTR)
}

fn one_call_too_many(input: &Input) -> Outcome {
    loose(input, MAX_ENTROPY_CALLS + 1, |code| code != EINTR)
}

fn unseeded_read(input: &Input) -> Outcome {
    run(input, |bytes, system| {
        let first = loose_fill(bytes, system, MAX_ENTROPY_CALLS);
        match first {
            Err(EntropyError::Failed(code)) if REFUSALS.contains(&code) => {
                system.borrow_mut().open().map_err(EntropyError::Failed)?;
                loose_fill(bytes, system, MAX_ENTROPY_CALLS)
            }
            filled => filled,
        }
    })
}

fn loose_fill(
    bytes: &mut [u8],
    system: &core::cell::RefCell<crate::system::System<'_>>,
    calls: usize,
) -> Result<(), EntropyError> {
    let mut at = 0;
    for _ in 0..calls {
        if at == bytes.len() {
            return Ok(());
        }
        match system.borrow_mut().counted(&mut bytes[at..]) {
            Ok(count) if at + count <= bytes.len() => at += count,
            Ok(_) => return Err(EntropyError::Failed(0)),
            Err(EINTR) => {}
            Err(code) => return Err(EntropyError::Failed(code)),
        }
    }
    if at == bytes.len() {
        Ok(())
    } else {
        Err(EntropyError::Exhausted)
    }
}
