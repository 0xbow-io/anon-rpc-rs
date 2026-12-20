use serde_json::{Value, json};
use std::fmt::Write as _;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Verdict {
    Pass,
    Fail,
    BenchBroken,
}

impl Verdict {
    pub(crate) fn name(self) -> &'static str {
        match self {
            Self::Pass => "pass",
            Self::Fail => "fail",
            Self::BenchBroken => "bench-broken",
        }
    }

    pub(crate) fn exit_code(self) -> i32 {
        match self {
            Self::Pass => 0,
            Self::Fail => 1,
            Self::BenchBroken => 2,
        }
    }
}

const VERDICT_WITHOUT_OUTCOMES: Verdict = Verdict::BenchBroken;

#[derive(Clone, Debug)]
pub(crate) struct Outcome {
    pub(crate) lane: String,
    pub(crate) cell: String,
    pub(crate) verdict: Verdict,
    pub(crate) reason: String,
    pub(crate) wall_s: f64,
}

impl Outcome {
    pub(crate) fn to_json(&self) -> Value {
        json!({
            "lane": self.lane, "cell": self.cell, "verdict": self.verdict.name(),
            "reason": self.reason, "wall_s": self.wall_s,
        })
    }
}

pub(crate) fn exit_code(outcomes: &[Outcome]) -> i32 {
    outcomes
        .iter()
        .map(|o| o.verdict)
        .max()
        .unwrap_or(VERDICT_WITHOUT_OUTCOMES)
        .exit_code()
}

pub(crate) fn table(outcomes: &[Outcome]) -> String {
    let mut out = String::new();
    for o in outcomes {
        let _ = writeln!(
            out,
            "{:<13} {:<12} {:<34} {:>7.1}s  {}",
            o.verdict.name(),
            o.lane,
            o.cell,
            o.wall_s,
            o.reason
        );
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn outcome(verdict: Verdict) -> Outcome {
        Outcome {
            lane: "l".into(),
            cell: "c".into(),
            verdict,
            reason: String::new(),
            wall_s: 0.0,
        }
    }

    #[test]
    fn exit_code_follows_the_worst_verdict() {
        assert_eq!(exit_code(&[outcome(Verdict::Pass)]), 0);
        assert_eq!(
            exit_code(&[outcome(Verdict::Pass), outcome(Verdict::Fail)]),
            1
        );
        assert_eq!(
            exit_code(&[
                outcome(Verdict::Fail),
                outcome(Verdict::BenchBroken),
                outcome(Verdict::Pass)
            ]),
            2
        );
    }

    #[test]
    fn no_outcomes_is_not_a_pass() {
        assert_eq!(exit_code(&[]), 2);
    }
}
