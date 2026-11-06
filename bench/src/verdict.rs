//! Every lane ends in one of these. A missing report is `BenchBroken`, never a
//! pass, and the process's exit code follows the worst verdict.

use serde_json::{Value, json};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Verdict {
    Pass,
    Fail,
    BenchBroken,
}

impl Verdict {
    pub fn name(self) -> &'static str {
        match self {
            Self::Pass => "pass",
            Self::Fail => "fail",
            Self::BenchBroken => "bench-broken",
        }
    }

    pub fn exit_code(self) -> i32 {
        match self {
            Self::Pass => 0,
            Self::Fail => 1,
            Self::BenchBroken => 2,
        }
    }
}

/// One cell of a lane: what ran, and how it came out.
#[derive(Clone, Debug)]
pub struct Outcome {
    pub lane: String,
    pub cell: String,
    pub verdict: Verdict,
    pub reason: String,
    pub wall_s: f64,
}

impl Outcome {
    pub fn to_json(&self) -> Value {
        json!({
            "lane": self.lane, "cell": self.cell, "verdict": self.verdict.name(),
            "reason": self.reason, "wall_s": self.wall_s,
        })
    }
}

/// The exit code of a run. A run with no outcomes reports nothing, which isn't a
/// pass.
pub fn exit_code(outcomes: &[Outcome]) -> i32 {
    outcomes
        .iter()
        .map(|o| o.verdict)
        .max()
        .unwrap_or(Verdict::BenchBroken)
        .exit_code()
}

/// The verdict table, one line per cell.
pub fn table(outcomes: &[Outcome]) -> String {
    let mut out = String::new();
    for o in outcomes {
        out.push_str(&format!(
            "{:<13} {:<12} {:<34} {:>7.1}s  {}\n",
            o.verdict.name(),
            o.lane,
            o.cell,
            o.wall_s,
            o.reason
        ));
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
