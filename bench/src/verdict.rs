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
    use serde_json::Value;

    use super::{Outcome, Verdict, exit_code};

    fn named(name: &str) -> Verdict {
        [Verdict::Pass, Verdict::Fail, Verdict::BenchBroken]
            .into_iter()
            .find(|verdict| verdict.name() == name)
            .unwrap()
    }

    fn outcome(verdict: &Value) -> Outcome {
        Outcome {
            lane: "l".into(),
            cell: "c".into(),
            verdict: named(verdict.as_str().unwrap()),
            reason: String::new(),
            wall_s: 0.0,
        }
    }

    #[test]
    fn exit_codes() {
        let vectors: Value = serde_json::from_str(include_str!("../vectors/verdict.json")).unwrap();
        let cases = vectors["exit_code"].as_array().unwrap();
        assert!(!cases.is_empty(), "verdict.json has no exit_code cases");
        for case in cases {
            let verdicts = case["verdicts"].as_array().unwrap();
            let outcomes: Vec<Outcome> = verdicts.iter().map(outcome).collect();
            let code = i64::from(exit_code(&outcomes));
            assert_eq!(Some(code), case["exit_code"].as_i64(), "{}", case["name"]);
        }
    }
}
