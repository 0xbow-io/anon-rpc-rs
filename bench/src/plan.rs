use crate::stats::count_f64;

const CONFIDENCE_MISS_MAX: f64 = 0.05;

fn binomial_at_most(allowed: u64, n: u64, p: f64) -> f64 {
    let mut ln_term = count_f64(n) * (1.0 - p).ln();
    let mut sum = ln_term.exp();
    for k in 1..=allowed {
        ln_term += (count_f64(n - k + 1) / count_f64(k)).ln() + (p / (1.0 - p)).ln();
        sum += ln_term.exp();
    }
    sum
}

pub(crate) fn samples_for(target: f64, allowed: u64) -> u64 {
    let p = 1.0 - target;
    let mut n = allowed + 1;
    // Bound: the chance falls toward zero as n grows when p is above zero; main takes targets below one.
    while binomial_at_most(allowed, n, p) > CONFIDENCE_MISS_MAX {
        n += 1;
    }
    n
}

pub(crate) fn sign_test(wins: u64, losses: u64) -> f64 {
    let n = wins + losses;
    if n == 0 {
        return 1.0;
    }
    let extreme = wins.min(losses);
    (2.0 * binomial_at_most(extreme, n, 0.5)).min(1.0)
}

#[cfg(test)]
mod tests {
    use serde_json::Value;

    use super::{samples_for, sign_test};

    fn cases<'a>(vectors: &'a Value, key: &str) -> &'a [Value] {
        let cases = vectors[key].as_array().unwrap();
        assert!(!cases.is_empty(), "plan.json has no {key} cases");
        cases
    }

    #[test]
    fn plans_and_tests() {
        let vectors: Value = serde_json::from_str(include_str!("../vectors/plan.json")).unwrap();
        for case in cases(&vectors, "samples_for") {
            let target = case["target"].as_f64().unwrap();
            let samples = samples_for(target, case["allowed"].as_u64().unwrap());
            assert_eq!(Some(samples), case["samples"].as_u64(), "{}", case["name"]);
        }
        for case in cases(&vectors, "sign_test") {
            let p = sign_test(
                case["wins"].as_u64().unwrap(),
                case["losses"].as_u64().unwrap(),
            );
            let range = case["p_min"].as_f64().unwrap()..=case["p_max"].as_f64().unwrap();
            assert!(range.contains(&p), "{}: {p}", case["name"]);
        }
    }
}
