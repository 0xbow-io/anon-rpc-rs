//! Sampling plans, fixed before the first sample.

/// The probability of at most `allowed` failures in `n` samples at failure rate
/// `p`.
pub fn at_most(allowed: u64, n: u64, p: f64) -> f64 {
    // In logs, since the first term underflows past about 1,000 samples at 0.5.
    let mut ln_term = n as f64 * (1.0 - p).ln();
    let mut sum = ln_term.exp();
    for k in 1..=allowed {
        ln_term += ((n - k + 1) as f64 / k as f64).ln() + (p / (1.0 - p)).ln();
        sum += ln_term.exp();
    }
    sum
}

/// The smallest sample count that proves `target` at 95% confidence with
/// `allowed` failures.
pub fn samples_for(target: f64, allowed: u64) -> u64 {
    let p = 1.0 - target;
    let mut n = allowed + 1;
    while at_most(allowed, n, p) > 0.05 {
        n += 1;
    }
    n
}

/// Two-sided sign test on paired differences: the chance of a split at least
/// this lopsided if neither arm is better.
pub fn sign_test(wins: u64, losses: u64) -> f64 {
    let n = wins + losses;
    if n == 0 {
        return 1.0;
    }
    let extreme = wins.min(losses);
    (2.0 * at_most(extreme, n, 0.5)).min(1.0)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn matches_the_counts_in_the_report() {
        assert_eq!(samples_for(0.99, 0), 299);
        assert_eq!(samples_for(0.95, 0), 59);
        assert_eq!(samples_for(0.99, 1), 473);
        assert_eq!(samples_for(0.95, 1), 93);
        assert_eq!(samples_for(0.99, 2), 628);
        assert_eq!(samples_for(0.95, 2), 124);
    }

    #[test]
    fn sign_test_values() {
        assert!((sign_test(8, 0) - 2.0 / 256.0).abs() < 1e-9);
        assert_eq!(sign_test(4, 4), 1.0);
        assert_eq!(sign_test(0, 0), 1.0);
    }

    #[test]
    fn a_large_even_split_stays_insignificant() {
        assert!(sign_test(551, 549) > 0.9);
    }
}
