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
