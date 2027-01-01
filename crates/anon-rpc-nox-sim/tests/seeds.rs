use std::num::NonZeroUsize;

use anon_rpc_nox::sim::{CANARIES, Canary, arm};
use anon_rpc_nox_sim::run::run;

const SEEDS: std::ops::Range<u64> = 0..480;

const CAUGHT_BY: &[(&str, u64)] = &[
    ("directory-skips-profiles", 1),
    ("directory-one-provider-trusts-changes", 4),
    ("directory-accepts-stale", 6),
    ("directory-accepts-any-work", 9),
    ("tunnel-asks-by-copy", 0),
    ("tunnel-skips-offsets", 11),
    ("tunnel-uploads-again", 21),
    ("tunnel-ignores-reopen", 56),
    ("tunnel-copies-late", 113),
    ("tunnel-waits-out-a-lost-tail", 243),
    ("route-keeps-dead-gateway", 25),
    ("route-keeps-dead-mix", 36),
    ("client-ignores-seed", 77),
];

fn failing(seed: u64) -> Option<String> {
    run(seed).verdict.err()
}

fn on_every_core<T: Sync, R: Send>(items: &[T], map: impl Fn(&T) -> R + Sync) -> Vec<R> {
    let threads = std::thread::available_parallelism().map_or(1, NonZeroUsize::get);
    std::thread::scope(|scope| {
        let workers: Vec<_> = (0..threads)
            .map(|first| {
                let mine = items.iter().skip(first).step_by(threads);
                let map = &map;
                scope.spawn(move || mine.map(map).collect::<Vec<_>>())
            })
            .collect();
        workers
            .into_iter()
            .flat_map(|worker| worker.join().expect("no seed panics"))
            .collect()
    })
}

#[test]
fn every_seed_passes() {
    let seeds: Vec<u64> = SEEDS.collect();
    let failures: Vec<String> = on_every_core(&seeds, |&seed| {
        Some(format!("seed {seed}: {}", failing(seed)?))
    })
    .into_iter()
    .flatten()
    .collect();
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn a_seed_replays_to_the_same_digest() {
    arm(None);
    for seed in [3, 40, 77] {
        let first = run(seed);
        let second = run(seed);
        assert_eq!(first.digest, second.digest, "seed {seed}");
    }
}

fn missed(canary: &Canary) -> Option<String> {
    let known = CAUGHT_BY.iter().find(|(name, _)| *name == canary.name);
    let seeds = known.map(|(_, seed)| *seed).into_iter().chain(SEEDS);
    arm(Some(canary.name));
    let caught = seeds
        .into_iter()
        .find_map(|seed| Some((seed, failing(seed)?)));
    arm(None);
    let Some((seed, problem)) = caught else {
        return Some(format!("{}: {}", canary.name, canary.sentence));
    };
    println!("{}: seed {seed}: {problem}", canary.name);
    None
}

#[test]
fn every_canary_fails_a_seed() {
    let only = std::env::var("SIM_CANARY").ok();
    let wanted: Vec<_> = CANARIES
        .iter()
        .filter(|canary| only.as_deref().is_none_or(|name| name == canary.name))
        .collect();
    let missed: Vec<String> = on_every_core(&wanted, |canary| missed(canary))
        .into_iter()
        .flatten()
        .collect();
    assert!(
        missed.is_empty(),
        "no seed catches the canaries {missed:#?}"
    );
}
