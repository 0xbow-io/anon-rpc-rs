use anon_rpc_nox::sim::{CANARIES, arm};
use anon_rpc_nox_sim::run::run;

const SEEDS: std::ops::Range<u64> = 0..440;
const LANES: u64 = 4;

fn failing(seed: u64) -> Option<String> {
    run(seed).verdict.err()
}

#[test]
fn every_seed_passes() {
    let failures: Vec<String> = std::thread::scope(|scope| {
        let lanes: Vec<_> = (0..LANES)
            .map(|lane| {
                scope.spawn(move || {
                    arm(None);
                    SEEDS
                        .filter(|seed| seed % LANES == lane)
                        .filter_map(|seed| Some(format!("seed {seed}: {}", failing(seed)?)))
                        .collect::<Vec<_>>()
                })
            })
            .collect();
        lanes
            .into_iter()
            .flat_map(|lane| {
                lane.join()
                    .unwrap_or_else(|_| vec![String::from("a lane panicked")])
            })
            .collect()
    });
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

#[test]
fn every_canary_fails_a_seed() {
    let only = std::env::var("SIM_CANARY").ok();
    let wanted: Vec<_> = CANARIES
        .iter()
        .filter(|canary| only.as_deref().is_none_or(|name| name == canary.name))
        .collect();
    let missed: Vec<String> = std::thread::scope(|scope| {
        let lanes: Vec<_> = (0..LANES)
            .map(|lane| {
                let wanted = &wanted;
                scope.spawn(move || {
                    let mine = wanted.iter().skip(usize::try_from(lane).unwrap_or(0));
                    let mine = mine.step_by(usize::try_from(LANES).unwrap_or(1));
                    mine.filter_map(|canary| {
                        arm(Some(canary.name));
                        let caught = SEEDS
                            .clone()
                            .find_map(|seed| failing(seed).map(|problem| (seed, problem)));
                        arm(None);
                        match caught {
                            Some((seed, problem)) => {
                                println!("{}: seed {seed}: {problem}", canary.name);
                                None
                            }
                            None => Some(format!("{}: {}", canary.name, canary.sentence)),
                        }
                    })
                    .collect::<Vec<_>>()
                })
            })
            .collect();
        lanes
            .into_iter()
            .flat_map(|lane| {
                lane.join()
                    .unwrap_or_else(|_| vec![String::from("a lane panicked")])
            })
            .collect()
    });
    assert!(
        missed.is_empty(),
        "no seed catches the canaries {missed:#?}"
    );
}
