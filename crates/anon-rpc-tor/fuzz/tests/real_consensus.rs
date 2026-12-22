#[path = "../fuzz_targets/path_bytes.rs"]
mod bytes;
#[path = "../fuzz_targets/path_checks.rs"]
mod checks;
#[path = "../fuzz_targets/path_guard_run.rs"]
mod guard_run;
#[path = "../fuzz_targets/path_net.rs"]
mod net;

use std::collections::BTreeSet;

use anon_rpc_tor::rng::{Drbg, SEED_LEN};
use bytes::{ArtiRng, Bytes};
use dir_common::FIXTURES;
use tor_hscrypto::pk::HsBlindId;
use tor_linkspec::HasRelayIds as _;
use tor_rtcompat::ToplevelBlockOn as _;

const PATH_SEEDS: u64 = 48;
const GUARD_SEEDS: u64 = 16;
const HSDIR_SEEDS: u64 = 64;
const SYNTHETIC_SEEDS: u64 = 256;
const INPUT_LEN: usize = 512;
const START_DELAY_S: u64 = 600;

fn input(seed: u64, label: u8) -> Vec<u8> {
    let mut key = [0u8; SEED_LEN];
    key[..8].copy_from_slice(&seed.to_be_bytes());
    key[8] = label;
    let mut data = vec![0u8; INPUT_LEN];
    Drbg::new(&key).fill(&mut data);
    data
}

#[test]
fn paths_and_guards_agree_with_arti_on_the_real_consensus() {
    for fixture in &FIXTURES {
        let verified = fixture.verified();
        let netdir = fixture.netdir();
        let start_s = fixture.valid_after_s + START_DELAY_S;
        verified
            .with_directory(|dir| {
                let ctx = checks::Ctx::new(&netdir, dir);
                for (label, check) in (0u8..).zip(checks::CHECKS) {
                    for seed in 0..PATH_SEEDS {
                        check(&ctx, &mut Bytes(&input(seed, label)));
                    }
                }
                for seed in 0..GUARD_SEEDS {
                    let rt = guard_run::runtime(start_s);
                    let data = input(seed, 0xf0);
                    rt.clone()
                        .block_on(guard_run::run(rt, start_s, &netdir, dir, data, false));
                }
            })
            .unwrap_or_else(|error| panic!("{}: the client's directory: {error:?}", fixture.name));
    }
}

#[test]
fn hsdirs_agree_with_arti_on_the_real_consensus() {
    for fixture in &FIXTURES {
        hsdirs_agree(fixture);
    }
}

fn hsdirs_agree(fixture: &dir_common::Fixture) {
    let verified = fixture.verified();
    let netdir = fixture.netdir();
    let period = netdir.hs_time_period();
    for seed in 0..HSDIR_SEEDS {
        let data = input(seed, 0xf1);
        let mut blinded = [0u8; 32];
        blinded.copy_from_slice(&data[..32]);
        let ours = verified
            .hsdirs(&blinded)
            .expect("the real consensus has a ring");
        let mut rng = ArtiRng(Drbg::new(&[0u8; SEED_LEN]));
        let arti: BTreeSet<[u8; 32]> = netdir
            .hs_dirs_download(HsBlindId::from(blinded), period, &mut rng)
            .expect("the current period")
            .iter()
            .map(|relay| {
                let ed = relay.ed_identity().expect("ring relays have ed ids");
                <[u8; 32]>::try_from(ed.as_bytes()).expect("32 bytes")
            })
            .collect();
        let name = fixture.name;
        assert_eq!(
            ours.len(),
            arti.len(),
            "{name} seed {seed}: fetch sets differ in size"
        );
        assert_eq!(
            ours.into_iter().collect::<BTreeSet<_>>(),
            arti,
            "{name} seed {seed}"
        );
    }
}

const ENOUGH_SEEDS: u64 = 48;
const KEEP_PERMILLE_MIN: u64 = 500;
const PERMILLE: u64 = 1_000;

fn permille(data: &[u8], at: usize) -> u64 {
    KEEP_PERMILLE_MIN
        + u64::from(u16::from_le_bytes([data[at], data[at + 1]])) % (PERMILLE - KEEP_PERMILLE_MIN)
}

#[test]
fn enough_paths_agree_with_arti() {
    let mut verdicts = BTreeSet::new();
    for fixture in &FIXTURES {
        for seed in 0..ENOUGH_SEEDS {
            let data = input(seed, 0xf3);
            let (exits, others) = (permille(&data, 0), permille(&data, 2));
            let keep = |index: usize, text: &str| {
                let rate = if text.contains("\np accept") {
                    exits
                } else {
                    others
                };
                let byte = data[4 + index % (data.len() - 4)];
                let mixed = (index as u64)
                    .wrapping_mul(0x9e37_79b9)
                    .wrapping_add(u64::from(byte));
                mixed % PERMILLE < rate
            };
            #[expect(
                clippy::redundant_closure_for_method_calls,
                reason = "the method path is not general over the directory's lifetime"
            )]
            let ours = fixture
                .verified_with(keep)
                .with_directory(|dir| dir.has_enough_paths())
                .expect("the client's directory builds");
            let arti = fixture.partial(keep).have_enough_paths();
            let name = fixture.name;
            assert_eq!(
                ours, arti,
                "{name} seed {seed}: keep {exits} of exits, {others} of the rest, per mille"
            );
            verdicts.insert(ours);
        }
    }
    assert_eq!(verdicts.len(), 2, "the cases reach both verdicts");
}

#[test]
fn synthetic_path_inputs_agree_with_arti() {
    for seed in 0..SYNTHETIC_SEEDS {
        checks::run(&input(seed, 0xf2));
    }
}
