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
use dir_common::{VALID_AFTER_S, real_netdir, real_verified};
use tor_hscrypto::pk::HsBlindId;
use tor_linkspec::HasRelayIds as _;
use tor_rtcompat::ToplevelBlockOn as _;

const PATH_SEEDS: u64 = 48;
const GUARD_SEEDS: u64 = 16;
const HSDIR_SEEDS: u64 = 64;
const SYNTHETIC_SEEDS: u64 = 256;
const INPUT_LEN: usize = 512;
const START_S: u64 = VALID_AFTER_S + 600;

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
    let verified = real_verified();
    let netdir = real_netdir();
    verified
        .with_directory(|dir| {
            let ctx = checks::Ctx::new(&netdir, dir);
            for (label, check) in (0u8..).zip(checks::CHECKS) {
                for seed in 0..PATH_SEEDS {
                    check(&ctx, &mut Bytes(&input(seed, label)));
                }
            }
            for seed in 0..GUARD_SEEDS {
                let rt = guard_run::runtime(START_S);
                let data = input(seed, 0xf0);
                rt.clone()
                    .block_on(guard_run::run(rt, START_S, &netdir, dir, data, false));
            }
        })
        .expect("the client's directory builds");
}

#[test]
fn hsdirs_agree_with_arti_on_the_real_consensus() {
    let verified = real_verified();
    let netdir = real_netdir();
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
        assert_eq!(
            ours.len(),
            arti.len(),
            "seed {seed}: fetch sets differ in size"
        );
        assert_eq!(
            ours.into_iter().collect::<BTreeSet<_>>(),
            arti,
            "seed {seed}"
        );
    }
}

#[test]
fn synthetic_path_inputs_agree_with_arti() {
    for seed in 0..SYNTHETIC_SEEDS {
        checks::run(&input(seed, 0xf2));
    }
}
