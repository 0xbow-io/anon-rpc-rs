mod handshakes;
mod harness;
mod onion;
mod relay;

use harness::{Budget, SplitMix, THRESHOLD, Tally};
use relay::{Cgo, Hs, Tor1, Vary};

const DEFAULT_SAMPLES: usize = 5_000_000;
const DEFAULT_SEED: u64 = 0x746f_7231_6475_6465;
const HANDSHAKE_REPS: usize = 1;
const RELAY_REPS: usize = 16;
const DIGEST_REPS: usize = 64;

type Check = fn(&mut Tally, &mut SplitMix, Budget, &str);

const CHECKS: &[(&str, usize, Check)] = &[
    ("ntor-secret", HANDSHAKE_REPS, handshakes::ntor_secret),
    ("ntor-auth", HANDSHAKE_REPS, handshakes::ntor_auth),
    ("ntor3-secret", HANDSHAKE_REPS, handshakes::ntor3_secret),
    ("ntor3-auth", HANDSHAKE_REPS, handshakes::ntor3_auth),
    ("fast-secret", HANDSHAKE_REPS, handshakes::fast_secret),
    ("fast-auth", HANDSHAKE_REPS, handshakes::fast_auth),
    ("tor1-send-keys", RELAY_REPS, |t, r, n, c| {
        relay::originate_pair::<Tor1>(t, r, n, c, Vary::Keys);
    }),
    ("tor1-send-plaintext", RELAY_REPS, |t, r, n, c| {
        relay::originate_pair::<Tor1>(t, r, n, c, Vary::Plaintext);
    }),
    ("tor1-receive-keys", RELAY_REPS, |t, r, n, c| {
        relay::receive_pair::<Tor1>(t, r, n, c, Vary::Keys);
    }),
    ("tor1-receive-plaintext", RELAY_REPS, |t, r, n, c| {
        relay::receive_pair::<Tor1>(t, r, n, c, Vary::Plaintext);
    }),
    (
        "tor1-receive-digest",
        DIGEST_REPS,
        relay::digest_pair::<Tor1>,
    ),
    ("cgo-send-keys", RELAY_REPS, |t, r, n, c| {
        relay::originate_pair::<Cgo>(t, r, n, c, Vary::Keys);
    }),
    ("cgo-send-plaintext", RELAY_REPS, |t, r, n, c| {
        relay::originate_pair::<Cgo>(t, r, n, c, Vary::Plaintext);
    }),
    ("cgo-receive-keys", RELAY_REPS, |t, r, n, c| {
        relay::receive_pair::<Cgo>(t, r, n, c, Vary::Keys);
    }),
    ("cgo-receive-plaintext", RELAY_REPS, |t, r, n, c| {
        relay::receive_pair::<Cgo>(t, r, n, c, Vary::Plaintext);
    }),
    (
        "cgo-receive-tampered",
        DIGEST_REPS,
        relay::digest_pair::<Cgo>,
    ),
    ("hs-introduce", HANDSHAKE_REPS, onion::introduce),
    ("hs-ntor-secret", HANDSHAKE_REPS, onion::hs_ntor_secret),
    ("hs-ntor-auth", HANDSHAKE_REPS, onion::hs_ntor_auth),
    ("hs-blind", HANDSHAKE_REPS, onion::blinding),
    ("hs-hop-send-keys", RELAY_REPS, |t, r, n, c| {
        relay::originate_pair::<Hs>(t, r, n, c, Vary::Keys);
    }),
    ("hs-hop-receive-keys", RELAY_REPS, |t, r, n, c| {
        relay::receive_pair::<Hs>(t, r, n, c, Vary::Keys);
    }),
    ("hs-hop-receive-plaintext", RELAY_REPS, |t, r, n, c| {
        relay::receive_pair::<Hs>(t, r, n, c, Vary::Plaintext);
    }),
    (
        "hs-hop-receive-digest",
        DIGEST_REPS,
        relay::digest_pair::<Hs>,
    ),
];

fn fnv1a(text: &str) -> u64 {
    text.bytes().fold(0xcbf2_9ce4_8422_2325, |hash, byte| {
        (hash ^ u64::from(byte)).wrapping_mul(0x0100_0000_01b3)
    })
}

fn main() {
    let mut args = std::env::args().skip(1);
    let samples: usize = args
        .next()
        .and_then(|a| a.parse().ok())
        .unwrap_or(DEFAULT_SAMPLES);
    let filter = args.next().unwrap_or_default();
    let seed: u64 = args
        .next()
        .and_then(|a| a.parse().ok())
        .unwrap_or(DEFAULT_SEED);
    println!(
        "{samples} samples per measurement, seed {seed}, threshold |t| > {THRESHOLD}, load {}",
        harness::load_average()
    );
    let mut tally = Tally::new();
    for (name, reps, check) in CHECKS {
        if name.contains(filter.as_str()) {
            let budget = Budget {
                samples,
                reps: *reps,
            };
            let mut rng = SplitMix(seed ^ fnv1a(name));
            let _dit = ecc_field::dit::Guard::set();
            check(&mut tally, &mut rng, budget, name);
        }
    }
    println!();
    for row in &tally.rows {
        println!("{row}");
    }
    if !tally.leaks.is_empty() {
        println!("timing differs between the classes of: {:?}", tally.leaks);
        std::process::exit(1);
    }
    if !tally.undetected.is_empty() {
        println!(
            "the planted leak was not flagged, so these runs cannot vouch for the real code: {:?}",
            tally.undetected
        );
        std::process::exit(2);
    }
}
