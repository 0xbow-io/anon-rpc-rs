#![expect(
    clippy::disallowed_types,
    clippy::disallowed_methods,
    reason = "the bench counts allocations in a global allocator and reads the wall clock"
)]

use std::alloc::{GlobalAlloc, Layout, System};
use std::hint::black_box;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use anon_rpc_nox::rng::Drbg;
use anon_rpc_nox::sphinx::node::peel;
use anon_rpc_nox::sphinx::{build_forward, Hop, PAYLOAD_MAX};
use nox_crypto::sphinx::{build_multi_hop_packet_with_rng, PathHop, SphinxHeader};
use rand::rngs::StdRng;
use rand::SeedableRng;
use x25519_dalek::{PublicKey, StaticSecret};

struct Counting;

static LIVE: AtomicUsize = AtomicUsize::new(0);
static PEAK: AtomicUsize = AtomicUsize::new(0);

unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let live = LIVE.fetch_add(layout.size(), Ordering::Relaxed) + layout.size();
        PEAK.fetch_max(live, Ordering::Relaxed);
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        LIVE.fetch_sub(layout.size(), Ordering::Relaxed);
        unsafe { System.dealloc(ptr, layout) }
    }
}

#[global_allocator]
static ALLOCATOR: Counting = Counting;

const SECRETS: [[u8; 32]; 3] = [[7; 32], [9; 32], [11; 32]];
const ADDRESSES: [&str; 3] = [
    "https://nox-1.hisoka.io",
    "https://nox-4.hisoka.io",
    "https://nox-7.hisoka.io",
];
const ROUNDS: usize = 7;
const CALLS: usize = 300;

fn peak_of<T>(work: impl FnOnce() -> T) -> (T, usize) {
    let base = LIVE.load(Ordering::Relaxed);
    PEAK.store(base, Ordering::Relaxed);
    let value = work();
    (value, PEAK.load(Ordering::Relaxed) - base)
}

fn median_ns(mut work: impl FnMut()) -> u64 {
    let mut rounds = Vec::new();
    for _ in 0..ROUNDS {
        let started = Instant::now();
        for _ in 0..CALLS {
            work();
        }
        rounds.push(started.elapsed().as_nanos() as u64 / CALLS as u64);
    }
    rounds.sort_unstable();
    rounds[ROUNDS / 2]
}

fn main() {
    let publics: Vec<[u8; 32]> = SECRETS
        .iter()
        .map(|s| PublicKey::from(&StaticSecret::from(*s)).to_bytes())
        .collect();
    let hops: Vec<Hop<'_>> = publics
        .iter()
        .zip(ADDRESSES)
        .map(|(key, address)| Hop {
            key,
            address: address.as_bytes(),
        })
        .collect();
    let route: Vec<PathHop> = publics
        .iter()
        .zip(ADDRESSES)
        .map(|(key, address)| PathHop {
            public_key: PublicKey::from(*key),
            address: address.to_owned(),
        })
        .collect();
    let payload = vec![0x42; PAYLOAD_MAX];
    let mut drbg = Drbg::new(&[1; 64]);
    let mut rng = StdRng::seed_from_u64(1);
    let ours_packet = build_forward(&hops, &payload, 1, &mut drbg).unwrap();
    let theirs_packet = build_multi_hop_packet_with_rng(&route, &payload, 1, &mut rng).unwrap();
    let secret = StaticSecret::from(SECRETS[0]);

    let (_, ours_build_peak) = peak_of(|| build_forward(&hops, &payload, 1, &mut drbg).unwrap());
    let (_, theirs_build_peak) =
        peak_of(|| build_multi_hop_packet_with_rng(&route, &payload, 1, &mut rng).unwrap());
    let mut scratch = ours_packet.clone();
    let (_, ours_peel_peak) = peak_of(|| {
        scratch.copy_from_slice(&ours_packet);
        peel(&SECRETS[0], &mut scratch).unwrap()
    });
    let (_, theirs_peel_peak) = peak_of(|| {
        let (header, body) = SphinxHeader::from_bytes(&theirs_packet).unwrap();
        header.process(&secret, body.to_vec()).unwrap()
    });

    let ours_build = median_ns(|| {
        black_box(build_forward(&hops, &payload, 1, &mut drbg).unwrap());
    });
    let theirs_build = median_ns(|| {
        black_box(build_multi_hop_packet_with_rng(&route, &payload, 1, &mut rng).unwrap());
    });
    let ours_peel = median_ns(|| {
        scratch.copy_from_slice(&ours_packet);
        black_box(peel(&SECRETS[0], &mut scratch).unwrap());
    });
    let theirs_peel = median_ns(|| {
        let (header, body) = SphinxHeader::from_bytes(&theirs_packet).unwrap();
        black_box(header.process(&secret, body.to_vec()).unwrap());
    });
    println!("row\tours_ns\tnox_crypto_ns\tours_peak_bytes\tnox_crypto_peak_bytes");
    println!("build 3 hops, {PAYLOAD_MAX} B\t{ours_build}\t{theirs_build}\t{ours_build_peak}\t{theirs_build_peak}");
    println!("peel one hop\t{ours_peel}\t{theirs_peel}\t{ours_peel_peak}\t{theirs_peel_peak}");
}
