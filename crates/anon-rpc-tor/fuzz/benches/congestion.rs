use std::alloc::{GlobalAlloc, Layout, System};
use std::hint::black_box;
#[expect(
    clippy::disallowed_types,
    reason = "a global allocator keeps its counts in statics"
)]
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use anon_rpc_tor::congestion::CongestionControl;
use anon_rpc_tor::congestion::bucket::TokenBucket;
use anon_rpc_tor::congestion::params::{CircuitParams, NetParams, PathKind};
use anon_rpc_tor::congestion::rtt::Rtt;
use anon_rpc_tor::congestion::vegas::Signals;
use anon_rpc_tor::congestion::window::Cwnd;
use anon_rpc_tor::relay;
use anon_rpc_tor_cc_oracle::bench::{ArtiCc, ArtiRtt, FastClock, arti_params};
use anon_rpc_tor_cc_oracle::driver;
use tor_basic_utils::token_bucket::{TokenBucket as ArtiBucket, TokenBucketConfig};
use tor_cell::relaycell::msg::SendmeTag;

struct Counting;

#[expect(
    clippy::disallowed_types,
    reason = "a global allocator keeps its counts in statics"
)]
static ALLOCS: AtomicU64 = AtomicU64::new(0);
#[expect(
    clippy::disallowed_types,
    reason = "a global allocator keeps its counts in statics"
)]
static ALLOC_BYTES: AtomicU64 = AtomicU64::new(0);

#[expect(
    unsafe_code,
    reason = "a global allocator is an unsafe trait; each method forwards to System"
)]
// SAFETY: every method forwards its arguments unchanged to `System`, which upholds
// `GlobalAlloc`'s contract; the counters only add.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        ALLOCS.fetch_add(1, Ordering::Relaxed);
        ALLOC_BYTES.fetch_add(layout.size() as u64, Ordering::Relaxed);
        // SAFETY: the caller's contract for `alloc` is `System`'s.
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        // SAFETY: `ptr` came from `alloc` or `realloc` above, so from `System`.
        unsafe { System.dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        ALLOCS.fetch_add(1, Ordering::Relaxed);
        ALLOC_BYTES.fetch_add(new_size as u64, Ordering::Relaxed);
        // SAFETY: `ptr` came from `System`, and the caller's contract is `System`'s.
        unsafe { System.realloc(ptr, layout, new_size) }
    }
}

#[global_allocator]
static GLOBAL: Counting = Counting;

const SAMPLES: usize = 31;
const ROUNDS: u64 = 2_000;
const CELLS_PER_FIXED_ROUND: u64 = 100;
const SENDME_INC_CELLS: u64 = 31;
const PARAMS_VECTORS: &str = "../tests/vectors/congestion_params.txt";

const HUNDREDTHS: u128 = 100;

struct Measure {
    time_ns: u128,
    allocations: u128,
    bytes: u128,
}

#[expect(
    clippy::disallowed_methods,
    reason = "a benchmark reads the wall clock around each run"
)]
fn measure(ops: u64, mut run: impl FnMut()) -> Measure {
    let (allocations, bytes) = (
        ALLOCS.load(Ordering::Relaxed),
        ALLOC_BYTES.load(Ordering::Relaxed),
    );
    let start = Instant::now();
    run();
    let elapsed = start.elapsed();
    let ops = u128::from(ops);
    Measure {
        time_ns: elapsed.as_nanos() * HUNDREDTHS / ops,
        allocations: u128::from(ALLOCS.load(Ordering::Relaxed) - allocations) * HUNDREDTHS / ops,
        bytes: u128::from(ALLOC_BYTES.load(Ordering::Relaxed) - bytes) * HUNDREDTHS / ops,
    }
}

fn median(runs: &[Measure], field: fn(&Measure) -> u128) -> u128 {
    let mut values: Vec<u128> = runs.iter().map(field).collect();
    values.sort_unstable();
    values[values.len() / 2]
}

struct Fixed(u128);

impl std::fmt::Display for Fixed {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}.{:02}", self.0 / HUNDREDTHS, self.0 % HUNDREDTHS)
    }
}

fn compare(name: &str, unit: &str, ops: u64, mut ours: impl FnMut(), mut arti: impl FnMut()) {
    let mut ours_runs = Vec::new();
    let mut arti_runs = Vec::new();
    for sample in 0..SAMPLES {
        if sample % 2 == 0 {
            ours_runs.push(measure(ops, &mut ours));
            arti_runs.push(measure(ops, &mut arti));
        } else {
            arti_runs.push(measure(ops, &mut arti));
            ours_runs.push(measure(ops, &mut ours));
        }
    }
    let ours_ns = median(&ours_runs, |m| m.time_ns);
    let arti_ns = median(&arti_runs, |m| m.time_ns);
    println!(
        "{name:<28} ns/{unit}: ours {} arti {} (Arti/ours {})  allocs/{unit}: ours {} arti {}  bytes/{unit}: ours {} arti {}",
        Fixed(ours_ns),
        Fixed(arti_ns),
        Fixed(arti_ns * HUNDREDTHS / ours_ns.max(1)),
        Fixed(median(&ours_runs, |m| m.allocations)),
        Fixed(median(&arti_runs, |m| m.allocations)),
        Fixed(median(&ours_runs, |m| m.bytes)),
        Fixed(median(&arti_runs, |m| m.bytes)),
    );
}

fn consensus_pairs() -> Vec<(String, i32)> {
    let path = format!("{}/{PARAMS_VECTORS}", env!("CARGO_MANIFEST_DIR"));
    let text = std::fs::read_to_string(path).unwrap();
    let line = text.lines().rfind(|l| l.starts_with("line ")).unwrap();
    let (input, _) = line.split_once(" => ").unwrap();
    input
        .split_whitespace()
        .skip(1)
        .map(|kv| {
            let (k, v) = kv.split_once('=').unwrap();
            (k.to_owned(), v.parse().unwrap())
        })
        .collect()
}

fn tag(counter: u64) -> [u8; 20] {
    let mut tag = [0u8; 20];
    tag[..8].copy_from_slice(&counter.to_be_bytes());
    tag
}

fn bench_fixed_window(pairs: &[(&str, i32)], owned: &[(String, i32)]) {
    let mut pairs = pairs.to_vec();
    pairs.push(("cc_alg", 0));
    let mut owned = owned.to_vec();
    owned.push(("cc_alg".to_owned(), 0));
    let params = CircuitParams::new(&NetParams::from_pairs(&pairs).unwrap(), PathKind::Exit);
    let arti_params = driver::exit_params(&owned);
    let tags: Vec<[u8; 20]> = (0..CELLS_PER_FIXED_ROUND).map(tag).collect();
    let arti_tags: Vec<SendmeTag> = tags.iter().map(|t| SendmeTag::from(*t)).collect();
    let sendme = relay::sendme_v1(&tags[99]);
    let clock = FastClock::new();
    let ops = ROUNDS * CELLS_PER_FIXED_ROUND;
    compare(
        "fixed window send+SENDME",
        "cell",
        ops,
        || {
            let mut cc = CongestionControl::new(&params);
            for round in 0..ROUNDS {
                for (i, t) in tags.iter().enumerate() {
                    black_box(cc.data_sent(t, round * 100 + i as u64).unwrap());
                }
                cc.sendme_received(&sendme, Signals::default(), round * 100 + 99)
                    .unwrap();
            }
            black_box(cc.fixed().unwrap().send_cells());
        },
        || {
            let mut cc = ArtiCc::new(&arti_params.ccontrol, &clock);
            for round in 0..ROUNDS {
                for (i, t) in arti_tags.iter().enumerate() {
                    black_box(cc.data_sent(t, round * 100 + i as u64));
                }
                assert!(cc.sendme_received(arti_tags[99], false, round * 100 + 99));
            }
            black_box(cc.send_window());
        },
    );
    compare(
        "fixed window receive",
        "cell",
        ops,
        || {
            let mut cc = CongestionControl::new(&params);
            for _ in 0..ops {
                black_box(cc.data_received());
            }
        },
        || {
            let mut cc = ArtiCc::new(&arti_params.ccontrol, &clock);
            for _ in 0..ops {
                black_box(cc.data_received());
            }
        },
    );
}

fn rtt_us(round: u64) -> u64 {
    40_000 + (round * 7919) % 20_000
}

fn bench_vegas(pairs: &[(&str, i32)], owned: &[(String, i32)]) {
    let params = CircuitParams::new(&NetParams::from_pairs(pairs).unwrap(), PathKind::Exit);
    let arti_params = driver::exit_params(owned);
    assert!(params.congestion_control() && arti_params.is_enabled());
    let tags: Vec<[u8; 20]> = (0..SENDME_INC_CELLS).map(tag).collect();
    let arti_tags: Vec<SendmeTag> = tags.iter().map(|t| SendmeTag::from(*t)).collect();
    let last = tags.len() - 1;
    let sendme = relay::sendme_v1(&tags[last]);
    let clock = FastClock::new();
    let ops = ROUNDS * SENDME_INC_CELLS;
    compare(
        "Vegas send+SENDME",
        "cell",
        ops,
        || {
            let mut cc = CongestionControl::new(&params);
            let mut now_us = 0;
            for round in 0..ROUNDS {
                for t in &tags {
                    now_us += 100;
                    black_box(cc.can_send());
                    black_box(cc.data_sent(t, now_us).unwrap());
                }
                let signals = Signals {
                    channel_blocked: round % 64 == 0,
                    channel_outbound_cells: 0,
                };
                cc.sendme_received(&sendme, signals, now_us + rtt_us(round))
                    .unwrap();
                now_us += rtt_us(round);
            }
            black_box(cc.vegas().unwrap().0.cwnd().get());
        },
        || {
            let mut cc = ArtiCc::new(&arti_params.ccontrol, &clock);
            let mut now_us = 0;
            for round in 0..ROUNDS {
                for t in &arti_tags {
                    now_us += 100;
                    black_box(cc.can_send());
                    black_box(cc.data_sent(t, now_us));
                }
                assert!(cc.sendme_received(
                    arti_tags[last],
                    round % 64 == 0,
                    now_us + rtt_us(round)
                ));
                now_us += rtt_us(round);
            }
            black_box(cc.send_window());
        },
    );
    check_vegas_agrees(&params, &arti_params);
    bench_vegas_receive_and_rtt(&params, &arti_params);
}

fn check_vegas_agrees(params: &CircuitParams, arti_params: &driver::Params) {
    let tags: Vec<[u8; 20]> = (0..SENDME_INC_CELLS).map(tag).collect();
    let arti_tags: Vec<SendmeTag> = tags.iter().map(|t| SendmeTag::from(*t)).collect();
    let last = tags.len() - 1;
    let sendme = relay::sendme_v1(&tags[last]);
    let clock = FastClock::new();
    let check = |ours: &CongestionControl, arti: &ArtiCc| {
        assert_eq!(ours.vegas().unwrap().0.cwnd().get(), arti.send_window());
    };
    let mut ours = CongestionControl::new(params);
    let mut arti = ArtiCc::new(&arti_params.ccontrol, &clock);
    let mut now_us = 0;
    for round in 0..ROUNDS {
        for (t, a) in tags.iter().zip(&arti_tags) {
            now_us += 100;
            ours.data_sent(t, now_us).unwrap();
            arti.data_sent(a, now_us);
        }
        let blocked = round % 64 == 0;
        let signals = Signals {
            channel_blocked: blocked,
            channel_outbound_cells: 0,
        };
        ours.sendme_received(&sendme, signals, now_us + rtt_us(round))
            .unwrap();
        assert!(arti.sendme_received(arti_tags[last], blocked, now_us + rtt_us(round)));
        now_us += rtt_us(round);
        check(&ours, &arti);
    }
}

fn bench_vegas_receive_and_rtt(params: &CircuitParams, arti_params: &driver::Params) {
    let clock = FastClock::new();
    let ops = ROUNDS * SENDME_INC_CELLS;
    compare(
        "Vegas receive",
        "cell",
        ops,
        || {
            let mut cc = CongestionControl::new(params);
            for _ in 0..ops {
                black_box(cc.data_received());
            }
        },
        || {
            let mut cc = ArtiCc::new(&arti_params.ccontrol, &clock);
            for _ in 0..ops {
                black_box(cc.data_received());
            }
        },
    );
    let samples = ROUNDS * 16;
    compare(
        "RTT estimator sample",
        "sample",
        samples,
        || {
            let mut rtt = Rtt::new(params);
            let cwnd = Cwnd::new(params);
            let mut now_us = 0;
            for round in 0..samples {
                rtt.update(now_us, now_us + rtt_us(round), false, &cwnd);
                now_us += rtt_us(round);
                black_box(rtt.ewma_us());
            }
        },
        || {
            let mut rtt = ArtiRtt::new(&arti_params.ccontrol, &clock);
            let mut now_us = 0;
            for round in 0..samples {
                black_box(rtt.sample(now_us, now_us + rtt_us(round)));
                now_us += rtt_us(round);
            }
        },
    );
}

fn bench_params(pairs: &[(&str, i32)], owned: &[(String, i32)]) {
    let netstatus: tor_netdoc::doc::netstatus::NetParams = owned.iter().cloned().collect();
    let parses = 2_000;
    compare(
        "consensus params to circuit",
        "parse",
        parses,
        || {
            for _ in 0..parses {
                let net = NetParams::from_pairs(black_box(pairs)).unwrap();
                black_box(CircuitParams::new(&net, PathKind::Exit));
            }
        },
        || {
            for _ in 0..parses {
                black_box(arti_params(black_box(&netstatus)));
            }
        },
    );
}

fn bench_bucket() {
    let rate_bytes_per_s = 500_000;
    let clock = FastClock::new();
    let writes = ROUNDS * 64;
    compare(
        "token bucket admit",
        "write",
        writes,
        || {
            let mut bucket = TokenBucket::new(rate_bytes_per_s, rate_bytes_per_s, 0);
            let mut now_us = 0;
            for _ in 0..writes {
                now_us += 997;
                black_box(bucket.admit(now_us, 498));
            }
        },
        || {
            let config = TokenBucketConfig {
                rate: rate_bytes_per_s,
                bucket_max: rate_bytes_per_s,
            };
            let mut bucket = ArtiBucket::new(&config, clock.at(0));
            let mut now_us = 0;
            for _ in 0..writes {
                now_us += 997;
                bucket.refill(clock.at(now_us));
                let available = match bucket.claim(498) {
                    Ok(claim) => {
                        claim.commit();
                        0
                    }
                    Err(e) => e.available_tokens(),
                };
                if available > 0 {
                    bucket.claim(available).unwrap().commit();
                }
                let granted = if available == 0 { 498 } else { available };
                black_box(granted);
            }
        },
    );
}

fn main() {
    let owned = consensus_pairs();
    let pairs: Vec<(&str, i32)> = owned.iter().map(|(k, v)| (k.as_str(), *v)).collect();
    bench_fixed_window(&pairs, &owned);
    bench_vegas(&pairs, &owned);
    bench_params(&pairs, &owned);
    bench_bucket();
}
