#![no_main]

#[path = "path_bytes.rs"]
#[expect(dead_code, reason = "this target reads bytes and draws nothing")]
mod bytes;
#[path = "path_cbt_oracle.rs"]
mod oracle;

use std::time::Duration;

use anon_rpc_tor::path::cbt::{Action, Cbt};
use anon_rpc_tor::path::params::NetParams;
use bytes::Bytes;
use libfuzzer_sys::fuzz_target;
use oracle::Oracle;

const CBT_KEYS: [&str; 9] = [
    "cbtdisabled",
    "cbtnummodes",
    "cbtrecentcount",
    "cbtmaxtimeouts",
    "cbtmincircs",
    "cbtquantile",
    "cbtclosequantile",
    "cbtmintimeout",
    "cbtinitialtimeout",
];

const DELAY_MAX_MS: u32 = 4_000_000;

fuzz_target!(|data: &[u8]| {
    let mut b = Bytes(data);
    let mut ours = Cbt::default();
    let mut theirs = Oracle::new(&NetParams::default().cbt);
    for _ in 0..64 {
        if b.0.is_empty() {
            break;
        }
        if !step(&mut b, &mut ours, &mut theirs) {
            return;
        }
    }
});

fn delay(b: &mut Bytes<'_>, state: &mut u32) -> u32 {
    *state = state.wrapping_mul(1_103_515_245).wrapping_add(12_345);
    let shape = b.u8();
    match shape % 4 {
        0 => *state % 64,
        1 => 200 + *state % 3_000,
        2 => (*state >> 4) % DELAY_MAX_MS,
        _ => 1_000 + (*state % 50) * 10,
    }
}

fn step(b: &mut Bytes<'_>, ours: &mut Cbt, theirs: &mut Oracle) -> bool {
    match b.u8() % 5 {
        0 => {
            let count = b.u8();
            let mut state = b.u32();
            for _ in 0..count {
                let hop = b.u8() % 4;
                let is_last = hop == 2 || b.u8().is_multiple_of(8);
                let delay_ms = delay(b, &mut state);
                ours.note_hop_completed(hop, u64::from(delay_ms), is_last);
                theirs.note_hop_completed(hop, Duration::from_millis(u64::from(delay_ms)), is_last);
            }
            true
        }
        1 => {
            let hop = b.u8() % 4;
            let delay_ms = u64::from(b.u32() % DELAY_MAX_MS);
            let since = b.bool().then(|| u64::from(b.u32() % DELAY_MAX_MS));
            ours.note_circ_timeout(hop, delay_ms, since);
            theirs.note_circ_timeout(
                hop,
                Duration::from_millis(delay_ms),
                since.map(Duration::from_millis),
            )
        }
        2 => {
            let mut pairs = Vec::new();
            for key in CBT_KEYS {
                if b.bool() {
                    pairs.push((
                        key,
                        i32::from(b.u16().cast_signed()) * i32::from(b.u8() % 4),
                    ));
                }
            }
            let params = NetParams::from_pairs(&pairs).expect("few pairs");
            ours.update_params(&params.cbt);
            theirs.update_params(&params.cbt);
            true
        }
        3 => compare(b, ours, theirs),
        _ => {
            assert_eq!(ours.learning(), theirs.learning());
            true
        }
    }
}

fn action(b: &mut Bytes<'_>) -> Action {
    let (x, y) = (b.u8(), b.u8());
    match b.u8() % 4 {
        0 => Action::BuildCircuit { length: x },
        1 => Action::ExtendCircuit {
            initial: x,
            last: y,
        },
        2 => Action::RoundTrip { length: x },
        _ => Action::OneWay { length: x },
    }
}

fn compare(b: &mut Bytes<'_>, ours: &mut Cbt, theirs: &mut Oracle) -> bool {
    let action = action(b);
    let Some((close, abandon)) = theirs.timeouts(action.timeout_scale()) else {
        return false;
    };
    let got = ours.timeouts(action);
    agree(got.close_ms, close);
    agree(got.abandon_ms, abandon);
    true
}

fn agree(ours_ms: u64, arti: Duration) {
    let arti_ms = u64::try_from(arti.as_millis()).unwrap_or(u64::MAX);
    if ours_ms == arti_ms {
        return;
    }
    let value = arti.as_secs_f64() * 1000.0;
    let distance = (value - value.round()).abs();
    let near_boundary = distance <= 1e-6 * value.max(1.0);
    let diff = ours_ms.abs_diff(arti_ms);
    assert!(
        (near_boundary && diff <= 1) || diff <= arti_ms / 100_000_000_000,
        "fixed-point timeout {ours_ms} ms against Arti's {arti:?}: only float noise at a whole-millisecond boundary may differ"
    );
}
