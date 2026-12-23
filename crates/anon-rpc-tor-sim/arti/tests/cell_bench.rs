use anon_rpc_tor::circuit::Ntor3Request;
use anon_rpc_tor_sim::world::{self, Fault, Kind, Plan, Timing};
use anon_rpc_tor_sim_arti::arti;

const ROUNDS: usize = 15;
const BULK_CELLS: usize = 400;
const CELL_DATA_LEN: usize = 498;
const STREAMS_MANY: usize = 16;

fn plan(streams: usize, echo_lens: Vec<usize>) -> Plan {
    Plan {
        kinds: vec![Kind::Ntor3, Kind::Ntor3, Kind::Ntor3],
        requests: vec![Ntor3Request::Plain; 3],
        streams,
        fault: Fault::None,
        echo_lens,
    }
}

fn median(mut values: Vec<u128>) -> u128 {
    values.sort_unstable();
    values[values.len() / 2]
}

fn client_ns(plan: &Plan, arti_side: bool) -> u128 {
    let samples = (0..ROUNDS)
        .map(|round| {
            let seed = u64::try_from(round).expect("few rounds");
            let timing: Timing = if arti_side {
                let (outcome, timing) = arti::run_timed(seed, plan.clone());
                assert!(outcome.result.is_ok(), "{:?}", outcome.result);
                timing
            } else {
                let (outcome, timing) = world::run_timed(seed, plan.clone());
                assert!(outcome.result.is_ok(), "{:?}", outcome.result);
                timing
            };
            timing.client_ns()
        })
        .collect();
    median(samples)
}

#[test]
#[ignore = "a benchmark: run with --release --features bench -- --ignored --nocapture"]
fn cell_bench() {
    let base = plan(1, vec![1]);
    let bulk = plan(1, vec![CELL_DATA_LEN; BULK_CELLS]);
    let many = plan(STREAMS_MANY, vec![1; STREAMS_MANY]);
    let cells = u128::try_from(2 * BULK_CELLS).expect("small");
    let extra_streams = u128::try_from(STREAMS_MANY - 1).expect("small");
    println!("{ROUNDS} rounds, median client time outside the simulated relays:");
    for (name, arti_side) in [("ours", false), ("arti", true)] {
        let base_ns = client_ns(&base, arti_side);
        let bulk_ns = client_ns(&bulk, arti_side);
        let many_ns = client_ns(&many, arti_side);
        let per_cell = bulk_ns.saturating_sub(base_ns) / cells;
        let per_request = many_ns.saturating_sub(base_ns) / extra_streams;
        println!(
            "  {name:<5} build+1B echo {base_ns:>9} ns   per DATA cell {per_cell:>7} ns   per extra stream {per_request:>9} ns"
        );
    }
}
