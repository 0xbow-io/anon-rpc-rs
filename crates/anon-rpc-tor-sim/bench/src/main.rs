mod tagged;

use std::time::Instant;

use anon_rpc_tor_sim_arti::levers::{self, Meter, Shape};

const USAGE: &str =
    "usage: levers [--rounds N] [--circuits N] [--streams N] [--bulk N] [ours|arti]";
const OUTBOUND_CELLS: usize = 64;
const SEED: u64 = 7;

#[derive(Clone, Copy, Default)]
struct Sample {
    instructions: u64,
    cycles: u64,
}

#[cfg(target_os = "macos")]
fn sample() -> Sample {
    let (instructions, cycles) = counters().expect("this process can read its own usage");
    Sample {
        instructions,
        cycles,
    }
}

#[cfg(not(target_os = "macos"))]
fn sample() -> Sample {
    Sample::default()
}

#[cfg(target_os = "macos")]
#[expect(
    unsafe_code,
    reason = "proc_pid_rusage fills one struct rusage_info_v4 that it is given"
)]
fn counters() -> Option<(u64, u64)> {
    const RUSAGE_INFO_V4: i32 = 4;
    const RUSAGE_INFO_V4_WORDS: usize = 37;
    const RI_INSTRUCTIONS_WORD: usize = 31;
    const RI_CYCLES_WORD: usize = 32;
    unsafe extern "C" {
        fn proc_pid_rusage(pid: i32, flavor: i32, buffer: *mut [u64; RUSAGE_INFO_V4_WORDS]) -> i32;
    }
    let pid = i32::try_from(std::process::id()).ok()?;
    let mut info = [0_u64; RUSAGE_INFO_V4_WORDS];
    // SAFETY: `info` is the 296 bytes of one `struct rusage_info_v4`, writable for the call.
    let done = unsafe { proc_pid_rusage(pid, RUSAGE_INFO_V4, &raw mut info) };
    (done == 0).then_some((info[RI_INSTRUCTIONS_WORD], info[RI_CYCLES_WORD]))
}

#[derive(Clone, Copy, Default)]
struct Client {
    instructions: u64,
    cycles: u64,
    wall_ns: u128,
}

#[derive(Clone)]
struct Row {
    phase: &'static str,
    units: u64,
    instructions: u64,
    cycles: u64,
    wall_ns: u128,
    allocations: u64,
    live_bytes: u64,
    retained_bytes: i64,
    peak_bytes: u64,
}

struct Bench {
    sim: bool,
    client: Client,
    mark: Sample,
    mark_at: Instant,
    last: (Client, tagged::Heap),
    rows: Vec<Row>,
}

impl Bench {
    fn new() -> Self {
        tagged::set_sim(true);
        tagged::reset_peak();
        Self {
            sim: true,
            client: Client::default(),
            mark: sample(),
            mark_at: Instant::now(),
            last: (Client::default(), tagged::heap()),
            rows: Vec::new(),
        }
    }
}

impl Meter for Bench {
    fn sim(&mut self, on: bool) {
        if on == self.sim {
            return;
        }
        if on {
            tagged::set_sim(true);
            let now = sample();
            self.client.instructions += now.instructions - self.mark.instructions;
            self.client.cycles += now.cycles - self.mark.cycles;
            self.client.wall_ns += self.mark_at.elapsed().as_nanos();
        } else {
            self.mark = sample();
            self.mark_at = Instant::now();
            tagged::set_sim(false);
        }
        self.sim = on;
    }

    fn phase(&mut self, phase: &'static str, units: u64) {
        let was = self.sim;
        self.sim(true);
        let heap = tagged::heap();
        let (client, last) = (&self.client, &self.last);
        self.rows.push(Row {
            phase,
            units,
            instructions: client.instructions - last.0.instructions,
            cycles: client.cycles - last.0.cycles,
            wall_ns: client.wall_ns - last.0.wall_ns,
            allocations: heap.allocations - last.1.allocations,
            live_bytes: heap.live_bytes,
            retained_bytes: i64::try_from(heap.live_bytes).expect("small")
                - i64::try_from(last.1.live_bytes).expect("small"),
            peak_bytes: heap.peak_bytes.saturating_sub(last.1.live_bytes),
        });
        self.last = (self.client, heap);
        tagged::reset_peak();
        self.sim(was);
    }
}

#[expect(clippy::cast_precision_loss, reason = "a per-unit figure for display")]
fn per(value: u64, units: u64) -> f64 {
    value as f64 / units.max(1) as f64
}

#[expect(clippy::cast_precision_loss, reason = "a per-unit figure for display")]
fn report(side: &str, rows: &[Row]) {
    for row in rows {
        println!(
            "{side:<5} {:<9} units {:>5}  instr/unit {:>12.0}  cycles/unit {:>12.0}  client us/unit {:>10.2}  allocs/unit {:>8.2}  retained B/unit {:>10.1}  peak B {:>10}  live B {:>10}",
            row.phase,
            row.units,
            per(row.instructions, row.units),
            per(row.cycles, row.units),
            row.wall_ns as f64 / 1e3 / row.units.max(1) as f64,
            per(row.allocations, row.units),
            row.retained_bytes as f64 / row.units.max(1) as f64,
            row.peak_bytes,
            row.live_bytes,
        );
    }
}

struct Args {
    rounds: u32,
    shape: Shape,
    side: Option<String>,
}

fn args() -> Args {
    let mut parsed = Args {
        rounds: 1,
        shape: Shape {
            circuits: 1,
            streams: 1,
            outbound_cells: OUTBOUND_CELLS,
            bulk_cells: 400,
        },
        side: None,
    };
    let mut args = std::env::args().skip(1);
    // Bound: each pass takes at least one argument from a finite list.
    while let Some(arg) = args.next() {
        let mut value = || args.next().and_then(|v| v.parse().ok()).expect(USAGE);
        match arg.as_str() {
            "--rounds" => parsed.rounds = u32::try_from(value()).expect(USAGE),
            "--circuits" => parsed.shape.circuits = value(),
            "--streams" => parsed.shape.streams = value(),
            "--bulk" => parsed.shape.bulk_cells = value(),
            side => parsed.side = Some(side.to_owned()),
        }
    }
    parsed
}

fn main() {
    let args = args();
    println!("{:?}", args.shape);
    for round in 0..args.rounds {
        let seed = SEED + u64::from(round);
        if args.side.as_deref() != Some("arti") {
            let mut bench = Bench::new();
            let built = levers::ours(seed, args.shape, &mut bench).expect("our client runs");
            report("ours", &bench.rows);
            println!(
                "ours  circuits built by ready: {}; in the circuits phase: {}",
                built.ready_circuits, built.circuits
            );
        }
        if args.side.as_deref() != Some("ours") {
            let mut bench = Bench::new();
            levers::arti(seed, args.shape, &mut bench).expect("Arti runs");
            report("arti", &bench.rows);
        }
    }
}
