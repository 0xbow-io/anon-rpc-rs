use websocket_fuzz::{CLASSES, Counts, agree, check, check_encode};

const DEFAULT_SEED: u64 = 1;
const DEFAULT_INPUTS: u64 = 100_000;
const FRAMES_MAX: u64 = 8;

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn below(&mut self, bound: u64) -> u64 {
        self.next() % bound
    }
}

const FIRSTS: &[u8] = &[
    0x81, 0x82, 0x01, 0x02, 0x80, 0x00, 0x88, 0x89, 0x8a, 0x09, 0xc2, 0x83, 0x8b, 0x91,
];
const TEXT: &[&[u8]] = &[
    b"a",
    b"\xc3\xa9",
    b"\xe2\x82\xac",
    b"\xf0\x9f\x98\x80",
    b"\xff",
    b"\xc3",
    b"\xed\xa0\x80",
];

fn frame(rng: &mut Rng, out: &mut Vec<u8>) {
    let firsts = if rng.below(8) == 0 { FIRSTS.len() } else { 9 };
    let first = FIRSTS[rng.below(firsts as u64) as usize];
    let mut payload = Vec::new();
    let len = match rng.below(8) {
        0 => 0,
        1 => 125 + rng.below(4),
        2 => 300 + rng.below(70_000),
        _ => rng.below(20),
    };
    if first & 0x0f == 8 && rng.below(2) == 0 {
        let codes: [u16; 6] = [1000, 1001, 1005, 3000, 999, 4999];
        payload.extend_from_slice(&codes[rng.below(6) as usize].to_be_bytes());
    }
    // Bound: the payload grows to `len` bytes.
    while (payload.len() as u64) < len {
        if first & 0x0f <= 1 || first & 0x0f == 8 {
            payload.extend_from_slice(TEXT[rng.below(TEXT.len() as u64 - 3) as usize]);
            if rng.below(64) == 0 {
                payload.extend_from_slice(TEXT[4 + rng.below(3) as usize]);
            }
        } else {
            payload.push(rng.next() as u8);
        }
    }
    let masked = if rng.below(32) == 0 { 0x80 } else { 0 };
    out.push(first);
    let len = payload.len();
    if len <= 125 && rng.below(16) != 0 {
        out.push(masked | len as u8);
    } else if len <= 0xffff && rng.below(16) != 0 {
        out.push(masked | 0x7e);
        out.extend_from_slice(&(len as u16).to_be_bytes());
    } else {
        out.push(masked | 0x7f);
        let wire_len = if rng.below(32) == 0 {
            1 << 63 | len as u64
        } else {
            len as u64
        };
        out.extend_from_slice(&wire_len.to_be_bytes());
    }
    if masked != 0 {
        out.extend_from_slice(&[1, 2, 3, 4]);
    }
    out.extend_from_slice(&payload);
}

fn input(rng: &mut Rng) -> Vec<u8> {
    let mut out = Vec::new();
    match rng.below(8) {
        0 => {
            out.push(192);
            out.extend((0..4 + rng.below(3000)).map(|_| rng.next() as u8));
        }
        1 => {
            out.push(224);
            out.extend((0..3 + rng.below(40)).map(|_| rng.next() as u8));
        }
        _ => {
            out.push(0);
            out.push(rng.next() as u8);
            for _ in 0..=rng.below(FRAMES_MAX) {
                frame(rng, &mut out);
            }
            if rng.below(8) == 0 {
                let cut = rng.below(out.len() as u64 - 1) as usize + 2;
                out.truncate(cut);
            }
        }
    }
    out
}

fn committed(counts: &mut Counts) {
    let corpus = format!("{}/corpus/differential", env!("CARGO_MANIFEST_DIR"));
    let mut paths: Vec<_> = std::fs::read_dir(&corpus)
        .and_then(Iterator::collect::<Result<Vec<_>, _>>)
        .expect("the committed inputs")
        .iter()
        .map(std::fs::DirEntry::path)
        .collect();
    paths.sort();
    for path in &paths {
        check(&std::fs::read(path).expect("a committed input"), counts);
    }
    println!("{} committed inputs", paths.len());
}

fn run(seed: u64, inputs: u64) -> Counts {
    let mut counts = Counts::default();
    committed(&mut counts);
    let mut rng = Rng(seed);
    for _ in 0..inputs {
        check(&input(&mut rng), &mut counts);
    }
    counts
}

fn canaries(seed: u64) {
    let hook = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| {}));
    for (name, _) in websocket::sim::CANARIES {
        let mut rng = Rng(seed);
        let caught = (0..20_000).find_map(|at| {
            let data = input(&mut rng);
            let (&mode, rest) = data.split_first()?;
            let caught = if mode < 192 {
                let (&selector, stream) = rest.split_first()?;
                agree(stream, selector, Some(name), &mut Counts::default()).is_err()
            } else if mode < 224 {
                std::panic::catch_unwind(|| check_encode(rest, Some(name), &mut Counts::default()))
                    .is_err()
            } else {
                false
            };
            caught.then_some(at)
        });
        match caught {
            Some(at) => println!("canary {name:<30} caught at input {at}"),
            None => panic!("canary {name} was never caught"),
        }
    }
    std::panic::set_hook(hook);
}

fn main() {
    let args: Vec<u64> = std::env::args()
        .skip(1)
        .map(|arg| arg.parse().expect("a number"))
        .collect();
    let seed = args.first().copied().unwrap_or(DEFAULT_SEED);
    let inputs = args.get(1).copied().unwrap_or(DEFAULT_INPUTS);
    let counts = run(seed, inputs);
    assert_eq!(counts, run(seed, inputs), "seed {seed} replays the same");
    for (name, count) in CLASSES.iter().zip(counts.reached) {
        println!("{name:<48} {count}");
    }
    canaries(seed);
    println!(
        "replay ok: seed {seed}, {} inputs, digest {:016x} twice",
        counts.inputs, counts.digest
    );
}
