use http2_fuzz::{CLASSES, Counts, check_frames, check_hpack};

const DEFAULT_SEED: u64 = 1;
const DEFAULT_INPUTS: u64 = 100_000;
const FRAMES_MAX: u64 = 12;
const PAYLOAD_BYTES_MAX: u64 = 40;
const BLOCK_BYTES_MAX: u64 = 96;

struct Rng(u64);

impl Rng {
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn below(&mut self, bound: u64) -> u64 {
        self.next_u64() % bound
    }

    fn pick<T: Copy>(&mut self, items: &[T]) -> T {
        items[usize::try_from(self.below(items.len() as u64)).expect("an index")]
    }
}

const HPACK_BYTES: &[u8] = &[
    0x82, 0x88, 0x89, 0xbe, 0xbf, 0xc0, 0x40, 0x00, 0x10, 0x0f, 0x1f, 0x20, 0x3f, 0x7f, 0xff, 0x80,
    0x01, 0x02, 0x03, 0x05, 0x0a, b'a', b'A', b':', b'3', b'0', b' ', b'\n', 0x8c, 0xe1,
];
const KINDS: &[u8] = &[
    0, 0, 0, 0, 1, 1, 1, 1, 2, 3, 3, 4, 4, 5, 6, 6, 7, 8, 8, 9, 0xb,
];
const STREAMS: &[u32] = &[1, 1, 1, 3, 3, 3, 5, 7, 9, 2, 0x8000_0001];
const FLAGS: &[u8] = &[0, 0x1, 0x4, 0x4, 0x5, 0x5, 0x1, 0x8, 0x24, 0xff];

fn committed(target: &str, check: fn(&[u8], &mut Counts), counts: &mut Counts) {
    let corpus = format!("{}/corpus/{target}", env!("CARGO_MANIFEST_DIR"));
    let mut paths: Vec<_> = std::fs::read_dir(&corpus)
        .and_then(Iterator::collect::<Result<Vec<_>, _>>)
        .expect("the committed inputs")
        .iter()
        .map(std::fs::DirEntry::path)
        .collect();
    paths.sort();
    assert!(!paths.is_empty(), "{corpus} is empty");
    for path in &paths {
        check(&std::fs::read(path).expect("a committed input"), counts);
    }
    println!("{target}: {} committed inputs", paths.len());
}

const TOKENS: &[&[u8]] = &[
    &[0x88],
    &[0x89],
    &[0x8d],
    &[0x5c, 0x01, b'5'],
    &[0x5c, 0x01, b'0'],
    &[0x40, 0x01, b'x', 0x01, b'y'],
    &[0x40, 0x01, b'x', 0x00],
    &[0x00, 0x01, b'z', 0x02, b'a', b'b'],
    &[0x10, 0x01, b'z', 0x82, 0x1f, 0xff],
    &[0x61, 0x03, b'n', b'o', b'w'],
    &[0x7e, 0x83, 0xc6, 0x73, 0xff],
    &[0xbe],
    &[0xbf],
    &[0x20],
    &[0x3f, 0xe1, 0x01],
    &[0x48, 0x03, b'3', b'0', b'2'],
    &[0x40, 0x02, b't', b'e', 0x01, b'x'],
    &[
        0x40, 0x07, b':', b's', b't', b'a', b't', b'u', b's', 0x03, b'2', b'0', b'4',
    ],
];

fn tokens(rng: &mut Rng, data: &mut Vec<u8>, count_max: u64) {
    for _ in 0..rng.below(count_max + 1) {
        if rng.below(16) == 0 {
            data.push(rng.next_u64().to_le_bytes()[0]);
        } else {
            data.extend_from_slice(rng.pick(TOKENS));
        }
    }
}

fn block(rng: &mut Rng, data: &mut Vec<u8>, bytes_max: u64) {
    for _ in 0..rng.below(bytes_max + 1) {
        let byte = if rng.below(4) == 0 {
            rng.next_u64().to_le_bytes()[0]
        } else {
            rng.pick(HPACK_BYTES)
        };
        data.push(byte);
    }
}

fn frames(rng: &mut Rng, data: &mut Vec<u8>) {
    data.push(rng.next_u64().to_le_bytes()[0]);
    if rng.below(2) == 0 {
        data.extend_from_slice(&[0, 0, 1, 1, 4, 0, 0, 0, 1, 0x88]);
    }
    for _ in 0..rng.below(FRAMES_MAX + 1) {
        let kind = rng.pick(KINDS);
        let mut payload = Vec::new();
        match kind {
            0 => payload.resize(
                usize::try_from(rng.below(PAYLOAD_BYTES_MAX)).expect("small"),
                b'd',
            ),
            1 | 9 => tokens(rng, &mut payload, 4),
            4 if rng.below(2) == 0 => payload
                .extend_from_slice(&[0, 4, 0, 0, 0, 16][..6 * usize::from(rng.below(2) == 0)]),
            8 => payload.extend_from_slice(
                &u32::try_from(rng.below(70_000))
                    .expect("small")
                    .to_be_bytes(),
            ),
            3 | 7 | 6 => block(rng, &mut payload, 16),
            _ => block(rng, &mut payload, PAYLOAD_BYTES_MAX),
        }
        let length = u32::try_from(payload.len()).expect("small").to_be_bytes();
        data.extend_from_slice(&[length[1], length[2], length[3], kind, rng.pick(FLAGS)]);
        let stream = match kind {
            4 | 6 | 7 => u32::from(rng.below(16) == 0),
            8 if rng.below(2) == 0 => 0,
            _ if rng.below(32) == 0 => 0,
            _ => rng.pick(STREAMS),
        };
        data.extend_from_slice(&stream.to_be_bytes());
        data.extend_from_slice(&payload);
    }
}

fn main() {
    let args: Vec<u64> = std::env::args()
        .skip(1)
        .map(|arg| arg.parse().expect("a number"))
        .collect();
    let seed = args.first().copied().unwrap_or(DEFAULT_SEED);
    let inputs = args.get(1).copied().unwrap_or(DEFAULT_INPUTS);
    let counts = run(seed, inputs);
    let again = run(seed, inputs);
    assert_eq!(counts.digest, again.digest, "seed {seed} replays the same");
    for (name, count) in CLASSES.iter().zip(counts.reached) {
        println!("{name:<38} {count}");
    }
    println!(
        "replay ok: seed {seed}, {} checks, digest {:016x} twice",
        counts.inputs, counts.digest
    );
}

fn run(seed: u64, inputs: u64) -> Counts {
    let mut counts = Counts::default();
    committed("hpack", check_hpack, &mut counts);
    committed("frames", check_frames, &mut counts);
    let mut rng = Rng(seed);
    let mut data = Vec::new();
    for _ in 0..inputs {
        data.clear();
        data.push(rng.next_u64().to_le_bytes()[0]);
        if rng.below(2) == 0 {
            block(&mut rng, &mut data, BLOCK_BYTES_MAX);
        } else {
            tokens(&mut rng, &mut data, 12);
        }
        check_hpack(&data, &mut counts);
        data.clear();
        frames(&mut rng, &mut data);
        check_frames(&data, &mut counts);
    }
    counts
}
