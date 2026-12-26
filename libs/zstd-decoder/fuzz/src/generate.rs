use std::io::Write as _;

pub struct Rng(pub u64);

impl Rng {
    pub fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    pub fn below(&mut self, n: usize) -> usize {
        usize::try_from(self.next_u64() % n as u64).expect("below n")
    }
}

pub const LENGTHS: [usize; 10] = [0, 1, 5, 100, 1000, 5000, 70_000, 131_072, 131_073, 400_000];
pub const SHAPES: usize = 6;
const RANDOM_PREFIX: usize = 140_000;
const COPIED: usize = 200;
pub const LEVELS: [i32; 5] = [-5, 1, 3, 9, 19];

pub fn shaped(rng: &mut Rng, shape: usize, len: usize) -> Vec<u8> {
    #[expect(clippy::disallowed_methods, reason = "a length the generator chose")]
    let mut out: Vec<u8> = Vec::with_capacity(len + 8);
    // Bound: each round adds at least one byte, up to `len`.
    while out.len() < len {
        match shape {
            1 => out.push(b"aaaaaabbbcdefghi"[rng.below(16)]),
            2 => out.extend(u32::try_from(out.len() / 12 * 7).unwrap_or(0).to_le_bytes()),
            3 if !out.is_empty() && rng.below(3) != 0 => {
                let reach = [8, 300, 70_000, usize::MAX][rng.below(4)].min(out.len());
                let back = 1 + rng.below(reach);
                let run = [4, 20, 90, 5_000][rng.below(4)];
                for _ in 0..=rng.below(run) {
                    out.push(out[out.len() - back]);
                }
            }
            5 if out.len() >= RANDOM_PREFIX => {
                let from = rng.below(RANDOM_PREFIX - COPIED);
                out.extend_from_within(from..from + COPIED);
                out.push(b'z');
            }
            0 | 3 | 5 => out.extend(rng.next_u64().to_le_bytes()),
            _ => out.push(7),
        }
    }
    out.truncate(len);
    out
}

pub fn tailed(rng: &mut Rng, len: usize) -> Vec<u8> {
    let mut byte = || u8::try_from(rng.below(256)).expect("below 256");
    (0..len)
        .map(|_| match byte() {
            ..51 => byte(),
            common => common & 0xf0 | 3,
        })
        .collect()
}

pub fn far(rng: &mut Rng) -> Vec<u8> {
    const PREFIX: usize = 300_000;
    const COPY: usize = 70_000;
    let mut random = |out: &mut Vec<u8>, n: usize| {
        out.extend((0..n).map(|_| rng.next_u64().to_le_bytes()[0]));
    };
    let mut out = Vec::new();
    random(&mut out, PREFIX);
    for run in 0..4 {
        random(&mut out, 40_000 + run * 1_000);
        let from = 1_000 + run * (COPY + 2_000);
        out.extend_from_within(from..from + COPY + run * 500);
    }
    out
}

pub fn compressed(data: &[u8], level: i32) -> Vec<u8> {
    zstd::bulk::compress(data, level).expect("libzstd compresses")
}

pub fn streamed(data: &[u8]) -> Vec<u8> {
    let mut encoder = zstd::stream::Encoder::new(Vec::new(), 5).expect("an encoder");
    encoder.include_checksum(true).expect("a checksum");
    encoder.include_contentsize(false).expect("no content size");
    encoder.write_all(data).expect("libzstd streams");
    encoder.finish().expect("libzstd ends the frame")
}

pub fn frame(rng: &mut Rng) -> Vec<u8> {
    if rng.below(64) == 0 {
        let len = rng.below(16);
        let magic = 0x184d_2a50 | u32::try_from(rng.below(16)).expect("below 16");
        let mut frame = magic.to_le_bytes().to_vec();
        frame.extend(u32::try_from(len).expect("below 16").to_le_bytes());
        frame.extend((0..len).map(|_| rng.next_u64().to_le_bytes()[0]));
        return frame;
    }
    if rng.below(4) == 0 {
        let mut frame = if rng.below(4) == 0 {
            crate::craft::coded_weights_frame(rng)
        } else {
            crate::craft::huffman_frame(rng)
        };
        if rng.below(3) == 0 {
            change(rng, &mut frame);
        }
        return frame;
    }
    let shape = rng.below(SHAPES);
    let len = LENGTHS[if rng.below(8) == 0 {
        6 + rng.below(4)
    } else {
        rng.below(6)
    }];
    let level = LEVELS[rng.below(LEVELS.len())];
    let data = shaped(rng, shape, len);
    let mut frame = if rng.below(8) == 0 {
        streamed(&data)
    } else {
        compressed(&data, if len > 100_000 { level.min(9) } else { level })
    };
    change(rng, &mut frame);
    frame
}

fn change(rng: &mut Rng, frame: &mut Vec<u8>) {
    match rng.below(20) {
        0..8 => {}
        8..15 => {
            for _ in 0..=rng.below(3) {
                let at = 4 + rng.below(frame.len() - 4);
                frame[at] = match rng.below(3) {
                    0 => frame[at] ^ 1 << rng.below(8),
                    1 => frame[at].wrapping_add(1),
                    _ => rng.next_u64().to_le_bytes()[0],
                };
            }
        }
        15 => {
            let cut = rng.below(frame.len());
            frame.truncate(cut);
        }
        16 => frame.extend((0..=rng.below(8)).map(|_| rng.next_u64().to_le_bytes()[0])),
        17 if frame[4] & 0x20 == 0 => {
            frame[5] = u8::try_from(rng.below(0x20)).expect("below 32");
        }
        17 | 18 => frame[4] |= 8,
        _ => {
            let keep = 4 + rng.below(frame.len() - 4);
            frame.truncate(keep);
            frame.extend((0..rng.below(64)).map(|_| rng.next_u64().to_le_bytes()[0]));
        }
    }
}
