use crate::Counts;

const CHECKSUM: usize = 8;
const UNKNOWN_SIZE: usize = 9;
const SINGLE_SEGMENT: usize = 10;
const RAW_BLOCK: usize = 11;
const LITERALS: usize = 14;
const FOUR_STREAMS: usize = 18;
const NO_SEQUENCES: usize = 19;
const TABLES: usize = 20;
const DIRECT_WEIGHTS: usize = 24;
const SMALL_WINDOW: usize = 25;

struct Header {
    window: u64,
    blocks_at: usize,
}

fn header(frame: &[u8], counts: Option<&mut Counts>) -> Option<Header> {
    let descriptor = *frame.get(4)?;
    let single = descriptor & 0x20 != 0;
    let mut at = 5;
    let window = if single {
        None
    } else {
        let byte = *frame.get(at)?;
        at += 1;
        let base = 1u64 << (10 + (byte >> 3));
        Some(base + base / 8 * u64::from(byte & 7))
    };
    at += [0, 1, 2, 4][usize::from(descriptor & 3)];
    let size_bytes = match descriptor >> 6 {
        0 => usize::from(single),
        1 => 2,
        2 => 4,
        _ => 8,
    };
    let mut size = [0; 8];
    size[..size_bytes].copy_from_slice(frame.get(at..at + size_bytes)?);
    let content = u64::from_le_bytes(size) + if size_bytes == 2 { 256 } else { 0 };
    if let Some(counts) = counts {
        if descriptor & 4 != 0 {
            counts.evaluate(CHECKSUM);
        }
        if size_bytes == 0 {
            counts.evaluate(UNKNOWN_SIZE);
        }
        if single {
            counts.evaluate(SINGLE_SEGMENT);
        }
        if window.is_some_and(|window| window < 1 << 17) {
            counts.evaluate(SMALL_WINDOW);
        }
    }
    Some(Header {
        window: window.unwrap_or(content),
        blocks_at: at + size_bytes,
    })
}

pub(crate) fn window(frame: &[u8]) -> Option<u64> {
    header(frame, None).map(|header| header.window)
}

pub(crate) fn reach(frame: &[u8], counts: &mut Counts) {
    let Some(header) = header(frame, Some(counts)) else {
        return;
    };
    blocks(frame, header.blocks_at, |kind, block| {
        if kind < 3 {
            counts.evaluate(RAW_BLOCK + kind);
        }
        if let Some(block) = block.filter(|_| kind == 2) {
            compressed(block, counts);
        }
    });
}

fn blocks(frame: &[u8], mut at: usize, mut each: impl FnMut(usize, Option<&[u8]>)) {
    // Bound: each block moves `at` forward by three bytes or more, within the frame.
    while let Some(&[a, b, c]) = frame.get(at..at + 3).and_then(<[u8]>::first_chunk::<3>) {
        let block = u32::from_le_bytes([a, b, c, 0]);
        let size = usize::try_from(block >> 3).unwrap_or(usize::MAX);
        let kind = usize::try_from(block >> 1 & 3).expect("two bits");
        at += 3;
        let held = if kind == 1 { 1 } else { size };
        each(kind, frame.get(at..at.saturating_add(held)));
        at = at.saturating_add(held);
        if block & 1 == 1 {
            break;
        }
    }
}

pub(crate) fn unmarked_four_streams(frame: &[u8]) -> bool {
    let Some(header) = header(frame, None) else {
        return false;
    };
    let mut unmarked = false;
    blocks(frame, header.blocks_at, |kind, block| {
        if let Some(streams) = block.filter(|_| kind == 2).and_then(four_streams) {
            let ends = streams.ends();
            unmarked |= ends.iter().any(|&end| {
                end.checked_sub(1)
                    .and_then(|last| streams.section.get(last))
                    .is_some_and(|&byte| byte == 0)
            });
        }
    });
    unmarked
}

struct Streams<'a> {
    section: &'a [u8],
    jump: usize,
}

impl Streams<'_> {
    fn ends(&self) -> [usize; 4] {
        let size = |at: usize| {
            self.section
                .get(self.jump + at..self.jump + at + 2)
                .map_or(0, |bytes| {
                    usize::from(u16::from_le_bytes([bytes[0], bytes[1]]))
                })
        };
        let first = self.jump + 6 + size(0);
        let second = first + size(2);
        [first, second, second + size(4), self.section.len()]
    }
}

fn four_streams(block: &[u8]) -> Option<Streams<'_>> {
    let first = *block.first()?;
    let (kind, format) = (first & 3, first >> 2 & 3);
    if kind < 2 || format == 0 {
        return None;
    }
    let (header, bits) = [(3, 10), (4, 14), (5, 18)][usize::from(format - 1)];
    let mut word = [0; 8];
    word[..header].copy_from_slice(block.get(..header)?);
    let held = usize::try_from(u64::from_le_bytes(word) >> 4 >> bits & ((1 << bits) - 1)).ok()?;
    let section = block.get(header..header + held)?;
    let jump = match (kind, section.first()) {
        (3, _) => 0,
        (_, Some(&tree @ ..128)) => 1 + usize::from(tree),
        (_, Some(&tree)) => 1 + (usize::from(tree) - 127).div_ceil(2),
        (_, None) => return None,
    };
    Some(Streams { section, jump })
}

fn compressed(block: &[u8], counts: &mut Counts) {
    let Some(&first) = block.first() else {
        return;
    };
    let (kind, format) = (usize::from(first & 3), first >> 2 & 3);
    counts.evaluate(LITERALS + kind);
    let (header, bits) = match (kind, format) {
        (0 | 1, 0 | 2) => (1, 5),
        (0 | 1, 1) => (2, 12),
        (0 | 1, _) => (3, 20),
        (_, 0 | 1) => (3, 10),
        (_, 2) => (4, 14),
        _ => (5, 18),
    };
    if kind >= 2 && format != 0 {
        counts.evaluate(FOUR_STREAMS);
    }
    if kind == 2 && block.get(header).is_some_and(|&byte| byte >= 128) {
        counts.evaluate(DIRECT_WEIGHTS);
    }
    let mut word = [0; 8];
    let Some(bytes) = block.get(..header) else {
        return;
    };
    word[..header].copy_from_slice(bytes);
    let sizes = u64::from_le_bytes(word)
        >> if kind < 2 {
            [3, 4, 3, 4][usize::from(format)]
        } else {
            4
        };
    let regenerated = usize::try_from(sizes & ((1 << bits) - 1)).unwrap_or(usize::MAX);
    let held = match kind {
        0 => regenerated,
        1 => 1,
        _ => usize::try_from(sizes >> bits & ((1 << bits) - 1)).unwrap_or(usize::MAX),
    };
    let at = header.saturating_add(held);
    let Some(&count) = block.get(at) else {
        return;
    };
    if count == 0 {
        counts.evaluate(NO_SEQUENCES);
        return;
    }
    let modes_at = at
        + match count {
            0..=127 => 1,
            255 => 3,
            _ => 2,
        };
    if let Some(&modes) = block.get(modes_at) {
        for shift in [6, 4, 2] {
            counts.evaluate(TABLES + usize::from(modes >> shift & 3));
        }
    }
}
