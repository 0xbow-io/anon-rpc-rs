use os_entropy::MAX_ENTROPY_CALLS;
use os_entropy::policy::GETENTROPY_MAX;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Platform {
    Macos,
    Web,
    Linux,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Answer {
    Full,
    Short(usize),
    Over(usize),
    Error(i32),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Poll {
    Seeded,
    Empty,
    Error(i32),
}

#[derive(Clone, Debug)]
pub struct Input {
    pub platform: Platform,
    pub length: usize,
    pub script: Vec<Answer>,
    pub open_error: Option<i32>,
    pub random_error: Option<i32>,
    pub polls: Vec<Poll>,
}

const HEADER: usize = 6;
const MAX_ANSWERS: usize = 2 * MAX_ENTROPY_CALLS + 8;
pub const MAX_INPUT_BYTES: usize = HEADER + 2 * MAX_ANSWERS;

const ERRORS: [i32; 8] = [1, 4, 38, 5, 11, 14, 0, -1];
const EINTR: i32 = 4;
const EAGAIN: i32 = 11;

impl Input {
    pub fn read(data: &[u8]) -> Self {
        let byte = |at: usize| data.get(at).copied().unwrap_or(0);
        let platform = match byte(0) % 4 {
            0 => Platform::Macos,
            1 => Platform::Web,
            _ => Platform::Linux,
        };
        let wide = usize::from(u16::from_le_bytes([byte(1), byte(2)]));
        let length = match (platform, byte(3) % 4) {
            (_, 0) => wide % 4,
            (Platform::Web, _) => 3 * (wide + 1),
            (_, 1) => GETENTROPY_MAX * (wide % 5) + usize::from(byte(3) / 4 % 3),
            _ => wide % 2_000,
        };
        let open_error = (byte(4) % 8 == 0).then(|| ERRORS[usize::from(byte(4) / 8) % 8]);
        let (random_error, polls) = readiness(byte(5));
        let pairs = data.get(HEADER..).unwrap_or(&[]);
        let answers = pairs
            .as_chunks::<2>()
            .0
            .iter()
            .take(MAX_ANSWERS)
            .map(|&[kind, value]| answer(kind, value));
        let script = if byte(4) & 0x80 == 0 {
            answers.collect()
        } else {
            let mut answers = answers;
            let first = answers.next();
            let storm = answers.take(2).collect::<Vec<_>>();
            let storm = storm.iter().copied().cycle().take(MAX_ANSWERS);
            first.into_iter().chain(storm).collect()
        };
        Self {
            platform,
            length,
            script,
            open_error,
            random_error,
            polls,
        }
    }
}

fn readiness(byte: u8) -> (Option<i32>, Vec<Poll>) {
    let error = ERRORS[usize::from(byte / 8) % ERRORS.len()];
    let interrupted = Poll::Error(EINTR);
    match byte % 8 {
        0 => (None, Vec::new()),
        1 => (None, vec![interrupted]),
        2 => (None, vec![Poll::Empty, Poll::Error(EAGAIN), interrupted]),
        3 => (None, vec![Poll::Empty; usize::from(byte / 8) % 4]),
        4 => (Some(error), Vec::new()),
        5 => (None, vec![interrupted, Poll::Error(error)]),
        6 => (None, vec![interrupted; MAX_ENTROPY_CALLS]),
        _ => (None, vec![Poll::Error(error)]),
    }
}

fn answer(kind: u8, value: u8) -> Answer {
    let count = usize::from(value);
    match kind % 8 {
        0 | 1 => Answer::Full,
        2 => Answer::Short(0),
        3 => Answer::Short(count * 8),
        4 => Answer::Short(count % 3),
        5 => Answer::Over(1 + count),
        6 => Answer::Error(EINTR),
        _ => Answer::Error(ERRORS[count % ERRORS.len()]),
    }
}
