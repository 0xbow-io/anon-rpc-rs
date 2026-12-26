use core::cell::RefCell;

use os_entropy::EntropyError;
use os_entropy::policy::{GET_RANDOM_VALUES_MAX, GETENTROPY_MAX, chunked, with_fallback};

use crate::input::{Answer, Input, Platform, Poll};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Outcome {
    pub result: Result<(), EntropyError>,
    pub bytes: Option<Vec<u8>>,
    pub requests: Vec<usize>,
    pub opened: bool,
    pub polls: usize,
}

pub fn stream(at: usize) -> u8 {
    let mixed = (at as u64 ^ 0x5bd1_e995)
        .wrapping_mul(0x9e37_79b9_7f4a_7c15)
        .to_le_bytes();
    mixed[7] | 1
}

pub struct System<'a> {
    input: &'a Input,
    written: usize,
    requests: Vec<usize>,
    opened: bool,
    polls: usize,
    seeded: bool,
}

impl System<'_> {
    pub fn counted(&mut self, buffer: &mut [u8]) -> Result<usize, i32> {
        match self.answer(buffer) {
            Answer::Full => Ok(self.write(buffer, buffer.len())),
            Answer::Short(count) => Ok(self.write(buffer, count.min(buffer.len() - 1))),
            Answer::Over(extra) => Ok(self.write(buffer, buffer.len()) + extra),
            Answer::Error(code) => Err(code),
        }
    }

    pub fn whole(&mut self, buffer: &mut [u8]) -> Result<(), i32> {
        match self.answer(buffer) {
            Answer::Full => {
                self.write(buffer, buffer.len());
                Ok(())
            }
            Answer::Short(_) | Answer::Over(_) => Err(0),
            Answer::Error(code) => Err(code),
        }
    }

    pub fn open(&mut self) -> Result<(), i32> {
        self.opened = true;
        self.input.open_error.map_or(Ok(()), Err)
    }

    pub fn open_random(&self) -> Result<(), i32> {
        self.input.random_error.map_or(Ok(()), Err)
    }

    pub fn poll(&mut self) -> Result<bool, i32> {
        assert!(
            !self.seeded,
            "a fill polled again after the pool was seeded"
        );
        let answer = self.input.polls.get(self.polls).copied();
        self.polls += 1;
        match answer.unwrap_or(Poll::Seeded) {
            Poll::Seeded => {
                self.seeded = true;
                Ok(true)
            }
            Poll::Empty => Ok(false),
            Poll::Error(code) => Err(code),
        }
    }

    fn answer(&mut self, buffer: &[u8]) -> Answer {
        assert!(!buffer.is_empty(), "a fill asked for no bytes");
        let call = self.requests.len();
        self.requests.push(buffer.len());
        self.input.script.get(call).copied().unwrap_or(Answer::Full)
    }

    fn write(&mut self, buffer: &mut [u8], count: usize) -> usize {
        for byte in &mut buffer[..count] {
            *byte = stream(self.written);
            self.written += 1;
        }
        count
    }
}

pub fn run(
    input: &Input,
    fill: impl FnOnce(&mut [u8], &RefCell<System<'_>>) -> Result<(), EntropyError>,
) -> Outcome {
    let system = RefCell::new(System {
        input,
        written: 0,
        requests: Vec::new(),
        opened: false,
        polls: 0,
        seeded: false,
    });
    let mut bytes = vec![0; input.length];
    let result = fill(&mut bytes, &system);
    let System {
        requests,
        opened,
        polls,
        ..
    } = system.into_inner();
    Outcome {
        result,
        bytes: result.is_ok().then_some(bytes),
        requests,
        opened,
        polls,
    }
}

pub const fn limit(platform: Platform) -> Option<usize> {
    match platform {
        Platform::Macos => Some(GETENTROPY_MAX),
        Platform::Web => Some(GET_RANDOM_VALUES_MAX),
        Platform::Linux => None,
    }
}

pub fn fill(input: &Input) -> Outcome {
    run(input, |bytes, system| match limit(input.platform) {
        Some(limit) => chunked(bytes, limit, &mut |chunk: &mut [u8]| {
            system.borrow_mut().whole(chunk)
        }),
        None => with_fallback(
            bytes,
            &mut |rest: &mut [u8]| system.borrow_mut().counted(rest),
            &mut || {
                system.borrow().open_random()?;
                Ok(|| system.borrow_mut().poll())
            },
            &mut || {
                system.borrow_mut().open()?;
                Ok(|rest: &mut [u8]| system.borrow_mut().counted(rest))
            },
        ),
    })
}
