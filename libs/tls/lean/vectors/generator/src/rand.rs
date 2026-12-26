use std::sync::Mutex;

use ring::digest;
use rustls::crypto::{GetRandomFailed, SecureRandom};

use crate::kx::KeyRecord;

struct State {
    seed: Vec<u8>,
    counter: u64,
    keys: Vec<KeyRecord>,
}

static STATE: Mutex<State> = Mutex::new(State {
    seed: Vec::new(),
    counter: 0,
    keys: Vec::new(),
});

pub fn reset(name: &str) {
    let mut s = STATE.lock().expect("randomness lock");
    s.seed = name.as_bytes().to_vec();
    s.counter = 0;
    s.keys.clear();
}

pub fn fill(out: &mut [u8]) {
    let mut s = STATE.lock().expect("randomness lock");
    for chunk in out.chunks_mut(32) {
        let mut ctx = digest::Context::new(&digest::SHA256);
        ctx.update(b"tls-vectors-generator");
        ctx.update(&s.seed);
        ctx.update(&s.counter.to_be_bytes());
        s.counter += 1;
        let d = ctx.finish();
        chunk.copy_from_slice(&d.as_ref()[..chunk.len()]);
    }
}

pub fn record(k: KeyRecord) {
    STATE.lock().expect("randomness lock").keys.push(k);
}

pub fn take_keys() -> Vec<KeyRecord> {
    std::mem::take(&mut STATE.lock().expect("randomness lock").keys)
}

#[derive(Debug)]
pub struct Deterministic;

impl SecureRandom for Deterministic {
    fn fill(&self, buf: &mut [u8]) -> Result<(), GetRandomFailed> {
        fill(buf);
        Ok(())
    }
}
