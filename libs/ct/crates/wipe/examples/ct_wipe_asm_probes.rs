use core::hint::black_box;

use ct_wipe::{Secret, Wipe};

#[inline(never)]
fn probe_wipe_state(key: &[u32; 8]) -> u32 {
    let mut state = [0u32; 16];
    state[4..12].copy_from_slice(key);
    let sum = state.iter().fold(0u32, |sum, &w| sum.rotate_left(7) ^ w);
    state.wipe();
    sum
}

#[inline(never)]
fn probe_control_state(key: &[u32; 8]) -> u32 {
    let mut state = [0u32; 16];
    state[4..12].copy_from_slice(key);
    let sum = state.iter().fold(0u32, |sum, &w| sum.rotate_left(7) ^ w);
    state.fill(0);
    sum
}

#[inline]
fn rows(key: &[u8; 16]) -> ([[u8; 16]; 15], u8) {
    let mut keys = [[0u8; 16]; 15];
    let mut i = 0;
    while i < keys.len() {
        keys[i] = *key;
        keys[i][0] ^= u8::try_from(i).expect("15 rows");
        i += 1;
    }
    let sum = keys.as_flattened().iter().fold(0u8, |sum, &b| sum ^ b);
    (keys, sum)
}

#[inline(never)]
fn probe_wipe_rows(key: &[u8; 16]) -> u8 {
    let (mut keys, sum) = rows(key);
    keys.wipe();
    sum
}

#[inline(never)]
fn probe_control_rows(key: &[u8; 16]) -> u8 {
    let (mut keys, sum) = rows(key);
    keys.fill([0; 16]);
    sum
}

#[inline(never)]
fn probe_wipe_vec(mut buffer: Vec<u8>) {
    buffer.wipe();
}

#[inline(never)]
fn probe_control_vec(buffer: Vec<u8>) {
    drop(buffer);
}

#[inline(never)]
fn probe_wipe_secret(key: &[u64; 4]) -> u64 {
    let derived = Secret::new(key.map(|w| w.rotate_left(13) ^ 0x5555_5555_5555_5555));
    derived.iter().fold(0, |sum, &w| sum ^ w)
}

#[inline(never)]
fn probe_control_secret(key: &[u64; 4]) -> u64 {
    let mut derived = key.map(|w| w.rotate_left(13) ^ 0x5555_5555_5555_5555);
    let sum = derived.iter().fold(0, |sum, &w| sum ^ w);
    derived.fill(0);
    sum
}

#[inline(never)]
fn probe_wipe_secret_vec(key: Secret<Vec<u8>>) -> usize {
    let out = key.len();
    drop(key);
    out
}

#[inline(never)]
fn probe_control_secret_vec(key: Vec<u8>) -> usize {
    let out = key.len();
    drop(key);
    out
}

fn main() {
    let key = black_box([0x6170_7865u32; 8]);
    black_box(probe_wipe_state(&key));
    black_box(probe_control_state(&key));
    black_box(probe_wipe_rows(&black_box([0x2bu8; 16])));
    black_box(probe_control_rows(&black_box([0x2bu8; 16])));
    probe_wipe_vec(black_box(vec![0x5au8; 1024]));
    probe_control_vec(black_box(vec![0x5au8; 1024]));
    black_box(probe_wipe_secret(&black_box([7u64; 4])));
    black_box(probe_control_secret(&black_box([7u64; 4])));
    black_box(probe_control_secret_vec(black_box(vec![9u8; 32])));
    black_box(probe_wipe_secret_vec(Secret::new(black_box(vec![9u8; 32]))));
}
