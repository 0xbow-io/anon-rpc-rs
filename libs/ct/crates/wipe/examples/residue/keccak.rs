use core::hint::black_box;
use core::mem::ManuallyDrop;

use ct_wipe::Wipe;
use keccak_kmac::x2::SpongeX2;
use keccak_kmac::x4::SpongeX4;
use keccak_kmac::{Domain, SHAKE256_RATE, Shake256, Shake256Reader, keccak256, kmac256, shake256};

use crate::{Library, Place, SECRET, key_octets, pieces_of, put_key};

const INPUT_OCTETS: usize = 64;

pub(crate) const LIBRARIES: [Library; 9] = [
    Library {
        name: "keccak_absorbing",
        place: Place::Heap,
        pieces: input_pieces,
        wiped: absorbing,
        kept: Some(absorbing_kept),
        unreached: 0,
    },
    Library {
        name: "keccak_squeezing",
        place: Place::Heap,
        pieces: squeezed_pieces,
        wiped: squeezing,
        kept: Some(squeezing_kept),
        unreached: 0,
    },
    Library {
        name: "keccak_x2",
        place: Place::Heap,
        pieces: squeezed_pieces,
        wiped: x2,
        kept: Some(x2_kept),
        unreached: 0,
    },
    Library {
        name: "keccak_x4",
        place: Place::Heap,
        pieces: squeezed_pieces,
        wiped: x4,
        kept: Some(x4_kept),
        unreached: 0,
    },
    Library {
        name: "shake256_frames",
        place: Place::Frames,
        pieces: Vec::new,
        wiped: shake::<false>,
        kept: Some(shake::<true>),
        unreached: 0,
    },
    Library {
        name: "kmac256_frames",
        place: Place::Frames,
        pieces: Vec::new,
        wiped: kmac::<false>,
        kept: Some(kmac::<true>),
        unreached: 0,
    },
    Library {
        name: "keccak256_node_frames",
        place: Place::Frames,
        pieces: Vec::new,
        wiped: node::<false>,
        kept: Some(node::<true>),
        unreached: 0,
    },
    Library {
        name: "keccak_f1600_x2_frames",
        place: Place::Frames,
        pieces: Vec::new,
        wiped: frames_x2::<false>,
        kept: Some(frames_x2::<true>),
        unreached: 0,
    },
    Library {
        name: "keccak_f1600_x4_frames",
        place: Place::Frames,
        pieces: Vec::new,
        wiped: frames_x4::<false>,
        kept: Some(frames_x4::<true>),
        unreached: if cfg!(target_arch = "x86_64") { 8 } else { 0 },
    },
];

fn secret_input() -> [u8; INPUT_OCTETS] {
    key_octets::<INPUT_OCTETS>(&[SECRET; 8])
}

fn input_pieces() -> Vec<u64> {
    pieces_of(&secret_input()).collect()
}

fn squeezed_pieces() -> Vec<u64> {
    let mut block = [0; SHAKE256_RATE];
    shake256(&secret_input(), &mut block);
    pieces_of(&block).collect()
}

fn absorbing_sponge(key: &[u64; 8]) -> Shake256 {
    let mut input = key_octets::<INPUT_OCTETS>(key);
    let mut sponge = Shake256::new();
    sponge.update(&input);
    input.wipe();
    sponge
}

#[inline(never)]
fn absorbing(key: &[u64; 8]) -> u64 {
    black_box(&Box::new(absorbing_sponge(key)));
    0
}

#[inline(never)]
fn absorbing_kept(key: &[u64; 8]) -> u64 {
    black_box(&Box::new(ManuallyDrop::new(absorbing_sponge(key))));
    0
}

fn squeezing_sponge(key: &[u64; 8]) -> Shake256Reader {
    absorbing_sponge(key).finalize()
}

#[inline(never)]
fn squeezing(key: &[u64; 8]) -> u64 {
    black_box(&Box::new(squeezing_sponge(key)));
    0
}

#[inline(never)]
fn squeezing_kept(key: &[u64; 8]) -> u64 {
    black_box(&Box::new(ManuallyDrop::new(squeezing_sponge(key))));
    0
}

fn permuted_x2(sponge: &mut SpongeX2<SHAKE256_RATE>) {
    let mut blocks = [[0; SHAKE256_RATE]; 2];
    let [a, b] = &mut blocks;
    sponge.squeeze_blocks(a, b);
    blocks.wipe();
}

fn sponge_x2(key: &[u64; 8]) -> SpongeX2<SHAKE256_RATE> {
    let mut input = [0; INPUT_OCTETS];
    put_key(key, &mut input);
    let sponge = SpongeX2::absorb_final([&input, &input], Domain::SHAKE);
    input.wipe();
    sponge
}

#[inline(never)]
fn x2(key: &[u64; 8]) -> u64 {
    let mut sponge = Box::new(sponge_x2(key));
    permuted_x2(&mut sponge);
    black_box(&sponge);
    0
}

#[inline(never)]
fn x2_kept(key: &[u64; 8]) -> u64 {
    let mut sponge = Box::new(ManuallyDrop::new(sponge_x2(key)));
    permuted_x2(&mut sponge);
    black_box(&sponge);
    0
}

fn sponge_x4(key: &[u64; 8]) -> SpongeX4<SHAKE256_RATE> {
    let mut input = key_octets::<INPUT_OCTETS>(key);
    let sponge = SpongeX4::absorb_final([&input; 4], Domain::SHAKE);
    input.wipe();
    sponge
}

fn permuted_x4(sponge: &mut SpongeX4<SHAKE256_RATE>) {
    let mut blocks = [[0; SHAKE256_RATE]; 4];
    sponge.squeeze_blocks(&mut blocks);
    blocks.wipe();
}

#[inline(never)]
fn x4(key: &[u64; 8]) -> u64 {
    let mut sponge = Box::new(sponge_x4(key));
    permuted_x4(&mut sponge);
    black_box(&sponge);
    0
}

#[inline(never)]
fn x4_kept(key: &[u64; 8]) -> u64 {
    let mut sponge = Box::new(ManuallyDrop::new(sponge_x4(key)));
    permuted_x4(&mut sponge);
    black_box(&sponge);
    0
}

fn finish<const KEEP: bool, T: Wipe>(input: &mut [u8; INPUT_OCTETS], out: &mut T) {
    input.wipe();
    if KEEP {
        black_box(&out);
    } else {
        out.wipe();
    }
}

#[inline(never)]
fn shake<const KEEP: bool>(key: &[u64; 8]) -> u64 {
    let mut input = [0; INPUT_OCTETS];
    put_key(key, &mut input);
    let mut out = [0; SHAKE256_RATE];
    shake256(&input, &mut out);
    finish::<KEEP, _>(&mut input, &mut out);
    0
}

#[inline(never)]
fn kmac<const KEEP: bool>(key: &[u64; 8]) -> u64 {
    let mut input = [0; INPUT_OCTETS];
    put_key(key, &mut input);
    let mut out = [0; 32];
    kmac256(&input, b"residue", b"", &mut out);
    finish::<KEEP, _>(&mut input, &mut out);
    0
}

#[inline(never)]
fn node<const KEEP: bool>(key: &[u64; 8]) -> u64 {
    let mut input = [0; INPUT_OCTETS];
    put_key(key, &mut input);
    let mut out = keccak256(&input);
    finish::<KEEP, _>(&mut input, &mut out);
    0
}

#[inline(never)]
fn frames_x2<const KEEP: bool>(key: &[u64; 8]) -> u64 {
    let mut input = [0; INPUT_OCTETS];
    put_key(key, &mut input);
    let mut sponge = SpongeX2::<SHAKE256_RATE>::absorb_final([&input, &input], Domain::SHAKE);
    let mut blocks = [[0; SHAKE256_RATE]; 2];
    let [a, b] = &mut blocks;
    sponge.squeeze_blocks(a, b);
    finish::<KEEP, _>(&mut input, &mut blocks);
    0
}

#[inline(never)]
fn frames_x4<const KEEP: bool>(key: &[u64; 8]) -> u64 {
    let mut input = [0; INPUT_OCTETS];
    put_key(key, &mut input);
    let mut sponge = SpongeX4::<SHAKE256_RATE>::absorb_final([&input; 4], Domain::SHAKE);
    let mut blocks = [[0; SHAKE256_RATE]; 4];
    sponge.squeeze_blocks(&mut blocks);
    finish::<KEEP, _>(&mut input, &mut blocks);
    0
}
