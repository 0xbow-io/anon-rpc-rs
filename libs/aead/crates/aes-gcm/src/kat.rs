use alloc::vec::Vec;

use crate::aes::{self, Aes, Block, bitsliced};
use crate::gcm::Gcm;
use crate::ghash::{self, Ghash};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Backends {
    Portable,
    Detected,
}

fn ghash_backend(which: Backends) -> ghash::Backend {
    match which {
        Backends::Portable => ghash::Backend::Portable,
        Backends::Detected => ghash::Backend::detect(),
    }
}

fn aes_backend(which: Backends, key: &[u8]) -> aes::Backend {
    match which {
        Backends::Detected if key.len() != 24 => aes::Backend::detect(),
        _ => aes::Backend::Portable,
    }
}

fn gcm(which: Backends, key: &[u8]) -> Gcm {
    Gcm::new(key, aes_backend(which, key), ghash_backend(which))
}

pub fn accelerated() -> bool {
    aes_backend(Backends::Detected, &[0; 16]) != aes::Backend::Portable
        && aes_backend(Backends::Detected, &[0; 32]) != aes::Backend::Portable
        && ghash_backend(Backends::Detected) != ghash::Backend::Portable
}

#[expect(
    clippy::indexing_slicing,
    reason = "only the known-answer vectors call it, with inputs that keep every index in bounds"
)]
pub fn aes_sbox() -> [u8; 256] {
    let mut out = [0u8; 256];
    for quarter in 0..4 {
        let mut blocks = [[0u8; 16]; 4];
        for (k, block) in blocks.iter_mut().enumerate() {
            for (j, octet) in block.iter_mut().enumerate() {
                #[expect(
                    clippy::expect_used,
                    reason = "`quarter` and `k` are below 4 and `j` below 16"
                )]
                let value = u8::try_from(64 * quarter + 16 * k + j).expect("below 256");
                *octet = value;
            }
        }
        let mut q = bitsliced::pack(&blocks);
        bitsliced::sub_bytes(&mut q);
        let blocks = bitsliced::unpack(&q);
        for (k, block) in blocks.iter().enumerate() {
            out[64 * quarter + 16 * k..64 * quarter + 16 * k + 16].copy_from_slice(block);
        }
    }
    out
}

pub fn aes_rcon() -> [u8; 10] {
    aes::RCON
}

#[expect(
    clippy::indexing_slicing,
    reason = "only the known-answer vectors call it, with inputs that keep every index in bounds"
)]
pub fn aes_key_expansion(key: &[u8]) -> Vec<[u8; 4]> {
    let (_, nr) = aes::parameters(key.len());
    aes::key_expansion(key)[..4 * (nr + 1)].to_vec()
}

pub fn aes_encrypt(which: Backends, key: &[u8], block: &Block) -> Block {
    let aes = Aes::new(key, aes_backend(which, key));
    let mut out = *block;
    aes.encrypt1(&mut out);
    out
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Step {
    Start,
    SBox,
    SRow,
    MCol,
}

#[expect(
    clippy::indexing_slicing,
    reason = "only the known-answer vectors call it, with inputs that keep every index in bounds"
)]
pub fn aes_trace(key: &[u8], input: &Block, round: usize, step: Step) -> Block {
    let aes = Aes::new(key, aes::Backend::Portable);
    let keys = aes.round_keys();
    let pack_key = |i: usize| bitsliced::pack(&[keys[i]; 4]);
    let mut q = bitsliced::pack(&[*input; 4]);
    bitsliced::add_round_key(&mut q, &pack_key(0));
    for r in 1..round {
        bitsliced::sub_bytes(&mut q);
        bitsliced::shift_rows(&mut q);
        bitsliced::mix_columns(&mut q);
        bitsliced::add_round_key(&mut q, &pack_key(r));
    }
    if step != Step::Start {
        bitsliced::sub_bytes(&mut q);
    }
    if matches!(step, Step::SRow | Step::MCol) {
        bitsliced::shift_rows(&mut q);
    }
    if step == Step::MCol {
        bitsliced::mix_columns(&mut q);
    }
    bitsliced::unpack(&q)[0]
}

#[expect(
    clippy::indexing_slicing,
    reason = "only the known-answer vectors call it, with inputs that keep every index in bounds"
)]
pub fn aes_finish(key: &[u8], state: &Block, round: usize, step: Step) -> Block {
    let aes = Aes::new(key, aes::Backend::Portable);
    let keys = aes.round_keys();
    let nr = aes.rounds();
    assert!((1..=nr).contains(&round), "a round of the cipher");
    let pack_key = |i: usize| bitsliced::pack(&[keys[i]; 4]);
    let mut q = bitsliced::pack(&[*state; 4]);
    let mut r = round;
    let mut at = step;
    // Bound: each pass moves one step on, and `r` grows by one per round up to `nr`.
    loop {
        match at {
            Step::Start => {
                bitsliced::sub_bytes(&mut q);
                at = Step::SBox;
            }
            Step::SBox => {
                bitsliced::shift_rows(&mut q);
                at = Step::SRow;
            }
            Step::SRow if r == nr => {
                bitsliced::add_round_key(&mut q, &pack_key(nr));
                return bitsliced::unpack(&q)[0];
            }
            Step::SRow => {
                bitsliced::mix_columns(&mut q);
                at = Step::MCol;
            }
            Step::MCol => {
                bitsliced::add_round_key(&mut q, &pack_key(r));
                r += 1;
                at = Step::Start;
            }
        }
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "only the known-answer vectors call it, with inputs that keep every index in bounds"
)]
pub fn aes_round_keys(key: &[u8]) -> Vec<Block> {
    let aes = Aes::new(key, aes::Backend::Portable);
    aes.round_keys()[..=aes.rounds()].to_vec()
}

pub fn ghash(which: Backends, h: &Block, x: &[u8]) -> Option<Block> {
    if x.is_empty() || !x.len().is_multiple_of(16) {
        return None;
    }
    let key = ghash::Key::new(h, ghash_backend(which));
    let mut hash = Ghash::new(&key);
    hash.padded(x);
    Some(hash.finish())
}

pub fn gcm_h(which: Backends, key: &[u8]) -> Block {
    let mut h = [0u8; 16];
    gcm(which, key).aes().encrypt1(&mut h);
    h
}

fn iv_supported(iv: &[u8]) -> bool {
    !iv.is_empty() && iv.len() as u64 <= crate::gcm::A_MAX
}

pub fn gcm_j0(which: Backends, key: &[u8], iv: &[u8]) -> Option<Block> {
    iv_supported(iv).then(|| gcm(which, key).j0(iv))
}

const TAG_LENGTHS: [usize; 7] = [128, 120, 112, 104, 96, 64, 32];

#[expect(
    clippy::indexing_slicing,
    reason = "only the known-answer vectors call it, with inputs that keep every index in bounds"
)]
pub fn gcm_ae(
    which: Backends,
    key: &[u8],
    t: usize,
    iv: &[u8],
    pt: &[u8],
    aad: &[u8],
) -> Option<Vec<u8>> {
    if !TAG_LENGTHS.contains(&t) || !iv_supported(iv) {
        return None;
    }
    let gcm = gcm(which, key);
    let j0 = gcm.j0(iv);
    let mut out = pt.to_vec();
    let tag = gcm.seal(&j0, aad, &mut out).ok()?;
    out.extend_from_slice(&tag[..t / 8]);
    Some(out)
}

#[expect(
    clippy::indexing_slicing,
    reason = "only the known-answer vectors call it, with inputs that keep every index in bounds"
)]
pub fn gcm_ad(
    which: Backends,
    key: &[u8],
    t: usize,
    iv: &[u8],
    ct: &[u8],
    aad: &[u8],
    tag: &[u8],
) -> Option<Vec<u8>> {
    if !TAG_LENGTHS.contains(&t) || !iv_supported(iv) || 8 * tag.len() != t {
        return None;
    }
    let gcm = gcm(which, key);
    let j0 = gcm.j0(iv);
    let mut expected = [0u8; 16];
    expected[..tag.len()].copy_from_slice(tag);
    let mut out = ct.to_vec();
    gcm.open(&j0, aad, &mut out, &expected, tag.len()).ok()?;
    Some(out)
}
