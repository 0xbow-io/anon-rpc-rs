use keccak_kmac as ours;
use sha3::Digest as _;
use shake::{ExtendableOutput as _, Update as _, XofReader as _};
use tiny_keccak::{Hasher as _, IntoXof as _, Xof as _};

use crate::{CHECKS, Counts, Input, agree, incumbent, same, spec};

const F1600: usize = 0;
const P1600: usize = 1;
const F1600_X2: usize = 2;
const F1600_X4: usize = 3;
const SHA3: usize = 4;
const KECCAK256: usize = 5;
const SHAKE: usize = 6;
const SHAKE_BLOCKS: usize = 7;
const CSHAKE: usize = 8;
const KMAC: usize = 9;
const KMACXOF: usize = 10;
const SPONGE_X2: usize = 11;
const SPONGE_X4: usize = 12;
const SPONGE_GENERIC: usize = 13;

const SHAKE128_RATE: usize = 168;
const SHAKE256_RATE: usize = 136;
const RATES: [usize; 5] = [72, 104, 136, 144, 168];

pub(crate) fn state_from(bytes: &[u8], salt: u8) -> ours::State {
    let mut state = [0u64; 25];
    for (i, lane) in state.iter_mut().enumerate() {
        let mut lane_bytes = [salt; 8];
        for (k, byte) in lane_bytes.iter_mut().enumerate() {
            if !bytes.is_empty() {
                *byte ^= bytes[(8 * i + k) % bytes.len()];
            }
        }
        *lane = u64::from_le_bytes(lane_bytes);
    }
    state
}

pub(crate) fn le(state: &ours::State) -> Vec<u8> {
    state.iter().flat_map(|lane| lane.to_le_bytes()).collect()
}

pub(crate) fn rustcrypto_f1600(state: &mut ours::State) {
    keccak::Keccak::new().with_f1600(|f| f(state));
}

fn rustcrypto_p1600(state: &mut ours::State, rounds: usize) {
    macro_rules! rounds {
        ($($n:literal)*) => {
            match rounds {
                $($n => keccak::Keccak::new().with_p1600::<$n>(|f| f(state)),)*
                _ => panic!("rounds {rounds} outside 1 to 24"),
            }
        };
    }
    rounds!(1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24);
}

pub(crate) fn permutations(input: &Input<'_>, counts: &mut Counts) {
    let s = state_from(input.message, 0);
    let mut dispatched = s;
    ours::keccak_f1600(&mut dispatched);
    let mut portable = s;
    ours::keccak_f1600_portable(&mut portable);
    let (mut rc, mut tiny, mut inc, mut inc_portable) = (s, s, s, s);
    rustcrypto_f1600(&mut rc);
    tiny_keccak::keccakf(&mut tiny);
    incumbent::keccak_f1600(&mut inc);
    incumbent::keccak_f1600_portable(&mut inc_portable);
    for (oracle, theirs) in [
        ("the portable permutation", &portable),
        ("keccak", &rc),
        ("tiny-keccak", &tiny),
        ("the incumbent", &inc),
        ("the incumbent's portable permutation", &inc_portable),
    ] {
        agree(F1600, oracle, &le(&dispatched), &le(theirs));
    }
    counts.evaluate(F1600);
    counts.absorb(&le(&dispatched));

    let mut p = s;
    ours::keccak_p1600(&mut p, input.rounds);
    let mut theirs = s;
    rustcrypto_p1600(&mut theirs, input.rounds);
    agree(P1600, "keccak", &le(&p), &le(&theirs));
    counts.evaluate(P1600);
    counts.absorb(&le(&p));

    multi_permutations(input, counts);
}

fn multi_permutations(input: &Input<'_>, counts: &mut Counts) {
    let states: [ours::State; 4] = core::array::from_fn(|k| {
        state_from(input.message, u8::try_from(k).expect("below 4") * 0x55)
    });
    let portable = states.map(|mut s| {
        ours::keccak_f1600_portable(&mut s);
        s
    });
    let (mut a, mut b) = (states[0], states[1]);
    ours::x2::keccak_f1600_x2(&mut a, &mut b);
    let (mut ia, mut ib) = (states[0], states[1]);
    incumbent::x2::keccak_f1600_x2(&mut ia, &mut ib);
    let pair = [le(&a), le(&b)].concat();
    agree(
        F1600_X2,
        "the portable permutation",
        &pair,
        &[le(&portable[0]), le(&portable[1])].concat(),
    );
    agree(
        F1600_X2,
        "the incumbent",
        &pair,
        &[le(&ia), le(&ib)].concat(),
    );
    counts.evaluate(F1600_X2);
    counts.absorb(&pair);

    let mut four = states;
    ours::x4::keccak_f1600_x4(&mut four);
    for (k, state) in four.iter().enumerate() {
        agree(
            F1600_X4,
            "the portable permutation",
            &le(state),
            &le(&portable[k]),
        );
        counts.absorb(&le(state));
    }
    counts.evaluate(F1600_X4);
}

macro_rules! fixed {
    ($counts:ident, $input:ident, $check:expr, $ours:ty, $one_shot:path, $rc:ty, $tiny:expr) => {{
        let message = $input.message;
        let mut split = <$ours>::new();
        split.update(&message[..$input.split]);
        split.update(&message[$input.split..]);
        let split = split.finalize();
        agree($check, "the one-call function", &split, &$one_shot(message));
        agree($check, "sha3", &split, &<$rc>::digest(message));
        let mut tiny = $tiny;
        tiny.update(message);
        let mut theirs = vec![0u8; split.len()];
        tiny.finalize(&mut theirs);
        agree($check, "tiny-keccak", &split, &theirs);
        $counts.absorb(&split);
        split
    }};
}

pub(crate) fn fixed_hashes(input: &Input<'_>, counts: &mut Counts) {
    let m = input.message;
    fixed!(
        counts,
        input,
        SHA3,
        ours::Sha3_224,
        ours::sha3_224,
        sha3::Sha3_224,
        tiny_keccak::Sha3::v224()
    );
    let d256 = fixed!(
        counts,
        input,
        SHA3,
        ours::Sha3_256,
        ours::sha3_256,
        sha3::Sha3_256,
        tiny_keccak::Sha3::v256()
    );
    agree(SHA3, "the incumbent", &d256, &incumbent::sha3_256(m));
    fixed!(
        counts,
        input,
        SHA3,
        ours::Sha3_384,
        ours::sha3_384,
        sha3::Sha3_384,
        tiny_keccak::Sha3::v384()
    );
    let d512 = fixed!(
        counts,
        input,
        SHA3,
        ours::Sha3_512,
        ours::sha3_512,
        sha3::Sha3_512,
        tiny_keccak::Sha3::v512()
    );
    agree(SHA3, "the incumbent", &d512, &incumbent::sha3_512(m));
    counts.evaluate(SHA3);
    fixed!(
        counts,
        input,
        KECCAK256,
        ours::Keccak256,
        ours::keccak256,
        sha3::Keccak256,
        tiny_keccak::Keccak::v256()
    );
    let node = &le(&state_from(m, 0x3c))[..64];
    let mut sponge = ours::Keccak256::new();
    sponge.update(node);
    let sponge = sponge.finalize();
    agree(KECCAK256, "the sponge", &ours::keccak256(node), &sponge);
    agree(
        KECCAK256,
        "sha3",
        &ours::keccak256(node),
        &sha3::Keccak256::digest(node),
    );
    counts.evaluate(KECCAK256);
}

pub(crate) fn chunked(out: &mut [u8], chunk: usize, mut squeeze: impl FnMut(&mut [u8])) {
    for piece in out.chunks_mut(chunk) {
        squeeze(piece);
    }
}

macro_rules! shake {
    ($counts:ident, $input:ident, $ours:ty, $rc:ty, $tiny:expr, $inc:ty, $inc_fn:path) => {{
        let (m, len) = ($input.message, $input.out_len);
        let mut absorber = <$ours>::new();
        absorber.update(&m[..$input.split]);
        absorber.update(&m[$input.split..]);
        let mut reader = absorber.finalize();
        let mut got = vec![0u8; len];
        chunked(&mut got, $input.chunk, |piece| reader.squeeze(piece));
        let mut theirs = vec![0u8; len];
        let mut rc = <$rc>::default();
        rc.update(m);
        rc.finalize_xof().read(&mut theirs);
        agree(SHAKE, "shake", &got, &theirs);
        let mut tiny = $tiny;
        tiny.update(m);
        tiny.squeeze(&mut theirs);
        agree(SHAKE, "tiny-keccak", &got, &theirs);
        $inc_fn(m, &mut theirs);
        agree(SHAKE, "the incumbent", &got, &theirs);
        let mut inc = <$inc>::new();
        inc.update(m);
        let mut inc = inc.finalize();
        chunked(&mut theirs, $input.chunk, |piece| inc.squeeze(piece));
        agree(SHAKE, "the incumbent read in pieces", &got, &theirs);
        $counts.absorb(&got);
        got
    }};
}

pub(crate) fn xofs(input: &Input<'_>, counts: &mut Counts) {
    let s128 = shake!(
        counts,
        input,
        ours::Shake128,
        shake::Shake128,
        tiny_keccak::Shake::v128(),
        incumbent::Shake128,
        incumbent::shake128
    );
    let s256 = shake!(
        counts,
        input,
        ours::Shake256,
        shake::Shake256,
        tiny_keccak::Shake::v256(),
        incumbent::Shake256,
        incumbent::shake256
    );
    counts.evaluate(SHAKE);

    let blocks = input.out_len / SHAKE128_RATE + 1;
    let mut absorber = ours::Shake128::new();
    absorber.update(input.message);
    let mut reader = absorber.finalize();
    let mut inc = incumbent::Shake128::new();
    inc.update(input.message);
    let mut inc = inc.finalize();
    let mut stream = vec![0u8; blocks * SHAKE128_RATE];
    shake128_oracle(input.message, &mut stream);
    for (k, expected) in stream.as_chunks::<SHAKE128_RATE>().0.iter().enumerate() {
        let mut block = [0u8; SHAKE128_RATE];
        reader.squeeze_block(&mut block);
        agree(SHAKE_BLOCKS, "shake", &block, expected);
        let mut theirs = [0u8; SHAKE128_RATE];
        inc.squeeze_block(&mut theirs);
        agree(SHAKE_BLOCKS, "the incumbent", &block, &theirs);
        if k == 0 {
            agree(
                SHAKE_BLOCKS,
                "the byte stream",
                &block[..s128.len().min(SHAKE128_RATE)],
                &s128[..s128.len().min(SHAKE128_RATE)],
            );
        }
    }
    counts.evaluate(SHAKE_BLOCKS);
    let _ = s256;
}

pub(crate) fn shake128_oracle(message: &[u8], out: &mut [u8]) {
    let mut rc = shake::Shake128::default();
    rc.update(message);
    rc.finalize_xof().read(out);
}

const SPEC_KMAC: &str = "SP 800-185's KMAC over tiny-keccak's cSHAKE";

fn tiny_keccak_kmac(
    check: usize,
    rate: usize,
    key_len: usize,
    ours: &[u8],
    theirs: &[u8],
    counts: &mut Counts,
) {
    if spec::tiny_keccak_pads_twice(rate, key_len) && !ours.is_empty() {
        assert!(
            !same(ours, theirs),
            "tiny-keccak's {} pads a full bytepad block twice",
            CHECKS[check]
        );
        counts.oracle_defects += 1;
    } else {
        agree(check, "tiny-keccak", ours, theirs);
    }
}

pub(crate) fn sp800_185(input: &Input<'_>, counts: &mut Counts) {
    let Input {
        name,
        customization: custom,
        message: m,
        split,
        out_len,
        chunk,
        ..
    } = *input;
    macro_rules! cshake {
        ($ours:ty, $tiny:expr) => {{
            let mut absorber = <$ours>::new(name, custom);
            absorber.update(&m[..split]);
            absorber.update(&m[split..]);
            let mut reader = absorber.finalize();
            let mut got = vec![0u8; out_len];
            chunked(&mut got, chunk, |piece| reader.squeeze(piece));
            let mut tiny = $tiny;
            tiny.update(m);
            let mut theirs = vec![0u8; out_len];
            tiny.squeeze(&mut theirs);
            agree(CSHAKE, "tiny-keccak", &got, &theirs);
            counts.absorb(&got);
        }};
    }
    cshake!(ours::CShake128, tiny_keccak::CShake::v128(name, custom));
    cshake!(ours::CShake256, tiny_keccak::CShake::v256(name, custom));
    counts.evaluate(CSHAKE);
    kmacs(input, counts);
}

fn kmacs(input: &Input<'_>, counts: &mut Counts) {
    let Input {
        customization: custom,
        key,
        message: m,
        split,
        out_len,
        chunk,
        ..
    } = *input;
    macro_rules! kmac {
        ($ours:ty, $one_shot:path, $xof:path, $rate:expr, $tiny:path) => {{
            let mut mac = <$ours>::new(key, custom);
            mac.update(&m[..split]);
            mac.update(&m[split..]);
            let mut got = vec![0u8; out_len];
            mac.clone().finalize_into(&mut got);
            let mut theirs = vec![0u8; out_len];
            spec::kmac($rate, key, m, custom, false, &mut theirs);
            agree(KMAC, SPEC_KMAC, &got, &theirs);
            let mut tiny = $tiny(key, custom);
            tiny.update(m);
            tiny.clone().finalize(&mut theirs);
            tiny_keccak_kmac(KMAC, $rate, key.len(), &got, &theirs, counts);
            $one_shot(key, m, custom, &mut theirs);
            agree(KMAC, "the one-call function", &got, &theirs);
            counts.absorb(&got);

            let mut reader = mac.finalize_xof();
            chunked(&mut got, chunk, |piece| reader.squeeze(piece));
            spec::kmac($rate, key, m, custom, true, &mut theirs);
            agree(KMACXOF, SPEC_KMAC, &got, &theirs);
            tiny.into_xof().squeeze(&mut theirs);
            tiny_keccak_kmac(KMACXOF, $rate, key.len(), &got, &theirs, counts);
            $xof(key, m, custom, &mut theirs);
            agree(KMACXOF, "the one-call function", &got, &theirs);
            counts.absorb(&got);
        }};
    }
    kmac!(
        ours::Kmac128,
        ours::kmac128,
        ours::kmacxof128,
        spec::KMAC128_RATE,
        tiny_keccak::Kmac::v128
    );
    kmac!(
        ours::Kmac256,
        ours::kmac256,
        ours::kmacxof256,
        spec::KMAC256_RATE,
        tiny_keccak::Kmac::v256
    );
    counts.evaluate(KMAC);
    counts.evaluate(KMACXOF);
}

fn prefixes<'a>(input: &Input<'a>, rate: usize) -> [&'a [u8]; 4] {
    let m = input.message;
    core::array::from_fn(|k| {
        let from = (input.split + 37 * k).min(m.len());
        let rest = &m[from..];
        &rest[..rest.len().min(rate - 1 - (k * input.chunk) % rate)]
    })
}

pub(crate) fn multi_sponges(input: &Input<'_>, counts: &mut Counts) {
    let p = prefixes(input, SHAKE128_RATE);
    let mut x2 =
        ours::x2::SpongeX2::<SHAKE128_RATE>::absorb_final([p[0], p[1]], ours::Domain::SHAKE);
    let mut inc =
        incumbent::x2::SpongeX2::<SHAKE128_RATE>::absorb_final([p[0], p[1]], incumbent::SHAKE_DS);
    let mut streams = [vec![0u8; 2 * SHAKE128_RATE], vec![0u8; 2 * SHAKE128_RATE]];
    shake128_oracle(p[0], &mut streams[0]);
    shake128_oracle(p[1], &mut streams[1]);
    for block in 0..2 {
        let mut ours_blocks = [[0u8; SHAKE128_RATE]; 2];
        let [a, b] = &mut ours_blocks;
        x2.squeeze_blocks(a, b);
        let mut inc_blocks = [[0u8; SHAKE128_RATE]; 2];
        let [ia, ib] = &mut inc_blocks;
        inc.squeeze_blocks(ia, ib);
        for lane in 0..2 {
            let expected = &streams[lane][block * SHAKE128_RATE..(block + 1) * SHAKE128_RATE];
            agree(SPONGE_X2, "shake", &ours_blocks[lane], expected);
            agree(
                SPONGE_X2,
                "the incumbent",
                &ours_blocks[lane],
                &inc_blocks[lane],
            );
            counts.absorb(&ours_blocks[lane]);
        }
    }
    counts.evaluate(SPONGE_X2);

    let p = prefixes(input, SHAKE256_RATE);
    let mut x4 = ours::x4::SpongeX4::<SHAKE256_RATE>::absorb_final(p, ours::Domain::SHAKE);
    let mut blocks = [[0u8; SHAKE256_RATE]; 4];
    x4.squeeze_blocks(&mut blocks);
    for (lane, block) in blocks.iter().enumerate() {
        let mut expected = [0u8; SHAKE256_RATE];
        let mut rc = shake::Shake256::default();
        rc.update(p[lane]);
        rc.finalize_xof().read(&mut expected);
        agree(SPONGE_X4, "shake", block, &expected);
        counts.absorb(block);
    }
    counts.evaluate(SPONGE_X4);

    generic_sponge(input, counts);
}

fn generic_sponge(input: &Input<'_>, counts: &mut Counts) {
    let byte = u8::try_from(input.chunk).expect("chunk is below 256");
    let Some(domain) = ours::Domain::new(byte) else {
        assert!(
            byte == 0 || byte >= 0x80,
            "Domain::new refuses only 0 and 0x80 up"
        );
        return;
    };
    assert!(byte != 0 && byte < 0x80, "Domain::new accepts 1 to 0x7f");
    let rate = RATES[input.split % RATES.len()];
    let mut got = vec![0u8; input.out_len];
    macro_rules! at_rate {
        ($($r:literal)*) => {
            match rate {
                $($r => {
                    let mut sponge = ours::Absorbing::<$r>::new();
                    sponge.absorb(&input.message[..input.split]);
                    sponge.absorb(&input.message[input.split..]);
                    let mut reader = sponge.finalize(domain);
                    chunked(&mut got, input.chunk, |piece| reader.squeeze(piece));
                })*
                _ => unreachable!("RATES holds only these"),
            }
        };
    }
    at_rate!(72 104 136 144 168);
    let theirs = reference_sponge(rate, input.message, byte, input.out_len);
    agree(
        SPONGE_GENERIC,
        "a byte-level sponge over keccak",
        &got,
        &theirs,
    );
    counts.absorb(&got);
    counts.evaluate(SPONGE_GENERIC);
}

pub(crate) fn reference_sponge(rate: usize, message: &[u8], domain: u8, len: usize) -> Vec<u8> {
    let mut state = [0u8; 200];
    let permute = |state: &mut [u8; 200]| {
        let mut lanes = [0u64; 25];
        for (lane, bytes) in lanes.iter_mut().zip(state.as_chunks::<8>().0) {
            *lane = u64::from_le_bytes(*bytes);
        }
        rustcrypto_f1600(&mut lanes);
        state.copy_from_slice(&le(&lanes));
    };
    let mut blocks = message.chunks_exact(rate);
    for block in blocks.by_ref() {
        for (s, b) in state.iter_mut().zip(block) {
            *s ^= b;
        }
        permute(&mut state);
    }
    let rest = blocks.remainder();
    for (s, b) in state.iter_mut().zip(rest) {
        *s ^= b;
    }
    state[rest.len()] ^= domain;
    state[rate - 1] ^= 0x80;
    #[expect(
        clippy::disallowed_methods,
        reason = "`len` is an input's output length, below OUT_MAX"
    )]
    let mut out = Vec::with_capacity(len);
    while out.len() < len {
        permute(&mut state);
        let take = rate.min(len - out.len());
        out.extend_from_slice(&state[..take]);
    }
    out
}
