use std::hint::black_box;

use anon_rpc_tor::crypt::{
    Body, ClientCrypt, SENDME_TAG_LEN, SendmeTag, TOR1_KEY_LEN, TOR1_MATERIAL_LEN, Tor1Layer,
};
use anon_rpc_tor::onion::crypt::{DIGEST_LEN, HsLayer, KEY_LEN, MATERIAL_LEN};

use crate::harness::{Budget, POOL, SplitMix, Tally, classes, pair, planted_eq};

const HOPS: usize = 3;
const RELAY: u8 = 3;
const CELL_BODY_LEN: usize = 509;
const DIGEST_START: usize = 5;
const DIGEST_END: usize = 9;

fn reversed<const N: usize>(material: &[u8; N], digest_len: usize, key_len: usize) -> [u8; N] {
    let (df, rest) = material.split_at(digest_len);
    let (db, rest) = rest.split_at(digest_len);
    let (kf, rest) = rest.split_at(key_len);
    let (kb, binding) = rest.split_at(key_len);
    let mut out = [0u8; N];
    let mut at = 0;
    for part in [db, df, kb, kf, binding] {
        out[at..at + part.len()].copy_from_slice(part);
        at += part.len();
    }
    out
}

pub trait Stack {
    const NAME: &'static str;
    type Keys: Copy;
    fn keys(rng: &mut SplitMix) -> Self::Keys;
    fn originate(keys: &Self::Keys, body: &mut Body) -> SendmeTag;
    fn reply(keys: &Self::Keys, body: &mut Body);
    fn receive(keys: &Self::Keys, body: &mut Body) -> Option<SendmeTag>;
}

pub struct Tor1;

type Path = [[u8; TOR1_MATERIAL_LEN]; HOPS];

fn tor1_stack(path: &Path, reverse: bool) -> ClientCrypt {
    let mut crypt = ClientCrypt::new();
    for material in path {
        let material = if reverse {
            reversed(material, SENDME_TAG_LEN, TOR1_KEY_LEN)
        } else {
            *material
        };
        crypt
            .push(Tor1Layer::new(&material).0)
            .expect("below HOPS_MAX");
    }
    crypt
}

impl Stack for Tor1 {
    const NAME: &'static str = "tor1 (3 hops)";
    type Keys = Path;

    fn keys(rng: &mut SplitMix) -> Path {
        [rng.array(), rng.array(), rng.array()]
    }

    fn originate(keys: &Path, body: &mut Body) -> SendmeTag {
        tor1_stack(keys, false)
            .encrypt(HOPS - 1, RELAY, body)
            .expect("the hop exists")
    }

    fn reply(keys: &Path, body: &mut Body) {
        tor1_stack(keys, true)
            .encrypt(HOPS - 1, RELAY, body)
            .expect("the hop exists");
    }

    fn receive(keys: &Path, body: &mut Body) -> Option<SendmeTag> {
        let (hop, tag) = tor1_stack(keys, false).decrypt(RELAY, body)?;
        assert_eq!(hop, HOPS - 1);
        Some(tag)
    }
}

pub struct Hs;

impl Stack for Hs {
    const NAME: &'static str = "onion-service hop";
    type Keys = [u8; MATERIAL_LEN];

    fn keys(rng: &mut SplitMix) -> Self::Keys {
        rng.array()
    }

    fn originate(keys: &Self::Keys, body: &mut Body) -> SendmeTag {
        SendmeTag::Digest(HsLayer::new(keys).0.originate(body))
    }

    fn reply(keys: &Self::Keys, body: &mut Body) {
        HsLayer::new(&reversed(keys, DIGEST_LEN, KEY_LEN))
            .0
            .originate(body);
    }

    fn receive(keys: &Self::Keys, body: &mut Body) -> Option<SendmeTag> {
        HsLayer::new(keys).0.decrypt(body).map(SendmeTag::Digest)
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Vary {
    Keys,
    Plaintext,
}

fn inputs<S: Stack>(rng: &mut SplitMix, vary: Vary) -> [Vec<(S::Keys, Body)>; 2] {
    let keys = S::keys(rng);
    let plain = rng.array::<CELL_BODY_LEN>();
    match vary {
        Vary::Keys => classes(keys, || S::keys(rng))
            .map(|class| class.into_iter().map(|keys| (keys, plain)).collect()),
        Vary::Plaintext => classes(plain, || rng.array())
            .map(|class| class.into_iter().map(|plain| (keys, plain)).collect()),
    }
}

fn originate<S: Stack>((keys, plain): &(S::Keys, Body)) -> Body {
    let mut body = *plain;
    black_box(S::originate(keys, &mut body));
    body
}

fn receive<S: Stack>((keys, cell): &(S::Keys, Body)) -> (Body, Option<SendmeTag>) {
    let mut body = *cell;
    let tag = S::receive(keys, &mut body);
    (body, tag)
}

pub fn originate_pair<S: Stack>(
    tally: &mut Tally,
    rng: &mut SplitMix,
    budget: Budget,
    name: &str,
    vary: Vary,
) {
    let what = if vary == Vary::Keys {
        "keys"
    } else {
        "plaintext"
    };
    let planted = format!("{} send, planted: fixed vs random {what}", S::NAME);
    let real = format!("{} send: fixed vs random {what}", S::NAME);
    let inputs = inputs::<S>(rng, vary);
    let fixed = originate::<S>(&inputs[0][0]);
    pair(
        tally,
        rng,
        budget,
        [name, &planted, &real],
        &inputs,
        originate::<S>,
        |_, cell| planted_eq(cell, &fixed),
    );
}

pub fn receive_pair<S: Stack>(
    tally: &mut Tally,
    rng: &mut SplitMix,
    budget: Budget,
    name: &str,
    vary: Vary,
) {
    let what = if vary == Vary::Keys {
        "keys"
    } else {
        "plaintext"
    };
    let planted = format!("{} receive, planted: fixed vs random {what}", S::NAME);
    let real = format!("{} receive: fixed vs random {what}", S::NAME);
    let inputs = inputs::<S>(rng, vary).map(|class| {
        class
            .into_iter()
            .map(|(keys, mut body)| {
                S::reply(&keys, &mut body);
                (keys, body)
            })
            .collect::<Vec<_>>()
    });
    let recognized = inputs
        .iter()
        .flatten()
        .all(|cell| receive::<S>(cell).1.is_some());
    assert!(recognized, "the relay's cells are recognized");
    let fixed = receive::<S>(&inputs[0][0]);
    pair(
        tally,
        rng,
        budget,
        [name, &planted, &real],
        &inputs,
        receive::<S>,
        |_, (body, tag)| match vary {
            Vary::Keys => planted_eq(
                tag.as_ref().map_or(&[], SendmeTag::as_slice),
                fixed.1.as_ref().map_or(&[], SendmeTag::as_slice),
            ),
            Vary::Plaintext => planted_eq(body, &fixed.0),
        },
    );
}

pub fn digest_pair<S: Stack>(tally: &mut Tally, rng: &mut SplitMix, budget: Budget, name: &str) {
    let planted = format!("{} receive, planted: digest wrong in octet 0 vs 3", S::NAME);
    let real = format!("{} receive: digest wrong in octet 0 vs 3", S::NAME);
    let keys = S::keys(rng);
    let mut cell = rng.array::<CELL_BODY_LEN>();
    S::reply(&keys, &mut cell);
    let (valid, tag) = receive::<S>(&(keys, cell));
    assert!(tag.is_some(), "the relay's cell is recognized");
    let mut forged = [cell; 2];
    forged[0][DIGEST_START] ^= 1;
    forged[1][DIGEST_END - 1] ^= 1;
    let inputs = forged.map(|cell| vec![(keys, cell); POOL]);
    let refused = inputs
        .iter()
        .flatten()
        .all(|cell| receive::<S>(cell).1.is_none());
    assert!(refused, "a changed digest is refused");
    let expected = &valid[DIGEST_START..DIGEST_END];
    pair(
        tally,
        rng,
        budget,
        [name, &planted, &real],
        &inputs,
        receive::<S>,
        |_, (body, _)| planted_eq(expected, &body[DIGEST_START..DIGEST_END]),
    );
}
