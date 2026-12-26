#![no_main]

#[path = "path_bytes.rs"]
#[expect(
    dead_code,
    reason = "this target draws Arti's shuffle and compares sets, not streams"
)]
mod bytes;
#[path = "path_net.rs"]
mod net;

use std::collections::BTreeSet;
use std::time::{Duration, Instant};

use anon_rpc_tor::onion::choose::RetryTime;
use anon_rpc_tor::onion::hsdir::{self, ConsensusTimes, HsDirRing, SharedRandom};
use anon_rpc_tor::onion::rend;
use anon_rpc_tor::path::relay::RelayIds;
use anon_rpc_tor::path::select::Directory;
use bytes::{Bytes, rng_pair};
use libfuzzer_sys::fuzz_target;
use net::Net;
use tor_bytes::Reader;
use tor_error::{LooseCmpRetryTime, RetryTime as ArtiRetryTime};
use tor_hscrypto::pk::HsBlindId;
use tor_linkspec::decode::Strictness;
use tor_linkspec::{EncodedLinkSpec, HasRelayIds as _, OwnedChanTargetBuilder};
use tor_llcrypto::pk::curve25519;
use tor_netdoc::doc::netstatus::{SharedRandStatus, SharedRandStatuses};

const VALID_AFTER_BASE_S: u64 = 1_798_000_000 - 1_798_000_000 % 3_600;
const HOUR_S: u64 = 3_600;
const PERIOD_HOURS: u64 = 48;
const RETRY_MS_MAX: u64 = 4;

fuzz_target!(|data: &[u8]| {
    let mut b = Bytes(data);
    match b.u8() % 3 {
        0 => hsdirs(&mut b),
        1 => intro_lookup(&mut b),
        _ => retry_order(&mut b),
    }
});

fn status(value: [u8; 32]) -> SharedRandStatus {
    SharedRandStatus {
        n_reveals: 9,
        value: value.into(),
        timestamp: None,
        __non_exhaustive: (),
    }
}

fn hsdirs(b: &mut Bytes<'_>) {
    let valid_after_s = VALID_AFTER_BASE_S + u64::from(b.u8()) % PERIOD_HOURS * HOUR_S;
    let mut net = Net::pick(b, valid_after_s);
    let current = [b.u8(); 32];
    let previous = [b.u8(); 32];
    let which = b.u8();
    let current = (which & 1 == 0).then_some(current);
    let previous = (which & 2 == 0).then_some(previous);
    net.shared_random = Some(SharedRandStatuses {
        shared_rand_previous_value: previous.map(status),
        shared_rand_current_value: current.map(status),
        __non_exhaustive: (),
    });
    let n_replicas = i32::from(b.u8() % 4);
    let spread = i32::from(b.u8() % 6);
    net.params.push(("hsdir_n_replicas", n_replicas));
    net.params.push(("hsdir_spread_fetch", spread));
    let Some(netdir) = net.arti() else {
        return;
    };
    let blinded = [b.u8(); 32];
    let (_, mut arti_rng) = rng_pair(&b.seed());
    let period = netdir.hs_time_period();
    let arti: Vec<[u8; 32]> = netdir
        .hs_dirs_download(HsBlindId::from(blinded), period, &mut arti_rng)
        .expect("the current ring's period")
        .iter()
        .map(|relay| {
            let ed = relay.ed_identity().expect("ring relays have ed ids");
            <[u8; 32]>::try_from(ed.as_bytes()).expect("32 bytes")
        })
        .collect();
    let ours = ours_hsdirs(&net, current, previous, n_replicas, spread, &blinded);
    assert_eq!(ours.len(), arti.len(), "fetch sets differ in size");
    let ours: BTreeSet<[u8; 32]> = ours.into_iter().collect();
    let arti: BTreeSet<[u8; 32]> = arti.into_iter().collect();
    assert_eq!(ours, arti);
}

fn ours_hsdirs(
    net: &Net,
    current: Option<[u8; 32]>,
    previous: Option<[u8; 32]>,
    n_replicas: i32,
    spread: i32,
    blinded: &[u8; 32],
) -> Vec<[u8; 32]> {
    let times = ConsensusTimes {
        valid_after_s: net.valid_after_s,
        fresh_until_s: net.valid_after_s + HOUR_S,
    };
    let srv = |value: Option<[u8; 32]>| {
        value.map(|value| SharedRandom {
            value,
            timestamp_s: None,
        })
    };
    let params = hsdir::params(
        &times,
        hsdir::interval_minutes(None),
        srv(current),
        srv(previous),
    )
    .expect("the harness consensus names a time period");
    let relays = net.relays();
    let dir = Directory::new(&relays, &net.weights, &net.params, net.valid_after_s)
        .expect("the harness builds distinct identities");
    let ids = hsdir::ring_members(&dir);
    let ring = HsDirRing::new(params, &ids).expect("few relays");
    ring.fetch_order(
        blinded,
        hsdir::n_replicas(Some(n_replicas)),
        hsdir::spread_fetch(Some(spread)),
    )
    .into_iter()
    .map(|position| ids[usize::try_from(position).expect("fits")])
    .collect()
}

fn retry(b: &mut Bytes<'_>, base: Instant) -> (RetryTime, ArtiRetryTime) {
    let ms = u64::from(b.u8()) % RETRY_MS_MAX;
    match b.u8() % 5 {
        0 => (RetryTime::Immediate, ArtiRetryTime::Immediate),
        1 => (RetryTime::AfterWaiting, ArtiRetryTime::AfterWaiting),
        2 => (
            RetryTime::AfterMs(ms),
            ArtiRetryTime::After(Duration::from_millis(ms)),
        ),
        3 => (
            RetryTime::AtMs(ms),
            ArtiRetryTime::At(base + Duration::from_millis(ms)),
        ),
        _ => (RetryTime::Never, ArtiRetryTime::Never),
    }
}

#[expect(
    clippy::disallowed_methods,
    reason = "std builds no fixed Instant; the comparison reads only offsets from it"
)]
fn retry_order(b: &mut Bytes<'_>) {
    let base = Instant::now();
    let (ours_a, arti_a) = retry(b, base);
    let (ours_b, arti_b) = retry(b, base);
    assert_eq!(
        ours_a.cmp(&ours_b),
        LooseCmpRetryTime::from(arti_a).cmp(&LooseCmpRetryTime::from(arti_b)),
        "{ours_a:?} against {ours_b:?}"
    );
}

fn pick_id<const N: usize>(b: &mut Bytes<'_>, listed: &[[u8; N]]) -> [u8; N] {
    let pick = b.u8();
    match listed.get(usize::from(pick % 64)) {
        Some(id) => *id,
        None => [pick; N],
    }
}

fn link_specifiers(b: &mut Bytes<'_>, ed: [u8; 32], rsa: [u8; 20]) -> Vec<u8> {
    let mut items: Vec<Vec<u8>> = vec![
        [vec![0, 6, 10, 0, 0, 1], 9001u16.to_be_bytes().to_vec()].concat(),
        [vec![2, 20], rsa.to_vec()].concat(),
        [vec![3, 32], ed.to_vec()].concat(),
    ];
    let shape = b.u8();
    if shape & 1 != 0 {
        items.reverse();
    }
    if shape & 2 != 0 {
        items.remove(usize::from(shape >> 2) % items.len());
    }
    let count = u8::try_from(items.len()).expect("three at most");
    let mut out = vec![count];
    for item in items {
        out.extend(item);
    }
    out
}

fn intro_lookup(b: &mut Bytes<'_>) {
    let net = Net::pick(b, VALID_AFTER_BASE_S);
    let Some(netdir) = net.arti() else {
        return;
    };
    let relays = net.relays();
    let dir = Directory::new(&relays, &net.weights, &net.params, net.valid_after_s)
        .expect("the harness builds distinct identities");
    let eds: Vec<[u8; 32]> = net.specs.iter().map(|spec| spec.ed).collect();
    let rsas: Vec<[u8; 20]> = net.specs.iter().map(|spec| spec.rsa).collect();
    let ed = pick_id(b, &eds);
    let rsa = pick_id(b, &rsas);
    let bytes = link_specifiers(b, ed, rsa);
    let ours = rend::intro_target(&bytes).map(|target| {
        dir.lookup(&RelayIds {
            ed25519: target.ed_id,
            rsa: target.rsa_id,
        })
        .map(|listed| {
            listed
                .and_then(|index| relays.relays().get(index))
                .map(|relay| relay.rsa_id)
        })
    });
    let mut reader = Reader::from_slice(&bytes);
    let specifiers: Result<Vec<EncodedLinkSpec>, _> = reader.take_u8().and_then(|count| {
        let specifiers = reader.extract_n(usize::from(count))?;
        reader.should_be_exhausted()?;
        Ok(specifiers)
    });
    let key = curve25519::PublicKey::from([9; 32]);
    let arti_target = specifiers
        .as_ref()
        .ok()
        .map(|specifiers| netdir.circ_target_from_verbatim_linkspecs(specifiers, &key));
    let arti_listed = specifiers.ok().and_then(|specifiers| {
        let target =
            OwnedChanTargetBuilder::from_encoded_linkspecs(Strictness::Standard, &specifiers)
                .ok()?
                .build()
                .ok()?;
        Some(netdir.by_ids_detailed(&target))
    });
    let ours_ok = matches!(ours, Ok(Ok(_)));
    let arti_ok = matches!(arti_target, Some(Ok(_)));
    assert_eq!(ours_ok, arti_ok, "{ours:?}");
    if let (Ok(Ok(ours)), Some(Ok(arti))) = (ours, arti_listed) {
        let arti = arti.map(|relay| {
            <[u8; 20]>::try_from(
                relay
                    .rsa_identity()
                    .expect("relays have RSA ids")
                    .as_bytes(),
            )
            .expect("20 bytes")
        });
        assert_eq!(ours, arti);
    }
}
