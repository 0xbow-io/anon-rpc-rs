use std::collections::BTreeMap;

use anon_rpc_tor::onion::address::{AddressError, OnionAddress};
use anon_rpc_tor::onion::desc::{DescError, decode};
use anon_rpc_tor::onion::hsdir::{
    ConsensusTimes, HsDirParams, HsDirRing, SharedRandom, disaster_srv, params, relay_index,
    service_index,
};
use anon_rpc_tor::onion::inner::Inner;
use anon_rpc_tor::onion::keys::{Blinded, TimePeriod, blind, blinding_factor};
use anon_rpc_tor::onion::ntor::{HsNtorClient, ServiceKeys, hs_mac};

type Fields<'a> = BTreeMap<&'a str, &'a str>;

fn hex(text: &str) -> Vec<u8> {
    (0..text.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&text[i..i + 2], 16).unwrap())
        .collect()
}

fn array<const N: usize>(fields: &Fields<'_>, key: &str) -> [u8; N] {
    hex(fields[key]).try_into().unwrap()
}

fn number<T: std::str::FromStr>(fields: &Fields<'_>, key: &str) -> T
where
    T::Err: std::fmt::Debug,
{
    fields[key].parse().unwrap()
}

fn period(fields: &Fields<'_>) -> TimePeriod {
    TimePeriod {
        interval_num: number(fields, "interval"),
        length_minutes: number(fields, "length_minutes"),
        offset_s: 43_200,
    }
}

fn vector_file(name: &str) -> String {
    let path = format!("{}/tests/vectors/onion/{name}", env!("CARGO_MANIFEST_DIR"));
    std::fs::read_to_string(path).unwrap()
}

fn address(fields: &Fields<'_>) {
    let parsed = OnionAddress::parse(fields["name"]).unwrap();
    assert_eq!(parsed.identity, array::<32>(fields, "identity"));
    assert_eq!(OnionAddress::from_host(fields["name"]), Ok(parsed));
    assert_eq!(parsed.to_name(), fields["name"].to_ascii_lowercase());
}

fn address_error(fields: &Fields<'_>) {
    let error = OnionAddress::parse(fields["name"]).unwrap_err();
    let expected = match fields["error"] {
        "NotOnion" => AddressError::NotOnion,
        "Base32" => AddressError::Base32,
        "Length" => AddressError::Length,
        "Version" => AddressError::Version(4),
        "Checksum" => AddressError::Checksum,
        "Subdomain" => AddressError::Subdomain,
        other => panic!("unknown error {other}"),
    };
    assert_eq!(error, expected);
}

fn time_period(fields: &Fields<'_>) {
    let found = TimePeriod::at(
        number(fields, "when_s"),
        number(fields, "length_minutes"),
        number(fields, "offset_s"),
    )
    .unwrap();
    assert_eq!(found.interval_num, number::<u64>(fields, "interval"));
}

fn blinding(fields: &Fields<'_>) {
    let identity = array::<32>(fields, "identity");
    let period = period(fields);
    if let Some(factor) = fields.get("factor") {
        assert_eq!(blinding_factor(&identity, &period).to_vec(), hex(factor));
    }
    let blinded = blind(&identity, &period).unwrap();
    assert_eq!(blinded.key, array::<32>(fields, "blinded"));
    assert_eq!(blinded.subcredential, array::<32>(fields, "subcredential"));
}

fn ring_params(fields: &Fields<'_>, srv: [u8; 32]) -> HsDirParams {
    HsDirParams {
        period: period(fields),
        shared_random: srv,
        srv_start_s: 0,
        srv_end_s: 0,
    }
}

fn disaster(fields: &Fields<'_>) {
    assert_eq!(disaster_srv(&period(fields)), array::<32>(fields, "srv"));
}

fn index(fields: &Fields<'_>) {
    let params = ring_params(fields, array(fields, "srv"));
    let replica = number(fields, "replica");
    let found = service_index(&array(fields, "blinded"), replica, &params);
    assert_eq!(found, array::<32>(fields, "service_index"));
    let found = relay_index(&array(fields, "ed"), &params);
    assert_eq!(found, array::<32>(fields, "relay_index"));
}

fn ring(fields: &Fields<'_>) {
    let relays: Vec<[u8; 32]> = fields["relays"]
        .split(',')
        .map(|relay| hex(relay).try_into().unwrap())
        .collect();
    let ring = HsDirRing::new(ring_params(fields, array(fields, "srv")), &relays).unwrap();
    let found = ring.fetch_order(
        &array(fields, "blinded"),
        number(fields, "n_replicas"),
        number(fields, "spread"),
    );
    let expected: Vec<u32> = fields["order"]
        .split(',')
        .map(|i| i.parse().unwrap())
        .collect();
    assert_eq!(found, expected);
}

fn shared_random(fields: &Fields<'_>, which: &str) -> SharedRandom {
    SharedRandom {
        value: array(fields, which),
        timestamp_s: fields
            .get(format!("{which}_ts").as_str())
            .map(|ts| ts.parse().unwrap()),
    }
}

fn hsdir_params(fields: &Fields<'_>) {
    let times = ConsensusTimes {
        valid_after_s: number(fields, "valid_after_s"),
        fresh_until_s: number(fields, "fresh_until_s"),
    };
    let found = params(
        &times,
        number(fields, "interval_minutes"),
        Some(shared_random(fields, "current")),
        Some(shared_random(fields, "previous")),
    )
    .unwrap();
    assert_eq!(found.period.interval_num, number::<u64>(fields, "interval"));
    assert_eq!(found.shared_random, array::<32>(fields, "srv"));
    assert_eq!(found.srv_start_s, number::<u64>(fields, "srv_start_s"));
    assert_eq!(found.srv_end_s, number::<u64>(fields, "srv_end_s"));
}

fn mac(fields: &Fields<'_>) {
    let found = hs_mac(&hex(fields["key"]), &[&hex(fields["message"])]);
    assert_eq!(found.to_vec(), hex(fields["mac"]));
}

fn hs_ntor(fields: &Fields<'_>) {
    let service = ServiceKeys {
        enc_key: array(fields, "enc_key"),
        auth_key: array(fields, "auth_key"),
        subcredential: array(fields, "subcredential"),
    };
    let client = HsNtorClient::start(service, array(fields, "x"));
    let header = hex(fields["header"]);
    let mut cell = header.clone();
    let sent = client.encrypt(&header, &hex(fields["plaintext"]), &mut cell);
    assert_eq!(cell, hex(fields["introduce1"]));
    let mut seed = hex(fields["key_seed"]);
    seed.extend_from_slice(b"tor-hs-ntor-curve25519-sha3-256-1:hs_key_expand");
    let mut expected = [0u8; 128];
    keccak_kmac::shake256(&seed, &mut expected);
    let mut reply = hex(fields["reply"]);
    let mut keys = [0u8; 128];
    sent.finish(&reply).unwrap().squeeze(&mut keys);
    assert_eq!(keys, expected);
    reply[40] ^= 1;
    let client = HsNtorClient::start(service, array(fields, "x"));
    let sent = client.encrypt(&header, &hex(fields["plaintext"]), &mut Vec::new());
    assert!(sent.finish(&reply).is_err());
}

fn descriptor(fields: &Fields<'_>) {
    let text = vector_file(fields["file"]);
    let blinded = Blinded {
        key: array(fields, "blinded"),
        subcredential: array(fields, "subcredential"),
    };
    let found = decode(
        text.as_bytes(),
        &blinded,
        number(fields, "now_s"),
        number(fields, "sendme_inc"),
    );
    match fields["result"] {
        "ok" => {
            let found = found.unwrap();
            assert_eq!(
                found.lifetime_minutes,
                number::<u16>(fields, "lifetime_minutes")
            );
            assert_eq!(found.revision, number::<u64>(fields, "revision"));
            assert_eq!(
                found.intro_points.len(),
                number::<usize>(fields, "intro_points")
            );
            assert_eq!(
                found.intro_points[0].onion_key,
                array::<32>(fields, "onion_key")
            );
            assert!(!found.single_onion_service);
        }
        "WrongBlindedKey" => assert_eq!(found, Err(DescError::WrongBlindedKey)),
        "MissingClientAuth" => assert_eq!(found, Err(DescError::MissingClientAuth)),
        other => panic!("unknown result {other}"),
    }
}

fn inner(fields: &Fields<'_>) {
    let text = vector_file(fields["file"]);
    let found = Inner::parse(&text).unwrap();
    assert_eq!(
        found.intro_points.len(),
        number::<usize>(fields, "intro_points")
    );
    assert!(found.certs_verify());
    let (header, _) = text.split_once("\nintroduction-point").unwrap();
    assert!(Inner::parse(&format!("{header}\n")).is_err());
}

#[test]
fn onion_client_matches_known_answers() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/vectors/onion.txt");
    let text = std::fs::read_to_string(path).unwrap();
    let mut counts = BTreeMap::new();
    for line in text
        .lines()
        .filter(|l| !l.starts_with('#') && !l.is_empty())
    {
        let mut words = line.split(' ');
        let kind = words.next().unwrap();
        let fields: Fields<'_> = words.map(|w| w.split_once('=').unwrap()).collect();
        match kind {
            "address" => address(&fields),
            "address_error" => address_error(&fields),
            "period" => time_period(&fields),
            "blind" => blinding(&fields),
            "disaster" => disaster(&fields),
            "index" => index(&fields),
            "params" => hsdir_params(&fields),
            "ring" => ring(&fields),
            "hs_mac" => mac(&fields),
            "hs_ntor" => hs_ntor(&fields),
            "descriptor" => descriptor(&fields),
            "inner" => inner(&fields),
            _ => panic!("unknown kind {kind}"),
        }
        *counts.entry(kind).or_insert(0) += 1;
    }
    assert_eq!(
        counts,
        BTreeMap::from([
            ("address", 2),
            ("address_error", 6),
            ("blind", 2),
            ("descriptor", 3),
            ("disaster", 1),
            ("hs_mac", 3),
            ("hs_ntor", 1),
            ("index", 1),
            ("inner", 1),
            ("params", 2),
            ("period", 4),
            ("ring", 1),
        ])
    );
}
