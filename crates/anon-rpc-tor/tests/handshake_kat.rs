use std::collections::BTreeMap;

use anon_rpc_tor::handshake::{FastClient, Ntor3Client, Ntor3Key, NtorClient, NtorKey};

fn hex(text: &str) -> Vec<u8> {
    (0..text.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&text[i..i + 2], 16).unwrap())
        .collect()
}

fn array<const N: usize>(fields: &BTreeMap<&str, &str>, key: &str) -> [u8; N] {
    hex(fields[key]).try_into().unwrap()
}

fn ntor(fields: &BTreeMap<&str, &str>) {
    let relay = NtorKey {
        rsa_id: array(fields, "id"),
        onion_key: array(fields, "b"),
    };
    let (client, onionskin) = NtorClient::start(relay, array(fields, "x"));
    assert_eq!(onionskin.to_vec(), hex(fields["client"]));
    let keys = hex(fields["keys"]);
    let mut out = vec![0; keys.len()];
    client.finish(&hex(fields["server"]), &mut out).unwrap();
    assert_eq!(out, keys);
    let (client, _) = NtorClient::start(relay, array(fields, "x"));
    let mut forged = hex(fields["server"]);
    forged[40] ^= 1;
    assert!(client.finish(&forged, &mut out).is_err());
}

fn ntor3(fields: &BTreeMap<&str, &str>) {
    let relay = Ntor3Key {
        ed_id: array(fields, "id"),
        onion_key: x25519::x25519_base(&array(fields, "b_secret")),
    };
    let verification = hex(fields["verification"]);
    let mut onionskin = Vec::new();
    let client = Ntor3Client::start(
        relay,
        array(fields, "x"),
        &hex(fields["message"]),
        &verification,
        &mut onionskin,
    )
    .unwrap();
    assert_eq!(onionskin, hex(fields["client"]));
    let mut reply = Vec::new();
    let mut reader = client
        .finish(&hex(fields["server"]), &verification, &mut reply)
        .unwrap();
    assert_eq!(reply, hex(fields["reply"]));
    let keys = hex(fields["keys"]);
    let mut out = vec![0; keys.len()];
    reader.squeeze(&mut out);
    assert_eq!(out, keys);
}

fn fast(fields: &BTreeMap<&str, &str>) {
    let (client, onionskin) = FastClient::start(array(fields, "x"));
    assert_eq!(onionskin.to_vec(), hex(fields["x"]));
    let keys = hex(fields["keys"]);
    let mut out = vec![0; keys.len()];
    client.finish(&hex(fields["server"]), &mut out).unwrap();
    assert_eq!(out, keys);
}

#[test]
fn handshakes_match_known_answers() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/vectors/handshake.txt");
    let text = std::fs::read_to_string(path).unwrap();
    let mut counts = BTreeMap::new();
    for line in text
        .lines()
        .filter(|l| !l.starts_with('#') && !l.is_empty())
    {
        let mut words = line.split(' ');
        let kind = words.next().unwrap();
        let fields: BTreeMap<&str, &str> = words.map(|w| w.split_once('=').unwrap()).collect();
        match kind {
            "ntor" => ntor(&fields),
            "ntor3" => ntor3(&fields),
            "fast" => fast(&fields),
            _ => panic!("unknown kind {kind}"),
        }
        *counts.entry(kind).or_insert(0) += 1;
    }
    assert_eq!(
        counts,
        BTreeMap::from([("fast", 2), ("ntor", 1), ("ntor3", 1)])
    );
}
