use std::collections::BTreeMap;
use std::fmt::Write as _;

use anon_rpc_tor::path::cbt::{Action, Cbt, SIGNIFICANT_HOP};
use anon_rpc_tor::path::guard::GuardSet;
use anon_rpc_tor::path::state::{decode_cbt, decode_guards, encode_cbt, encode_guards};

const VECTORS: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/vectors/");

fn read(name: &str) -> String {
    std::fs::read_to_string(format!("{VECTORS}{name}")).unwrap()
}

fn hex(text: &str) -> Vec<u8> {
    (0..text.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&text[i..i + 2], 16).unwrap())
        .collect()
}

fn optional(text: &str) -> Option<u64> {
    (text != "-").then(|| text.parse().unwrap())
}

fn history(fields: &BTreeMap<&str, &str>) -> Vec<u64> {
    let mut x: u64 = fields["seed"].parse().unwrap();
    let count: usize = fields["count"].parse().unwrap();
    let low: u64 = fields["low"].parse().unwrap();
    let spread: u64 = fields["spread"].parse().unwrap();
    (0..count)
        .map(|_| {
            x = x
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            let tail = x >> 54;
            low + tail * tail * spread / 1_048_576 + ((x >> 20) & 0xff)
        })
        .collect()
}

fn cbt(fields: &BTreeMap<&str, &str>) {
    let mut cbt = Cbt::default();
    for delay_ms in history(fields) {
        cbt.note_hop_completed(SIGNIFICANT_HOP, delay_ms, false);
    }
    let actions = [
        ("build3", Action::BuildCircuit { length: 3 }),
        ("build4", Action::BuildCircuit { length: 4 }),
        ("roundtrip2", Action::RoundTrip { length: 2 }),
    ];
    for (label, action) in actions {
        let timeouts = cbt.timeouts(action);
        let name = fields["name"];
        assert_eq!(
            timeouts.close_ms.to_string(),
            fields[format!("{label}_close").as_str()],
            "{name}"
        );
        assert_eq!(
            timeouts.abandon_ms.to_string(),
            fields[format!("{label}_abandon").as_str()],
            "{name}"
        );
    }
}

fn guards(expected: &[BTreeMap<&str, &str>], confirmed: &[&str]) -> GuardSet {
    let text = read("path_guards.state");
    let set = decode_guards(text.as_bytes()).unwrap();
    assert_eq!(set.sample().len(), expected.len());
    for (guard, fields) in set.sample().iter().zip(expected) {
        assert_eq!(guard.ids.ed25519.to_vec(), hex(fields["ed"]));
        assert_eq!(guard.ids.rsa.to_vec(), hex(fields["rsa"]));
        assert_eq!(guard.added_at_s, fields["added"].parse::<u64>().unwrap());
        assert_eq!(guard.confirmed_at_s, optional(fields["confirmed"]));
        assert_eq!(guard.unlisted_since_s, optional(fields["unlisted"]));
        let ([a, b, c, d], port) = guard.addrs.ipv4;
        assert_eq!(format!("{a}.{b}.{c}.{d}:{port}"), fields["v4"]);
        let v6 = guard.addrs.ipv6.map_or("-".to_string(), |(ip, port)| {
            let mut text = String::new();
            for byte in ip {
                write!(text, "{byte:02x}").unwrap();
            }
            write!(text, ":{port}").unwrap();
            text
        });
        assert_eq!(v6, fields["v6"]);
    }
    let order: Vec<Vec<u8>> = set.confirmed().iter().map(|ids| ids.rsa.to_vec()).collect();
    assert_eq!(
        order,
        confirmed.iter().map(|rsa| hex(rsa)).collect::<Vec<_>>()
    );
    assert_eq!(encode_guards(&set), text);
    set
}

fn cbt_state(fields: &BTreeMap<&str, &str>) {
    let text = read("path_cbt.state");
    let cbt = decode_cbt(text.as_bytes()).unwrap();
    let times: Vec<String> = cbt.times().map(|t| t.to_string()).collect();
    assert_eq!(times.join(","), fields["times"]);
    assert_eq!(encode_cbt(&cbt), text);
}

fn state_error(fields: &BTreeMap<&str, &str>) {
    let text = hex(fields["text"]);
    let error = match fields["kind"] {
        "guards" => decode_guards(&text).unwrap_err(),
        "cbt" => decode_cbt(&text).unwrap_err(),
        kind => panic!("unknown state kind {kind}"),
    };
    let shown: String = format!("{error:?}").chars().filter(|c| *c != ' ').collect();
    assert_eq!(shown, fields["error"], "{}", String::from_utf8_lossy(&text));
}

#[test]
fn path_matches_known_answers() {
    let text = read("path.txt");
    let mut counts = BTreeMap::new();
    let mut expected_guards = Vec::new();
    let mut confirmed = Vec::new();
    for line in text
        .lines()
        .filter(|l| !l.starts_with('#') && !l.is_empty())
    {
        let mut words = line.split(' ');
        let kind = words.next().unwrap();
        let fields: BTreeMap<&str, &str> = words.map(|w| w.split_once('=').unwrap()).collect();
        match kind {
            "cbt" => cbt(&fields),
            "guard" => expected_guards.push(fields),
            "confirmed" => confirmed.push(fields["rsa"]),
            "cbt_state" => cbt_state(&fields),
            "state_error" => state_error(&fields),
            _ => panic!("unknown kind {kind}"),
        }
        *counts.entry(kind).or_insert(0) += 1;
    }
    let set = guards(&expected_guards, &confirmed);
    assert_eq!(decode_guards(encode_guards(&set).as_bytes()).unwrap(), set);
    assert_eq!(
        counts,
        BTreeMap::from([
            ("cbt", 6),
            ("cbt_state", 1),
            ("confirmed", 2),
            ("guard", 3),
            ("state_error", 14),
        ])
    );
}

#[test]
fn largest_guard_state_round_trips() {
    let widest = u64::MAX;
    let mut text = String::from("anon-rpc-tor-guards 1\n");
    for i in 0..256u32 {
        let v6 = u128::MAX - u128::from(i);
        writeln!(
            text,
            "g {i:064x} {i:040x} {widest} {widest} {widest} 255.255.255.255:65535 {v6:032x}:65535"
        )
        .unwrap();
    }
    for i in 0..256u32 {
        writeln!(text, "c {i:064x} {i:040x}").unwrap();
    }
    let set = decode_guards(text.as_bytes()).unwrap();
    assert_eq!(encode_guards(&set), text);
}
