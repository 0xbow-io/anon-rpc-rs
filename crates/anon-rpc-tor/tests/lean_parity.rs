use anon_rpc_tor::path::cbt::{Action, Cbt};
use anon_rpc_tor::path::params::NetParams;
use anon_rpc_tor::path::relay::{Bandwidth, Flags, Relay};
use anon_rpc_tor::path::weights::{WeightRole, Weights};

const PARITY: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/lean/parity/");

fn read(name: &str) -> String {
    std::fs::read_to_string(format!("{PARITY}{name}")).unwrap()
}

fn number<T: std::str::FromStr>(text: &str) -> T
where
    T::Err: std::fmt::Debug,
{
    text.parse().unwrap()
}

fn role(text: &str) -> WeightRole {
    match text {
        "guard" => WeightRole::Guard,
        "middle" => WeightRole::Middle,
        "exit" => WeightRole::Exit,
        "begindir" => WeightRole::BeginDir,
        "hsintro" => WeightRole::HsIntro,
        "hsrend" => WeightRole::HsRend,
        "unweighted" => WeightRole::Unweighted,
        _ => panic!("unknown role {text}"),
    }
}

fn relay(text: &str) -> Relay<'static> {
    let fields: Vec<&str> = text.split(':').collect();
    let [flags, value, measured] = fields.as_slice() else {
        panic!("bad relay {text}");
    };
    Relay {
        rsa_id: [0; 20],
        ipv4: [0; 4],
        or_port: 0,
        ipv6: None,
        flags: Flags(number(flags)),
        dir_cache_protocol: false,
        bandwidth: Bandwidth {
            value: number(value),
            measured: *measured == "1",
        },
        microdesc: None,
    }
}

fn weight(fields: &[&str]) -> String {
    let [scale, pairs, role_name, relays] = fields else {
        panic!("bad weight vector");
    };
    let pairs: Vec<(&str, i32)> = if *pairs == "-" {
        Vec::new()
    } else {
        pairs
            .split(',')
            .map(|pair| {
                let (name, value) = pair.split_once('=').unwrap();
                (name, number(value))
            })
            .collect()
    };
    let relays: Vec<Relay<'static>> = if *relays == "-" {
        Vec::new()
    } else {
        relays.split(',').map(relay).collect()
    };
    let weights = Weights::new(&relays, &pairs, number(scale)).unwrap();
    let role = role(role_name);
    relays
        .iter()
        .map(|relay| weights.weight(relay, role).to_string())
        .collect::<Vec<_>>()
        .join(" ")
}

fn history(seed: u64, count: usize, low: u64, spread: u64) -> Vec<u32> {
    let mut x = seed;
    (0..count)
        .map(|_| {
            x = x
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            let tail = x >> 54;
            let time = low + tail * tail * spread / 1_048_576 + ((x >> 20) & 0xff);
            u32::try_from(time).unwrap_or(u32::MAX)
        })
        .collect()
}

fn action(text: &str) -> Action {
    let (kind, rest) = text.split_at(1);
    match kind {
        "b" => Action::BuildCircuit { length: number(rest) },
        "r" => Action::RoundTrip { length: number(rest) },
        "o" => Action::OneWay { length: number(rest) },
        "e" => {
            let (initial, last) = rest.split_once('.').unwrap();
            Action::ExtendCircuit {
                initial: number(initial),
                last: number(last),
            }
        }
        _ => panic!("unknown action {text}"),
    }
}

fn cbt(fields: &[&str]) -> String {
    let [seed, count, low, spread, modes, min_circs, quantile, close, min_ms, disabled, action_name] =
        fields
    else {
        panic!("bad cbt vector");
    };
    let times = history(number(seed), number(count), number(low), number(spread));
    let mut cbt = Cbt::from_times(&times).unwrap();
    let mut params = NetParams::default().cbt;
    params.xm_modes = number(modes);
    params.min_circs = number(min_circs);
    params.timeout_quantile_pct = number(quantile);
    params.abandon_quantile_pct = number(close);
    params.min_timeout_ms = number(min_ms);
    params.learning_disabled = *disabled == "1";
    cbt.update_params(&params);
    let timeouts = cbt.timeouts(action(action_name));
    format!("{} {}", timeouts.close_ms, timeouts.abandon_ms)
}

#[test]
fn crate_matches_lean_model() {
    let vectors = read("vectors.txt");
    let expected = read("expected.txt");
    let mut expected = expected.lines();
    for (number, line) in vectors.lines().enumerate() {
        let fields: Vec<&str> = line.split(' ').collect();
        let got = match fields.split_first() {
            Some((&"weight", rest)) => weight(rest),
            Some((&"cbt", rest)) => cbt(rest),
            _ => panic!("unknown vector {line}"),
        };
        assert_eq!(Some(got.as_str()), expected.next(), "vector {}: {line}", number + 1);
    }
    assert_eq!(expected.next(), None, "expected.txt has more lines than vectors.txt");
}
