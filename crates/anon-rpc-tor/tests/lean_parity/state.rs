use std::fmt::Write;

use anon_rpc_tor::congestion::params::{NetParams, ParamsError};
use anon_rpc_tor::path::guard::{Guard, GuardSetError};
use anon_rpc_tor::path::state::{StateError, decode_cbt, decode_guards};

fn unhex(text: &str) -> Vec<u8> {
    assert_eq!(text.len() % 2, 0, "odd hex length");
    (0..text.len())
        .step_by(2)
        .map(|at| u8::from_str_radix(&text[at..at + 2], 16).unwrap())
        .collect()
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().fold(String::new(), |mut text, byte| {
        write!(text, "{byte:02x}").unwrap();
        text
    })
}

fn joined(items: &[String]) -> String {
    if items.is_empty() {
        "-".to_owned()
    } else {
        items.join(",")
    }
}

fn opt(value: Option<u64>) -> String {
    value.map_or_else(|| "-".to_owned(), |value| value.to_string())
}

fn error(error: StateError) -> String {
    match error {
        StateError::TooLong => "too-long".to_owned(),
        StateError::MissingFinalNewline => "missing-newline".to_owned(),
        StateError::BadHeader => "bad-header".to_owned(),
        StateError::TooManyLines => "too-many-lines".to_owned(),
        StateError::BadLine { line } => format!("bad-line {line}"),
        StateError::UnknownConfirmed { line } => format!("unknown-confirmed {line}"),
        StateError::DuplicateConfirmed { line } => format!("duplicate-confirmed {line}"),
        StateError::Guards(GuardSetError::TooManyGuards) => "too-many-guards".to_owned(),
        StateError::Guards(GuardSetError::OverlappingIds) => "overlapping-ids".to_owned(),
    }
}

fn guard(guard: &Guard) -> String {
    let (octets, port) = guard.addrs.ipv4;
    let v4: Vec<String> = octets.iter().map(u8::to_string).collect();
    let v6 = guard.addrs.ipv6.map_or_else(
        || "-".to_owned(),
        |(ip, port)| format!("{}/{port}", hex(&ip)),
    );
    format!(
        "{}:{}:{}:{}:{}:{}:{port}:{v6}",
        hex(&guard.ids.ed25519),
        hex(&guard.ids.rsa),
        guard.added_at_s,
        opt(guard.confirmed_at_s),
        opt(guard.unlisted_since_s),
        v4.join("."),
    )
}

fn guards(input: &[u8]) -> String {
    match decode_guards(input) {
        Ok(set) => {
            let sample: Vec<String> = set.sample().iter().map(guard).collect();
            let positions: Vec<String> = set
                .confirmed()
                .iter()
                .map(|ids| {
                    let at = set.sample().iter().position(|g| g.ids == *ids).unwrap();
                    at.to_string()
                })
                .collect();
            format!("ok {} {}", joined(&sample), joined(&positions))
        }
        Err(e) => error(e),
    }
}

fn cbt(input: &[u8]) -> String {
    match decode_cbt(input) {
        Ok(cbt) => {
            let times: Vec<String> = cbt.times().map(|t| t.to_string()).collect();
            format!("ok {}", joined(&times))
        }
        Err(e) => error(e),
    }
}

fn params(pairs: &str, names: &str) -> String {
    let pairs: Vec<(&str, i32)> = if pairs == "-" {
        Vec::new()
    } else {
        pairs
            .split(',')
            .map(|pair| {
                let (name, value) = pair.split_once('=').unwrap();
                (name, value.parse().unwrap())
            })
            .collect()
    };
    match NetParams::from_pairs(&pairs) {
        Ok(net) => {
            let got: Vec<String> = names
                .split(',')
                .map(|name| {
                    net.get(name)
                        .map_or_else(|| "-".to_owned(), |v| v.to_string())
                })
                .collect();
            format!("ok {}", joined(&got))
        }
        Err(ParamsError::TooManyParams) => "too-many".to_owned(),
    }
}

pub fn run(kind: &str, rest: &[&str]) -> Option<String> {
    let result = match (kind, rest) {
        ("state-guards", [field]) => guards(&unhex(field)),
        ("state-cbt", [field]) => cbt(&unhex(field)),
        ("params", [pairs, names]) => params(pairs, names),
        _ => return None,
    };
    Some(format!("{kind} {result}"))
}
