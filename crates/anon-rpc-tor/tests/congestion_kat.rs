use std::collections::BTreeMap;

use anon_rpc_tor::congestion::bucket::{NeverEnoughTokens, TokenBucket};
use anon_rpc_tor::congestion::flow::{
    StreamFlow, XonRate, encode_xoff, encode_xon, parse_xoff, parse_xon,
};
use anon_rpc_tor::congestion::negotiate::{accept_reply, request_message};
use anon_rpc_tor::congestion::params::{CircuitParams, NetParams, PathKind};
use anon_rpc_tor::congestion::rtt::{ClockStall, Rtt};
use anon_rpc_tor::congestion::vegas::{Signals, Vegas};
use anon_rpc_tor::congestion::window::Cwnd;
use anon_rpc_tor::congestion::{CcError, CongestionControl};
use anon_rpc_tor::crypt::SendmeTag;

fn read(name: &str) -> Vec<String> {
    let path = format!("{}/tests/vectors/{name}", env!("CARGO_MANIFEST_DIR"));
    std::fs::read_to_string(path)
        .unwrap()
        .lines()
        .filter(|line| !line.starts_with('#') && !line.is_empty())
        .map(str::to_owned)
        .collect()
}

fn hex(text: &str) -> Vec<u8> {
    (0..text.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&text[i..i + 2], 16).unwrap())
        .collect()
}

fn fields(text: &str) -> BTreeMap<&str, &str> {
    text.split_whitespace()
        .filter_map(|field| field.split_once('='))
        .collect()
}

fn num(fields: &BTreeMap<&str, &str>, key: &str) -> u64 {
    fields[key].parse().unwrap()
}

fn pairs(text: &str) -> Vec<(&str, i32)> {
    text.split_whitespace()
        .filter_map(|field| field.split_once('='))
        .map(|(name, value)| (name, value.parse().unwrap()))
        .collect()
}

fn circuit_params(line: &str) -> CircuitParams {
    let net = NetParams::from_pairs(&pairs(line.trim_start_matches("params"))).unwrap();
    CircuitParams::new(&net, PathKind::Exit)
}

#[test]
fn rtt_matches_c_tor() {
    let lines = read("congestion_rtt.txt");
    let params = circuit_params(&lines[0]);
    let mut rtt = Rtt::new(&params);
    for line in &lines[1..] {
        let f = fields(line);
        let mut cwnd = Cwnd::new(&params);
        cwnd.set(u32::try_from(num(&f, "cwnd")).unwrap());
        let stall = rtt.update(
            num(&f, "sent_us"),
            num(&f, "sendme_us"),
            num(&f, "slow_start") == 1,
            &cwnd,
        );
        assert_eq!(stall, ClockStall::NotDetected, "{line}");
        assert_eq!(rtt.us_last(), Some(num(&f, "last_us")), "{line}");
        assert_eq!(rtt.us_ewma(), Some(num(&f, "ewma_us")), "{line}");
        assert_eq!(rtt.us_min(), Some(num(&f, "min_us")), "{line}");
    }
    assert_eq!(lines.len(), 10);
}

#[test]
fn vegas_matches_c_tor() {
    let lines = read("congestion_vegas.txt");
    let params = circuit_params(&lines[0]);
    let mut state = None;
    let mut steps = 0;
    for line in &lines[1..] {
        if line.starts_with("run") {
            state = Some((Vegas::new(&params).unwrap(), Rtt::new(&params)));
            continue;
        }
        let (vegas, rtt) = state.as_mut().unwrap();
        let f = fields(line);
        let blocked = num(&f, "blocked") == 1;
        vegas.set_inflight_cells(u32::try_from(num(&f, "inflight")).unwrap());
        vegas.set_blocked_on_channel(blocked);
        let stall = rtt.update(
            num(&f, "sent_us"),
            num(&f, "sendme_us"),
            vegas.in_slow_start(),
            vegas.cwnd(),
        );
        let signals = Signals {
            channel_blocked: blocked,
            channel_outbound_cells: 0,
        };
        vegas.sendme_received(rtt, signals, stall);
        assert_eq!(rtt.us_ewma(), Some(num(&f, "ewma_us")), "{line}");
        assert_eq!(rtt.us_min(), Some(num(&f, "min_us")), "{line}");
        assert_eq!(u64::from(vegas.cwnd().get()), num(&f, "cwnd"), "{line}");
        assert_eq!(vegas.in_slow_start(), num(&f, "slow_start") == 1, "{line}");
        assert_eq!(vegas.cwnd().is_full(), num(&f, "full") == 1, "{line}");
        assert_eq!(
            vegas.blocked_on_channel(),
            num(&f, "blocked_after") == 1,
            "{line}"
        );
        steps += 1;
    }
    assert_eq!(steps, 60);
}

fn tag(counter: &mut u32) -> SendmeTag {
    *counter += 1;
    let mut tag = [0u8; 20];
    tag[..4].copy_from_slice(&counter.to_be_bytes());
    SendmeTag::Digest(tag)
}

fn sendme_v1(tag: &SendmeTag) -> Vec<u8> {
    anon_rpc_tor::relay::sendme(tag)
}

fn circuit_step(cc: &mut CongestionControl, counter: &mut u32, owed: &mut u64, step: &str) {
    let (step, err) = match step.split_once(" err=") {
        Some((step, err)) => (step, Some(err)),
        None => (step, None),
    };
    let (op, arg) = step.split_once(' ').unwrap();
    let result: Result<(), CcError> = match op {
        "send" => (0..arg.parse::<u32>().unwrap())
            .try_for_each(|_| cc.data_sent(&tag(counter), 0).map(|_| ())),
        "receive" => {
            for _ in 0..arg.parse::<u32>().unwrap() {
                *owed += u64::from(cc.data_received());
            }
            Ok(())
        }
        "sendme" => {
            let body = match arg {
                "oldest" => sendme_v1(
                    cc.expected()
                        .oldest()
                        .unwrap_or(&SendmeTag::Digest([0xff; 20])),
                ),
                "wrong" => sendme_v1(&SendmeTag::Digest([0xee; 20])),
                _ => Vec::new(),
            };
            cc.sendme_received(&body, Signals::default(), 0)
        }
        "window" => {
            assert_eq!(cc.fixed().unwrap().send_cells().to_string(), arg);
            Ok(())
        }
        "expected" => {
            assert_eq!(cc.expected().len().to_string(), arg);
            Ok(())
        }
        "sendmes" => {
            assert_eq!(owed.to_string(), arg);
            Ok(())
        }
        _ => panic!("unknown step {op}"),
    };
    match err {
        None => result.unwrap(),
        Some(err) => assert_eq!(format!("{:?}", result.unwrap_err()), err),
    }
}

fn stream_step(flow: &mut StreamFlow, owed: &mut u64, step: &str) {
    let (step, err) = match step.split_once(" err=") {
        Some((step, err)) => (step, Some(err)),
        None => (step, None),
    };
    let (op, arg) = step.split_once(' ').unwrap_or((step, ""));
    let result = match op {
        "send" => (0..arg.parse::<u32>().unwrap()).try_for_each(|_| flow.data_sent(498)),
        "receive" => {
            for _ in 0..arg.parse::<u32>().unwrap() {
                *owed += u64::from(flow.data_received());
            }
            Ok(())
        }
        "sendme" => flow.sendme_received(&[]),
        "xon" => flow.xon_received(&encode_xon(XonRate::Unlimited)),
        "xoff" => flow.xoff_received(&encode_xoff()),
        "window" => {
            assert_eq!(flow.send_window_cells().unwrap().to_string(), arg);
            Ok(())
        }
        "sendmes" => {
            assert_eq!(owed.to_string(), arg);
            Ok(())
        }
        _ => panic!("unknown step {op}"),
    };
    match err {
        None => result.unwrap(),
        Some(err) => assert_eq!(format!("{:?}", result.unwrap_err()), err),
    }
}

#[test]
fn windows_match_arti() {
    let lines = read("congestion_windows.txt");
    let params = circuit_params(&lines[0]);
    let mut runs = 0;
    for line in &lines[1..] {
        let (kind, steps) = line.split_once(' ').unwrap();
        let mut cc = CongestionControl::new(&params);
        let mut flow = StreamFlow::new(&cc, &params, 0);
        let (mut counter, mut owed) = (0, 0);
        for step in steps.split(" ; ") {
            match kind {
                "circuit" => circuit_step(&mut cc, &mut counter, &mut owed, step),
                _ => stream_step(&mut flow, &mut owed, step),
            }
        }
        runs += 1;
    }
    assert_eq!(runs, 11);
}

#[test]
fn mitigation_matches_arti() {
    let lines = read("congestion_mitigation.txt");
    let mut params = None;
    let mut runs = 0;
    for line in &lines {
        if line.starts_with("params") {
            params = Some(circuit_params(line));
            continue;
        }
        let params = params.as_ref().unwrap();
        let cc = CongestionControl::new(params);
        let mut flow = StreamFlow::new(&cc, params, 0);
        assert!(flow.uses_xon_xoff());
        for step in line.trim_start_matches("run ").split(" ; ") {
            let (op, arg) = step.split_once(' ').unwrap();
            if op == "sent" {
                let mut left: u32 = arg.parse().unwrap();
                while left > 0 {
                    let chunk = left.min(498);
                    flow.data_sent(u16::try_from(chunk).unwrap()).unwrap();
                    left -= chunk;
                }
                continue;
            }
            let result = match op {
                "xon" => flow.xon_received(&encode_xon(XonRate::Unlimited)),
                _ => flow.xoff_received(&encode_xoff()),
            };
            assert_eq!(result.is_ok(), arg == "ok", "{line}: {step}");
        }
        runs += 1;
    }
    assert_eq!(runs, 18);
}

fn bucket_step(bucket: &mut TokenBucket, step: &str) {
    let (op, rest) = step.split_once(' ').unwrap();
    let f = fields(rest);
    match op {
        "adjust" => bucket.adjust(num(&f, "now_us"), num(&f, "rate"), num(&f, "max")),
        "refill" => bucket.refill(num(&f, "now_us")),
        "drain" => assert!(bucket.drain(rest.parse().unwrap())),
        "expect" => {
            let checks = [("bytes", bucket.bytes()), ("max", bucket.bytes_max())];
            for (key, value) in checks {
                if f.contains_key(key) {
                    assert_eq!(value, num(&f, key), "{step}");
                }
            }
            if f.contains_key("rate") {
                assert_eq!(bucket.rate_bytes_per_s(), num(&f, "rate"), "{step}");
            }
        }
        "at" => {
            let (tokens, want) = rest.split_once(' ').unwrap();
            let got = bucket.tokens_available_at_us(tokens.parse().unwrap());
            let got = match got {
                Ok(at_us) => at_us.to_string(),
                Err(NeverEnoughTokens::ExceedsMax) => "ExceedsMax".to_owned(),
                Err(error) => format!("{error:?}"),
            };
            assert_eq!(got, want, "{step}");
        }
        _ => panic!("unknown step {op}"),
    }
}

#[test]
fn bucket_matches_arti() {
    let lines = read("congestion_bucket.txt");
    for line in &lines {
        let mut steps = line.split(" ; ");
        let f = fields(steps.next().unwrap());
        let mut bucket = TokenBucket::new(num(&f, "rate"), num(&f, "max"), num(&f, "now_us"));
        for step in steps {
            bucket_step(&mut bucket, step);
        }
    }
    assert_eq!(lines.len(), 9);
}

#[test]
fn negotiation_matches_arti() {
    let lines = read("congestion_negotiate.txt");
    let base = CircuitParams::new(&NetParams::DEFAULTS, PathKind::Exit);
    for line in &lines {
        let f = fields(line);
        let mut params = base;
        if f["cc"] == "0" {
            params.use_fixed_window();
        }
        let message = hex(f["message"]);
        if line.starts_with("request") {
            assert_eq!(request_message(&params), message, "{line}");
            continue;
        }
        match (accept_reply(&mut params, &message), f.get("err")) {
            (Ok(()), None) => {
                let want = num(&f, "sendme_inc");
                assert_eq!(u64::from(params.cwnd().sendme_inc_cells), want, "{line}");
            }
            (Err(error), Some(err)) => assert!(format!("{error:?}").starts_with(err), "{line}"),
            (result, _) => panic!("{line}: {result:?}"),
        }
    }
    assert_eq!(lines.len(), 20);
}

#[test]
fn flow_messages_match_arti() {
    let lines = read("congestion_flow.txt");
    for line in &lines {
        let (kind, rest) = line.split_once(' ').unwrap();
        let f = fields(rest);
        let message = hex(f["message"]);
        let rate = f.get("rate").map(|rate| match *rate {
            "unlimited" => XonRate::Unlimited,
            value => XonRate::Limited(value.parse().unwrap()),
        });
        let outcome = match kind {
            "xon" => {
                assert_eq!(encode_xon(rate.unwrap()).to_vec(), message, "{line}");
                parse_xon(&message).map(Some)
            }
            "xoff" => {
                assert_eq!(encode_xoff().to_vec(), message, "{line}");
                parse_xoff(&message).map(|()| None)
            }
            "xon-parse" => parse_xon(&message).map(Some),
            _ => parse_xoff(&message).map(|()| None),
        };
        match (outcome, f.get("err")) {
            (Ok(parsed), None) => assert_eq!(parsed, rate, "{line}"),
            (Err(error), Some(err)) => assert!(format!("{error:?}").starts_with(err), "{line}"),
            (result, _) => panic!("{line}: {result:?}"),
        }
    }
    assert_eq!(lines.len(), 11);
}

#[test]
fn params_match_arti() {
    let lines = read("congestion_params.txt");
    let defaults = NetParams::from_pairs(&[]).unwrap();
    for (name, value) in pairs(lines[0].trim_start_matches("defaults")) {
        assert_eq!(defaults.get(name), Some(value), "{name}");
    }
    for line in &lines[1..] {
        let (input, want) = line.trim_start_matches("line").split_once("=>").unwrap();
        let params = NetParams::from_pairs(&pairs(input)).unwrap();
        for (name, value) in pairs(want) {
            assert_eq!(params.get(name), Some(value), "{line}: {name}");
        }
    }
    assert_eq!(lines.len(), 9);
}
