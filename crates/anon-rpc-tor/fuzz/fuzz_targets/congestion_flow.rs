#![no_main]

use std::num::NonZeroU32;
use std::panic::{self, AssertUnwindSafe};

use anon_rpc_tor::congestion::CongestionControl;
use anon_rpc_tor::congestion::bucket::Admission;
use anon_rpc_tor::congestion::flow::{StreamFlow, XonRate, encode_xoff, encode_xon};
use anon_rpc_tor::congestion::params::{CircuitParams, NetParams, PathKind};
use anon_rpc_tor_cc_oracle::driver::{self, Clock, Flow};
use libfuzzer_sys::fuzz_target;

pub const STEPS_MAX: usize = 4096;
pub const PAYLOAD_MAX_BYTES: u16 = 498;
pub const NAMES: [&str; 4] = ["cc_xoff_client", "cc_xoff_exit", "cc_xon_rate", "cc_alg"];

struct Input<'a> {
    data: &'a [u8],
}

impl Input<'_> {
    fn u8(&mut self) -> Option<u8> {
        let (&first, rest) = self.data.split_first()?;
        self.data = rest;
        Some(first)
    }

    fn u16(&mut self) -> Option<u16> {
        Some(u16::from_be_bytes([self.u8()?, self.u8()?]))
    }

    fn u32(&mut self) -> Option<u32> {
        Some(u32::from_be_bytes([
            self.u8()?,
            self.u8()?,
            self.u8()?,
            self.u8()?,
        ]))
    }

    fn bytes(&mut self) -> Option<Vec<u8>> {
        let len = usize::from(self.u8()? % 12).min(self.data.len());
        let (head, rest) = self.data.split_at(len);
        self.data = rest;
        Some(head.to_vec())
    }
}

fn oracle<T>(step: impl FnOnce() -> T) -> Option<T> {
    let hook = panic::take_hook();
    panic::set_hook(Box::new(|_| {}));
    let result = panic::catch_unwind(AssertUnwindSafe(step));
    panic::set_hook(hook);
    result.ok()
}

fn rate(kilobytes: u32) -> XonRate {
    NonZeroU32::new(kilobytes).map_or(XonRate::Unlimited, XonRate::Limited)
}

fn kilobytes(input: &mut Input<'_>) -> Option<u32> {
    Some(match input.u8()? % 3 {
        0 => 0,
        1 => u32::from(input.u8()?),
        _ => input.u32()?,
    })
}

fn same(mine: bool, arti: &Result<(), String>) -> Option<()> {
    assert_eq!(mine, arti.is_ok(), "{arti:?}");
    mine.then_some(())
}

fn incoming(input: &mut Input<'_>, ours: &mut StreamFlow, theirs: &mut Flow, op: u8) -> Option<()> {
    let body = match input.u8()? % 3 {
        0 => input.bytes()?,
        _ if op == 0 => Vec::new(),
        _ if op == 1 => encode_xon(rate(kilobytes(input)?)).to_vec(),
        _ => encode_xoff().to_vec(),
    };
    let (mine, arti) = match op {
        0 => (
            ours.sendme_received(&body).is_ok(),
            oracle(|| theirs.sendme_received(&body))?,
        ),
        1 => (
            ours.xon_received(&body).is_ok(),
            oracle(|| theirs.xon_received(&body))?,
        ),
        _ => (
            ours.xoff_received(&body).is_ok(),
            oracle(|| theirs.xoff_received(&body))?,
        ),
    };
    same(mine, &arti)
}

fn signal(
    input: &mut Input<'_>,
    ours: &mut StreamFlow,
    theirs: &mut Flow,
    xoff: bool,
) -> Option<()> {
    let buffered_bytes = u64::from(input.u32()?);
    let (mine, arti) = if xoff {
        let mine = ours.maybe_xoff(buffered_bytes).map(|m| m.to_vec());
        (mine, oracle(|| theirs.maybe_xoff(buffered_bytes))?)
    } else {
        let kilobytes = kilobytes(input)?;
        let mine = ours
            .drain_rate(rate(kilobytes), buffered_bytes)
            .map(|m| m.to_vec());
        (
            mine,
            oracle(|| theirs.maybe_xon(kilobytes, buffered_bytes))?,
        )
    };
    match arti {
        Ok(arti) => assert_eq!(mine, arti),
        Err(_) => assert!(!ours.uses_xon_xoff() && mine.is_none()),
    }
    let notified = ours.uses_xon_xoff() && (if xoff { mine.is_some() } else { mine.is_none() });
    assert_eq!(notified, theirs.drain_requested());
    Some(())
}

fn admit(
    input: &mut Input<'_>,
    ours: &mut StreamFlow,
    theirs: &mut Flow,
    now_us: u64,
) -> Option<()> {
    let wanted_bytes = u64::from(input.u16()? % 2048);
    let mine = ours.admit(now_us, wanted_bytes);
    let arti = oracle(|| theirs.admit(now_us, wanted_bytes))?;
    let arti = match arti {
        driver::Admission::Bytes(bytes) => Admission::Bytes(bytes),
        driver::Admission::RetryAtUs(at_us) => Admission::RetryAtUs(at_us),
        driver::Admission::Blocked => Admission::Blocked,
    };
    assert_eq!(mine, arti, "wanted {wanted_bytes} at {now_us}");
    Some(())
}

fn step(
    input: &mut Input<'_>,
    ours: &mut StreamFlow,
    theirs: &mut Flow,
    now_us: &mut u64,
) -> Option<()> {
    match input.u8()? % 8 {
        0 => {
            let payload_bytes = input.u16()? % PAYLOAD_MAX_BYTES + 1;
            assert_eq!(ours.can_send_data(), theirs.can_send_data());
            let mine = ours.data_sent(payload_bytes).is_ok();
            same(mine, &oracle(|| theirs.data_sent(payload_bytes))?)
        }
        op @ 1..=3 => incoming(input, ours, theirs, op - 1),
        4 => signal(input, ours, theirs, true),
        5 => signal(input, ours, theirs, false),
        6 => admit(input, ours, theirs, *now_us),
        _ => {
            let delta_us = match input.u8()? % 3 {
                0 => u64::from(input.u16()?),
                1 => u64::from(input.u32()?),
                _ => u64::from(input.u32()?) << 20,
            };
            *now_us = now_us.checked_add(delta_us).filter(|&t| t < 1 << 52)?;
            Some(())
        }
    }
}

fuzz_target!(|data: &[u8]| {
    let mut input = Input { data };
    let mut pairs = Vec::new();
    for name in NAMES {
        let Some(value) = input.u16() else {
            return;
        };
        pairs.push((name, i32::from(value)));
    }
    let owned: Vec<(String, i32)> = pairs.iter().map(|&(n, v)| (n.to_owned(), v)).collect();
    let params = CircuitParams::new(&NetParams::from_pairs(&pairs).unwrap(), PathKind::Exit);
    let Some(oracle_params) = oracle(|| driver::exit_params(&owned)) else {
        return;
    };
    let clock = Clock::new();
    let mut now_us = 0;
    let mut ours = StreamFlow::new(&CongestionControl::new(&params), &params, now_us);
    let Some(mut theirs) = oracle(|| Flow::new(&oracle_params, &clock, now_us)) else {
        return;
    };
    for _ in 0..STEPS_MAX {
        if step(&mut input, &mut ours, &mut theirs, &mut now_us).is_none() {
            return;
        }
    }
});
