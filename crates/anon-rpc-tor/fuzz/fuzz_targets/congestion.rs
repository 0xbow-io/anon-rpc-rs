#![no_main]

use std::panic::{self, AssertUnwindSafe};

use anon_rpc_tor::congestion::negotiate::accept_reply;
use anon_rpc_tor::congestion::params::{CircuitParams, NetParams, PathKind};
use anon_rpc_tor::congestion::vegas::Signals;
use anon_rpc_tor::congestion::{CcError, CongestionControl};
use anon_rpc_tor::relay;
use anon_rpc_tor_cc_oracle::driver::{self, Cc, CcView, Clock};
use libfuzzer_sys::fuzz_target;

pub const NAMES: [&str; 37] = [
    "cc_alg",
    "cc_cwnd_full_gap",
    "cc_cwnd_full_minpct",
    "cc_cwnd_full_per_cwnd",
    "cc_cwnd_init",
    "cc_cwnd_inc_pct_ss",
    "cc_cwnd_inc",
    "cc_cwnd_inc_rate",
    "cc_cwnd_min",
    "cc_cwnd_max",
    "cc_ewma_cwnd_pct",
    "cc_ewma_max",
    "cc_ewma_ss",
    "cc_rtt_reset_pct",
    "cc_sendme_inc",
    "cc_ss_max",
    "cc_vegas_alpha_exit",
    "cc_vegas_beta_exit",
    "cc_vegas_delta_exit",
    "cc_vegas_gamma_exit",
    "cc_vegas_alpha_onion",
    "cc_vegas_beta_onion",
    "cc_vegas_delta_onion",
    "cc_vegas_gamma_onion",
    "cc_sscap_exit",
    "cc_sscap_onion",
    "cc_xoff_client",
    "cc_xoff_exit",
    "cc_xon_rate",
    "cc_xon_change_pct",
    "cc_xon_ewma_cnt",
    "circwindow",
    "sendme_accept_min_version",
    "sendme_emit_min_version",
    "bwweightscale",
    "cc_alg",
    "not_a_param",
];

pub const STEPS_MAX: usize = 4096;
pub const BURST_CELLS_MAX: u32 = 255;

struct Input<'a> {
    data: &'a [u8],
}

impl Input<'_> {
    fn u8(&mut self) -> Option<u8> {
        let (&first, rest) = self.data.split_first()?;
        self.data = rest;
        Some(first)
    }

    fn take(&mut self, len: usize) -> &[u8] {
        let len = len.min(self.data.len());
        let (head, rest) = self.data.split_at(len);
        self.data = rest;
        head
    }

    fn value(&mut self) -> Option<i32> {
        match self.u8()? % 4 {
            0 => Some(i32::from(self.u8()?)),
            1 => Some(i32::from(u16::from_be_bytes([self.u8()?, self.u8()?]))),
            2 => Some(-i32::from(self.u8()?)),
            _ => Some(i32::from_be_bytes([
                self.u8()?,
                self.u8()?,
                self.u8()?,
                self.u8()?,
            ])),
        }
    }
}

pub fn oracle<T>(step: impl FnOnce() -> T) -> Option<T> {
    let hook = panic::take_hook();
    panic::set_hook(Box::new(|_| {}));
    let result = panic::catch_unwind(AssertUnwindSafe(step));
    panic::set_hook(hook);
    result.ok()
}

fn tag(counter: &mut u32) -> [u8; 20] {
    *counter += 1;
    let mut tag = [0u8; 20];
    tag[..4].copy_from_slice(&counter.to_be_bytes());
    tag
}

fn ours_view(cc: &CongestionControl) -> CcView {
    match (cc.fixed(), cc.vegas()) {
        (Some(fixed), _) => CcView {
            can_send: cc.can_send(),
            slow_start: true,
            cwnd_cells: None,
            cwnd_full: None,
            inflight_cells: None,
            send_window_cells: u32::from(fixed.send_cells()),
            ewma_us: None,
            us_min: None,
            us_max: None,
            clock_stalled: false,
        },
        (None, Some((vegas, rtt))) => CcView {
            can_send: cc.can_send(),
            slow_start: vegas.in_slow_start(),
            cwnd_cells: Some(vegas.cwnd().get()),
            cwnd_full: Some(vegas.cwnd().is_full()),
            inflight_cells: Some(vegas.inflight_cells()),
            send_window_cells: vegas.cwnd().get(),
            ewma_us: rtt.us_ewma(),
            us_min: rtt.us_min(),
            us_max: rtt.us_max(),
            clock_stalled: rtt.clock_stalled(),
        },
        (None, None) => unreachable!(),
    }
}

fn params(input: &mut Input<'_>) -> Option<(CircuitParams, driver::Params)> {
    let mut pairs = Vec::new();
    for _ in 0..input.u8()? % 12 {
        let name = NAMES[usize::from(input.u8()?) % NAMES.len()];
        pairs.push((name, input.value()?));
    }
    let owned: Vec<(String, i32)> = pairs.iter().map(|&(n, v)| (n.to_owned(), v)).collect();
    let mut theirs = oracle(|| driver::exit_params(&owned))?;
    let mut ours = CircuitParams::new(&NetParams::from_pairs(&pairs).unwrap(), PathKind::Exit);
    assert_eq!(ours.congestion_control(), theirs.is_enabled(), "{pairs:?}");
    assert_eq!(
        ours.cwnd().sendme_inc_cells,
        theirs.sendme_inc(),
        "{pairs:?}"
    );
    let flags = input.u8()?;
    if flags & 1 == 1 {
        ours.use_fixed_window();
        theirs.use_fallback_alg();
    } else if ours.congestion_control() {
        let sendme_inc = ours
            .cwnd()
            .sendme_inc_cells
            .wrapping_add(flags >> 6)
            .wrapping_sub(1);
        let reply = [1, 2, 1, sendme_inc];
        let ours_ok = accept_reply(&mut ours, &reply).is_ok();
        let theirs_ok = oracle(|| theirs.accept_reply(&reply).is_ok())?;
        assert_eq!(ours_ok, theirs_ok, "{reply:?}");
        if !ours_ok {
            return None;
        }
        assert_eq!(ours.cwnd().sendme_inc_cells, theirs.sendme_inc());
    }
    Some((ours, theirs))
}

fn sendme_body(input: &mut Input<'_>, ours: &CongestionControl) -> Option<Vec<u8>> {
    Some(match input.u8()? % 5 {
        0 | 1 => ours
            .expected()
            .oldest()
            .map_or_else(|| relay::sendme_v1(&[0; 20]), relay::sendme),
        2 => relay::sendme_v1(&[0xee; 20]),
        3 => Vec::new(),
        _ => {
            let len = usize::from(input.u8()? % 48);
            input.take(len).to_vec()
        }
    })
}

fn step(
    input: &mut Input<'_>,
    ours: &mut CongestionControl,
    theirs: &mut Cc,
    now_us: &mut u64,
    counter: &mut u32,
) -> Option<()> {
    match input.u8()? % 6 {
        0 | 1 => {
            let cells = u32::from(input.u8()?) % BURST_CELLS_MAX + 1;
            for _ in 0..cells {
                let tag = tag(counter);
                let mine = ours.data_sent(&anon_rpc_tor::crypt::SendmeTag::Digest(tag), *now_us);
                if mine == Err(CcError::ExpectedSendmesFull) {
                    return None;
                }
                let arti = oracle(|| theirs.data_sent(tag, *now_us))?;
                assert_eq!(mine.is_ok(), arti.is_ok(), "{mine:?} {arti:?}");
                if let (Ok(mine), Ok(arti)) = (mine, &arti) {
                    assert_eq!(mine, *arti);
                }
                if mine.is_err() {
                    return None;
                }
            }
        }
        2 => {
            let mine = ours.data_received();
            let arti = oracle(|| theirs.data_received())?;
            assert_eq!(Ok(mine), arti);
        }
        3 | 4 => {
            let body = sendme_body(input, ours)?;
            let flags = input.u8()?;
            let signals = Signals {
                channel_blocked: flags & 1 == 1,
                channel_outbound_cells: u32::from(flags >> 1),
            };
            let mine = ours.sendme_received(&body, signals, *now_us);
            let arti = oracle(|| {
                theirs.sendme_received(
                    &body,
                    signals.channel_blocked,
                    signals.channel_outbound_cells,
                    *now_us,
                )
            })?;
            assert_eq!(mine.is_ok(), arti.is_ok(), "{body:02x?}: {mine:?} {arti:?}");
            if mine.is_err() {
                return None;
            }
        }
        _ => {
            let delta_us = match input.u8()? % 4 {
                0 => u64::from(input.u8()?),
                1 => u64::from(u16::from_be_bytes([input.u8()?, input.u8()?])) * 16,
                2 => {
                    u64::from(u32::from_be_bytes([
                        0,
                        input.u8()?,
                        input.u8()?,
                        input.u8()?,
                    ])) * 64
                }
                _ => {
                    u64::from(u32::from_be_bytes([
                        input.u8()?,
                        input.u8()?,
                        input.u8()?,
                        input.u8()?,
                    ])) << 16
                }
            };
            *now_us = now_us.checked_add(delta_us).filter(|&t| t < 1 << 52)?;
        }
    }
    Some(())
}

fuzz_target!(|data: &[u8]| {
    let mut input = Input { data };
    let Some((params, oracle_params)) = params(&mut input) else {
        return;
    };
    let clock = Clock::new();
    let mut ours = CongestionControl::new(&params);
    let Some(mut theirs) = oracle(|| Cc::new(&oracle_params, &clock)) else {
        return;
    };
    let (mut now_us, mut counter) = (0, 0);
    for _ in 0..STEPS_MAX {
        assert_eq!(ours_view(&ours), theirs.view());
        if step(
            &mut input,
            &mut ours,
            &mut theirs,
            &mut now_us,
            &mut counter,
        )
        .is_none()
        {
            return;
        }
    }
});
