use super::chan::Chan;
use super::circ::Purpose;
use super::{Client, ConnId, Transport};
use crate::cell::{self, Command};
use crate::rng::Drbg;

pub const ITO_MS_MAX: u32 = 60_000;
pub const ITO_LOW_MS_DEFAULT: u32 = 1_500;
pub const ITO_HIGH_MS_DEFAULT: u32 = 9_500;
pub(crate) const PADDING_LINK_VERSION_MIN: u16 = 5;
const ITO_LOW_PARAM: &str = "nf_ito_low";
const ITO_HIGH_PARAM: &str = "nf_ito_high";

const _: () = assert!(ITO_LOW_MS_DEFAULT <= ITO_HIGH_MS_DEFAULT);
const _: () = assert!(ITO_HIGH_MS_DEFAULT <= ITO_MS_MAX);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Window {
    low_ms: u32,
    high_ms: u32,
}

impl Window {
    const DEFAULT: Self = Self {
        low_ms: ITO_LOW_MS_DEFAULT,
        high_ms: ITO_HIGH_MS_DEFAULT,
    };

    fn from_params(low: Option<i32>, high: Option<i32>) -> Option<Self> {
        let bounded = |value: Option<i32>, default: u32| {
            value.map_or(default, |value| {
                u32::try_from(value).map_or(0, |value| value.min(ITO_MS_MAX))
            })
        };
        let low_ms = bounded(low, ITO_LOW_MS_DEFAULT);
        let high_ms = bounded(high, ITO_HIGH_MS_DEFAULT);
        if low_ms > high_ms {
            return Some(Self::DEFAULT);
        }
        if high_ms == 0 {
            return None;
        }
        Some(Self { low_ms, high_ms })
    }

    fn gap_ms(self, rng: &mut Drbg) -> u32 {
        assert!(self.low_ms <= self.high_ms);
        let span = u64::from(self.high_ms - self.low_ms) + 1;
        let mut draw = || rng.timer_below(span).unwrap_or(span - 1);
        let (first, second) = (draw(), draw());
        let gap_ms = u64::from(self.low_ms) + first.max(second);
        let gap_ms = u32::try_from(gap_ms).unwrap_or(self.high_ms);
        assert!(gap_ms >= self.low_ms && gap_ms <= self.high_ms);
        gap_ms
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Padding {
    Unused,
    Engaged { gap_ms: Option<u32>, sent_ms: u64 },
}

impl Padding {
    fn due_ms(self) -> Option<u64> {
        match self {
            Self::Engaged {
                gap_ms: Some(gap_ms),
                sent_ms,
            } => Some(sent_ms.saturating_add(u64::from(gap_ms))),
            Self::Engaged { gap_ms: None, .. } | Self::Unused => None,
        }
    }
}

impl<T: Transport> Client<T> {
    fn padding_window(&self) -> Option<Window> {
        let Some(net) = self.boot.net.as_ref() else {
            return Some(Window::DEFAULT);
        };
        Window::from_params(net.param(ITO_LOW_PARAM), net.param(ITO_HIGH_PARAM))
    }

    fn padding_gap_ms(&mut self) -> Option<u32> {
        let window = self.padding_window()?;
        Some(window.gap_ms(&mut self.rng))
    }

    fn carries_user_circuit(&self, conn: ConnId) -> bool {
        self.circs.iter().any(|(_, circ)| {
            circ.conn == conn && circ.purpose != Purpose::Dir && circ.wire().is_some()
        })
    }

    fn may_pad(chan: &mut Chan<T::Tls>) -> bool {
        chan.open
            && chan
                .conn()
                .and_then(|link| link.opened())
                .is_some_and(|opened| opened.version >= PADDING_LINK_VERSION_MIN)
    }

    pub(crate) fn padding_note_sent(&mut self, conn: ConnId) {
        let now_ms = self.now.mono_ms;
        let Some(chan) = self.chans.get_mut(conn) else {
            return;
        };
        match chan.padding {
            Padding::Engaged { gap_ms, .. } => {
                if !sim_canary!("client-pad-ignores-traffic") {
                    chan.padding = Padding::Engaged {
                        gap_ms,
                        sent_ms: now_ms,
                    };
                }
            }
            Padding::Unused => {
                let never = sim_canary!("client-never-pads");
                if never || !Self::may_pad(chan) || !self.carries_user_circuit(conn) {
                    return;
                }
                let gap_ms = self.padding_gap_ms();
                if let Some(chan) = self.chans.get_mut(conn) {
                    chan.padding = Padding::Engaged {
                        gap_ms,
                        sent_ms: now_ms,
                    };
                }
            }
        }
    }

    pub(crate) fn pad_idle_channels(&mut self) {
        let now_ms = self.now.mono_ms;
        let waiting = self.chans.paddings().any(|padding| {
            matches!(padding, Padding::Engaged { gap_ms: None, .. })
                || padding.due_ms().is_some_and(|due_ms| due_ms <= now_ms)
        });
        if !waiting {
            return;
        }
        for conn in self.chans.ids() {
            // Cells this tick queued restart the wait before it's judged.
            self.flush_conn(conn);
            let Some(padding) = self.chans.get_mut(conn).map(|chan| chan.padding) else {
                continue;
            };
            let gap_ms = match padding {
                Padding::Unused => continue,
                Padding::Engaged { gap_ms: None, .. } => self.padding_gap_ms(),
                Padding::Engaged { .. } if padding.due_ms() > Some(now_ms) => continue,
                Padding::Engaged { .. } => {
                    self.send_padding(conn);
                    self.padding_gap_ms()
                }
            };
            let sent_ms = match padding {
                Padding::Engaged {
                    gap_ms: None,
                    sent_ms,
                } => sent_ms,
                _ => now_ms,
            };
            if let Some(chan) = self.chans.get_mut(conn) {
                chan.padding = Padding::Engaged { gap_ms, sent_ms };
            }
        }
    }

    fn send_padding(&mut self, conn: ConnId) {
        let Some((_, out)) = self
            .chans
            .get_mut(conn)
            .and_then(Chan::conn)
            .and_then(|link| link.split())
        else {
            return;
        };
        cell::encode_fixed(0, Command::Padding, &[], out);
    }

    pub(crate) fn next_padding_ms(&self) -> Option<u64> {
        self.chans.paddings().filter_map(Padding::due_ms).min()
    }
}
