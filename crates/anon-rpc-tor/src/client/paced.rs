use alloc::collections::VecDeque;

use crate::congestion::flow::{StreamFlow, XOFF_LEN, XON_LEN, XonRate};
use crate::congestion::params::STREAM_WINDOW_CELLS_MAX;

pub(crate) const PACED_CELLS_MAX: usize = STREAM_WINDOW_CELLS_MAX as usize;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Signals {
    pub(crate) sendmes: usize,
    pub(crate) xoff: Option<[u8; XOFF_LEN]>,
    pub(crate) xon: Option<[u8; XON_LEN]>,
}

impl Signals {
    pub(crate) fn on_arrival(flow: &mut StreamFlow) -> Self {
        Self {
            sendmes: usize::from(flow.data_received()),
            ..Self::default()
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct PastWindow;

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Paced {
    cells: VecDeque<u16>,
    front_read_bytes: u16,
    unread_bytes: u64,
}

impl Paced {
    pub(crate) fn arrived(
        &mut self,
        flow: &mut StreamFlow,
        len: usize,
    ) -> Result<Signals, PastWindow> {
        let len = u16::try_from(len).map_err(|_| PastWindow)?;
        self.unread_bytes = self.unread_bytes.saturating_add(u64::from(len));
        if flow.uses_xon_xoff() {
            let xoff = flow
                .maybe_xoff(self.unread_bytes)
                .filter(|_| !sim_canary!("client-never-xoffs"));
            return Ok(Signals {
                xoff,
                ..Signals::default()
            });
        }
        if self.cells.len() >= PACED_CELLS_MAX {
            return Err(PastWindow);
        }
        self.cells.push_back(len);
        Ok(self.take_read(flow, 0))
    }

    pub(crate) fn read(&mut self, flow: &mut StreamFlow, bytes: u64) -> Signals {
        let bytes = bytes.min(self.unread_bytes);
        self.unread_bytes -= bytes;
        if !flow.uses_xon_xoff() {
            return self.take_read(flow, bytes);
        }
        let drained = self.unread_bytes == 0 && flow.drain_rate_wanted();
        let xon = drained
            .then(|| flow.drain_rate(XonRate::Unlimited, 0))
            .flatten()
            .filter(|_| !sim_canary!("client-never-xons"));
        Signals {
            xon,
            ..Signals::default()
        }
    }

    fn take_read(&mut self, flow: &mut StreamFlow, mut bytes: u64) -> Signals {
        let mut signals = Signals::default();
        // Bound: each pass pops one cell or stops; at most PACED_CELLS_MAX cells wait.
        for _ in 0..PACED_CELLS_MAX {
            let Some(&len) = self.cells.front() else {
                break;
            };
            let left_bytes = u64::from(len - self.front_read_bytes);
            if bytes < left_bytes {
                let taken = u16::try_from(bytes).unwrap_or(0);
                self.front_read_bytes += taken;
                break;
            }
            bytes -= left_bytes;
            self.cells.pop_front();
            self.front_read_bytes = 0;
            signals.sendmes += usize::from(flow.data_received());
        }
        signals
    }
}
