use core::num::NonZeroU32;

use crate::relay;
use crate::wire::Reader;

use super::CongestionControl;
use super::bucket::{Admission, TokenBucket};
use super::fixed::{RecvWindow, SendWindow, WindowError};
use super::params::{CircuitParams, FlowParams};

pub(crate) const FLOW_CONTROL_VERSION: u8 = 0;
pub(crate) const XON_LEN: usize = 5;
pub(crate) const XOFF_LEN: usize = 1;
pub(crate) const XOFF_BYTES_PER_CELL: u64 = 488;
pub(crate) const XON_BYTES_PER_CELL: u64 = 498;
pub(crate) const BYTES_PER_KILOBYTE: u64 = 1000;
pub(crate) const SENDME_TAG_LENS: [usize; 2] = [16, 20];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FlowError {
    SendWindowEmpty,
    UnexpectedSendme,
    MalformedSendme,
    SendmeUnderCongestionControl,
    XonUnderWindow,
    XoffUnderWindow,
    MalformedXon,
    MalformedXoff,
    UnknownVersion(u8),
    XonBeforeData,
    AdvisoryXonTooEarly,
    AdvisoryXonTooFrequent,
    XoffBeforeData,
    ConsecutiveXoff,
    XoffTooEarly,
    XoffTooFrequent,
}

impl From<WindowError> for FlowError {
    fn from(error: WindowError) -> Self {
        match error {
            WindowError::SendWindowEmpty => Self::SendWindowEmpty,
            WindowError::UnexpectedSendme => Self::UnexpectedSendme,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum XonRate {
    Limited(NonZeroU32),
    Unlimited,
}

impl XonRate {
    fn kilobytes(self) -> u32 {
        match self {
            Self::Limited(kilobytes) => kilobytes.get(),
            Self::Unlimited => 0,
        }
    }
}

fn bytes_per_s(kilobytes: u32) -> u64 {
    if kilobytes == 0 {
        u64::MAX
    } else {
        u64::from(kilobytes) * BYTES_PER_KILOBYTE
    }
}

pub fn encode_xon(rate: XonRate) -> [u8; XON_LEN] {
    encode_kilobytes(rate.kilobytes())
}

fn encode_kilobytes(kilobytes: u32) -> [u8; XON_LEN] {
    let [a, b, c, d] = kilobytes.to_be_bytes();
    [FLOW_CONTROL_VERSION, a, b, c, d]
}

pub fn encode_xoff() -> [u8; XOFF_LEN] {
    [FLOW_CONTROL_VERSION]
}

pub fn parse_xon(data: &[u8]) -> Result<XonRate, FlowError> {
    let mut reader = Reader::new(data);
    let version = reader.u8().map_err(|_| FlowError::MalformedXon)?;
    if version != FLOW_CONTROL_VERSION {
        return Err(FlowError::UnknownVersion(version));
    }
    let kilobytes = reader.u32().map_err(|_| FlowError::MalformedXon)?;
    Ok(NonZeroU32::new(kilobytes).map_or(XonRate::Unlimited, XonRate::Limited))
}

fn xon_kilobytes(data: &[u8]) -> Result<u32, FlowError> {
    let mut reader = Reader::new(data);
    let version = reader.u8().map_err(|_| FlowError::MalformedXon)?;
    if version != FLOW_CONTROL_VERSION {
        return Err(FlowError::UnknownVersion(version));
    }
    reader.u32().map_err(|_| FlowError::MalformedXon)
}

pub fn parse_xoff(data: &[u8]) -> Result<(), FlowError> {
    let mut reader = Reader::new(data);
    let version = reader.u8().map_err(|_| FlowError::MalformedXoff)?;
    if version != FLOW_CONTROL_VERSION {
        return Err(FlowError::UnknownVersion(version));
    }
    Ok(())
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum LastSignal {
    Xon,
    Xoff,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Mitigation {
    peer_xoff_limit_bytes: u64,
    peer_xon_limit_bytes: u64,
    last_received: Option<LastSignal>,
    sent_bytes: u64,
    advisory_xons: u64,
    xoffs: u64,
}

impl Mitigation {
    fn new(params: &FlowParams) -> Self {
        let xoff_cells = params.xoff_client_cells.min(params.xoff_exit_cells);
        Self {
            peer_xoff_limit_bytes: u64::from(xoff_cells) * XOFF_BYTES_PER_CELL / 2,
            peer_xon_limit_bytes: u64::from(params.xon_rate_cells) * XON_BYTES_PER_CELL / 2,
            last_received: None,
            sent_bytes: 0,
            advisory_xons: 0,
            xoffs: 0,
        }
    }

    fn xon_received(&mut self) -> Result<(), FlowError> {
        if self.sent_bytes == 0 {
            return Err(FlowError::XonBeforeData);
        }
        let advisory = self.last_received != Some(LastSignal::Xoff);
        self.last_received = Some(LastSignal::Xon);
        if !advisory {
            return Ok(());
        }
        self.advisory_xons = self.advisory_xons.saturating_add(1);
        let earliest_bytes = self.peer_xoff_limit_bytes.min(self.peer_xon_limit_bytes);
        if self.sent_bytes < earliest_bytes {
            return Err(FlowError::AdvisoryXonTooEarly);
        }
        if self.peer_xon_limit_bytes != 0
            && self.advisory_xons > self.sent_bytes / self.peer_xon_limit_bytes
        {
            return Err(FlowError::AdvisoryXonTooFrequent);
        }
        Ok(())
    }

    fn xoff_received(&mut self) -> Result<(), FlowError> {
        self.xoffs = self.xoffs.saturating_add(1);
        if self.sent_bytes == 0 {
            return Err(FlowError::XoffBeforeData);
        }
        if self.last_received == Some(LastSignal::Xoff) {
            return Err(FlowError::ConsecutiveXoff);
        }
        if self.sent_bytes < self.peer_xoff_limit_bytes {
            return Err(FlowError::XoffTooEarly);
        }
        if self.peer_xoff_limit_bytes != 0
            && self.xoffs > self.sent_bytes / self.peer_xoff_limit_bytes
        {
            return Err(FlowError::XoffTooFrequent);
        }
        self.last_received = Some(LastSignal::Xoff);
        Ok(())
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct XonXoff {
    xoff_limit_bytes: u64,
    last_sent: Option<LastSignal>,
    drain_rate_wanted: bool,
    mitigation: Mitigation,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Mode {
    Window { send: SendWindow, recv: RecvWindow },
    XonXoff(XonXoff),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StreamFlow {
    mode: Mode,
    bucket: TokenBucket,
    pending_rate_bytes_per_s: Option<u64>,
}

impl StreamFlow {
    pub fn new(circuit: &CongestionControl, params: &CircuitParams, now_us: u64) -> Self {
        let mode = if circuit.uses_stream_sendme() {
            Mode::Window {
                send: SendWindow::stream(),
                recv: RecvWindow::stream(),
            }
        } else {
            let flow = params.flow();
            let xoff_cells = flow.xoff_client_cells.max(flow.xoff_exit_cells);
            Mode::XonXoff(XonXoff {
                xoff_limit_bytes: u64::from(xoff_cells) * XOFF_BYTES_PER_CELL,
                last_sent: None,
                drain_rate_wanted: false,
                mitigation: Mitigation::new(&flow),
            })
        };
        Self {
            mode,
            bucket: TokenBucket::unlimited(now_us),
            pending_rate_bytes_per_s: None,
        }
    }

    pub fn uses_xon_xoff(&self) -> bool {
        matches!(self.mode, Mode::XonXoff(_))
    }

    pub fn send_window_cells(&self) -> Option<u16> {
        match &self.mode {
            Mode::Window { send, .. } => Some(send.cells()),
            Mode::XonXoff(_) => None,
        }
    }

    pub fn drain_rate_wanted(&self) -> bool {
        matches!(&self.mode, Mode::XonXoff(state) if state.drain_rate_wanted)
    }

    pub fn admit(&mut self, now_us: u64, wanted_bytes: u64) -> Admission {
        if let Some(rate_bytes_per_s) = self.pending_rate_bytes_per_s.take() {
            self.bucket
                .adjust(now_us, rate_bytes_per_s, rate_bytes_per_s);
        }
        self.bucket.admit(now_us, wanted_bytes)
    }

    pub fn can_send_data(&self) -> bool {
        match &self.mode {
            Mode::Window { send, .. } => send.cells() > 0,
            Mode::XonXoff(_) => true,
        }
    }

    pub fn data_sent(&mut self, payload_bytes: u16) -> Result<(), FlowError> {
        match &mut self.mode {
            Mode::Window { send, .. } => Ok(send.take()?),
            Mode::XonXoff(state) => {
                let sent = &mut state.mitigation.sent_bytes;
                *sent = sent.saturating_add(u64::from(payload_bytes));
                Ok(())
            }
        }
    }

    pub fn data_received(&mut self) -> bool {
        match &mut self.mode {
            Mode::Window { recv, .. } => recv.data_received(),
            Mode::XonXoff(_) => false,
        }
    }

    pub fn sendme_received(&mut self, data: &[u8]) -> Result<(), FlowError> {
        let Mode::Window { send, .. } = &mut self.mode else {
            return Err(FlowError::SendmeUnderCongestionControl);
        };
        let tag = relay::parse_sendme(data).map_err(|_| FlowError::MalformedSendme)?;
        if tag.is_some_and(|tag| !SENDME_TAG_LENS.contains(&tag.len())) {
            return Err(FlowError::MalformedSendme);
        }
        Ok(send.put()?)
    }

    pub fn xon_received(&mut self, data: &[u8]) -> Result<(), FlowError> {
        let Mode::XonXoff(state) = &mut self.mode else {
            return Err(FlowError::XonUnderWindow);
        };
        let kilobytes = xon_kilobytes(data)?;
        state.mitigation.xon_received()?;
        self.pending_rate_bytes_per_s = Some(bytes_per_s(kilobytes));
        Ok(())
    }

    pub fn xoff_received(&mut self, data: &[u8]) -> Result<(), FlowError> {
        let Mode::XonXoff(state) = &mut self.mode else {
            return Err(FlowError::XoffUnderWindow);
        };
        parse_xoff(data)?;
        state.mitigation.xoff_received()?;
        self.pending_rate_bytes_per_s = Some(0);
        Ok(())
    }

    pub fn maybe_xoff(&mut self, buffered_bytes: u64) -> Option<[u8; XOFF_LEN]> {
        let Mode::XonXoff(state) = &mut self.mode else {
            return None;
        };
        if state.last_sent == Some(LastSignal::Xoff) || buffered_bytes <= state.xoff_limit_bytes {
            return None;
        }
        state.last_sent = Some(LastSignal::Xoff);
        state.drain_rate_wanted = true;
        Some(encode_xoff())
    }

    pub fn drain_rate(&mut self, rate: XonRate, buffered_bytes: u64) -> Option<[u8; XON_LEN]> {
        self.drain_kilobytes(rate.kilobytes(), buffered_bytes)
    }

    fn drain_kilobytes(&mut self, kilobytes: u32, buffered_bytes: u64) -> Option<[u8; XON_LEN]> {
        let Mode::XonXoff(state) = &mut self.mode else {
            return None;
        };
        if buffered_bytes > state.xoff_limit_bytes {
            state.drain_rate_wanted = true;
            return None;
        }
        state.drain_rate_wanted = false;
        state.last_sent = Some(LastSignal::Xon);
        Some(encode_kilobytes(kilobytes))
    }
}
