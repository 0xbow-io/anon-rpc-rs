pub mod bucket;
pub mod fixed;
pub mod flow;
pub mod negotiate;
pub mod params;
pub mod rtt;
pub mod sendme;
pub mod vegas;
pub mod window;

use crate::crypt::SendmeTag;
use crate::relay;

use fixed::{FixedWindow, WindowError};
use params::CircuitParams;
use rtt::Rtt;
use sendme::{ExpectedSendmes, SendmeError};
use vegas::{Signals, Vegas};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CcError {
    SendWindowEmpty,
    ExpectedSendmesFull,
    MalformedSendme,
    UntaggedSendme,
    UnexpectedSendme,
    SendmeTagMismatch,
}

impl From<WindowError> for CcError {
    fn from(error: WindowError) -> Self {
        match error {
            WindowError::SendWindowEmpty => Self::SendWindowEmpty,
            WindowError::UnexpectedSendme => Self::UnexpectedSendme,
        }
    }
}

impl From<SendmeError> for CcError {
    fn from(error: SendmeError) -> Self {
        match error {
            SendmeError::Unexpected => Self::UnexpectedSendme,
            SendmeError::TagMismatch => Self::SendmeTagMismatch,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Window {
    Fixed(FixedWindow),
    Vegas { vegas: Vegas, rtt: Rtt },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CongestionControl {
    window: Window,
    expected: ExpectedSendmes,
}

impl CongestionControl {
    pub fn new(params: &CircuitParams) -> Self {
        let window = match Vegas::new(params) {
            Some(vegas) => Window::Vegas {
                vegas,
                rtt: Rtt::new(params),
            },
            None => Window::Fixed(FixedWindow::new(params)),
        };
        Self {
            window,
            expected: ExpectedSendmes::new(),
        }
    }

    pub fn uses_stream_sendme(&self) -> bool {
        matches!(self.window, Window::Fixed(_))
    }

    pub fn can_send(&self) -> bool {
        let window_open = match &self.window {
            Window::Fixed(fixed) => fixed.can_send(),
            Window::Vegas { vegas, .. } => vegas.can_send(),
        };
        window_open && !self.expected.is_full()
    }

    pub fn data_sent(&mut self, tag: &SendmeTag, now_us: u64) -> Result<bool, CcError> {
        if self.expected.is_full() {
            return Err(CcError::ExpectedSendmesFull);
        }
        let remember = match &mut self.window {
            Window::Fixed(fixed) => fixed.data_sent()?,
            Window::Vegas { vegas, .. } => {
                vegas.data_sent();
                vegas.is_next_cell_sendme()
            }
        };
        if remember {
            self.expected.record(tag, now_us);
        }
        self.assert_inflight_covers_expected();
        Ok(remember)
    }

    pub fn data_received(&mut self) -> bool {
        match &mut self.window {
            Window::Fixed(fixed) => fixed.data_received(),
            Window::Vegas { vegas, .. } => vegas.data_received(),
        }
    }

    pub fn sendme_received(
        &mut self,
        sendme: &[u8],
        signals: Signals,
        now_us: u64,
    ) -> Result<(), CcError> {
        let tag = relay::parse_sendme(sendme)
            .map_err(|_| CcError::MalformedSendme)?
            .ok_or(CcError::UntaggedSendme)?;
        let sent_us = self.expected.validate(tag)?;
        match &mut self.window {
            Window::Fixed(fixed) => fixed.sendme_received()?,
            Window::Vegas { vegas, rtt } => {
                let stall = rtt.update(sent_us, now_us, vegas.in_slow_start(), vegas.cwnd());
                vegas.sendme_received(rtt, signals, stall);
            }
        }
        self.assert_inflight_covers_expected();
        Ok(())
    }

    fn assert_inflight_covers_expected(&self) {
        if let Window::Vegas { vegas, .. } = &self.window {
            let expected_cells =
                self.expected.len() as u64 * u64::from(vegas.cwnd().sendme_inc_cells());
            assert!(u64::from(vegas.inflight_cells()) >= expected_cells);
        }
    }

    pub fn expected(&self) -> &ExpectedSendmes {
        &self.expected
    }

    pub fn fixed(&self) -> Option<&FixedWindow> {
        match &self.window {
            Window::Fixed(fixed) => Some(fixed),
            Window::Vegas { .. } => None,
        }
    }

    pub fn vegas(&self) -> Option<(&Vegas, &Rtt)> {
        match &self.window {
            Window::Fixed(_) => None,
            Window::Vegas { vegas, rtt } => Some((vegas, rtt)),
        }
    }
}
