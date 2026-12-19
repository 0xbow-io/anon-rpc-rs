use super::params::{
    CIRCUIT_WINDOW_INCREMENT_CELLS, CIRCUIT_WINDOW_MAX_CELLS, CircuitParams,
    STREAM_WINDOW_INCREMENT_CELLS, STREAM_WINDOW_MAX_CELLS,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum WindowError {
    SendWindowEmpty,
    UnexpectedSendme,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct SendWindow {
    cells: u16,
    increment_cells: u16,
    max_cells: u16,
}

impl SendWindow {
    pub(crate) fn circuit(start_cells: u16) -> Self {
        Self {
            cells: start_cells,
            increment_cells: CIRCUIT_WINDOW_INCREMENT_CELLS,
            max_cells: CIRCUIT_WINDOW_MAX_CELLS,
        }
    }

    pub(crate) fn stream() -> Self {
        Self {
            cells: STREAM_WINDOW_MAX_CELLS,
            increment_cells: STREAM_WINDOW_INCREMENT_CELLS,
            max_cells: STREAM_WINDOW_MAX_CELLS,
        }
    }

    pub(crate) fn cells(self) -> u16 {
        self.cells
    }

    pub(crate) fn should_record_tag(self) -> bool {
        self.cells.is_multiple_of(self.increment_cells)
    }

    pub(crate) fn take(&mut self) -> Result<(), WindowError> {
        self.cells = self
            .cells
            .checked_sub(1)
            .ok_or(WindowError::SendWindowEmpty)?;
        Ok(())
    }

    pub(crate) fn put(&mut self) -> Result<(), WindowError> {
        let cells = self.cells.saturating_add(self.increment_cells);
        if cells > self.max_cells {
            return Err(WindowError::UnexpectedSendme);
        }
        self.cells = cells;
        Ok(())
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct RecvWindow {
    cells_until_sendme: u16,
    increment_cells: u16,
    max_cells: u16,
}

impl RecvWindow {
    pub(crate) fn circuit() -> Self {
        Self {
            cells_until_sendme: CIRCUIT_WINDOW_INCREMENT_CELLS,
            increment_cells: CIRCUIT_WINDOW_INCREMENT_CELLS,
            max_cells: CIRCUIT_WINDOW_MAX_CELLS,
        }
    }

    pub(crate) fn stream() -> Self {
        Self {
            cells_until_sendme: STREAM_WINDOW_INCREMENT_CELLS,
            increment_cells: STREAM_WINDOW_INCREMENT_CELLS,
            max_cells: STREAM_WINDOW_MAX_CELLS,
        }
    }

    pub(crate) fn cells(self) -> u16 {
        self.max_cells - self.increment_cells + self.cells_until_sendme
    }

    pub(crate) fn data_received(&mut self) -> bool {
        assert!(self.cells_until_sendme > 0);
        self.cells_until_sendme -= 1;
        if self.cells_until_sendme > 0 {
            return false;
        }
        self.cells_until_sendme = self.increment_cells;
        true
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FixedWindow {
    send: SendWindow,
    recv: RecvWindow,
}

impl FixedWindow {
    pub(crate) fn new(params: &CircuitParams) -> Self {
        Self {
            send: SendWindow::circuit(params.circuit_window_start_cells()),
            recv: RecvWindow::circuit(),
        }
    }

    pub fn send_cells(&self) -> u16 {
        self.send.cells()
    }

    pub fn recv_cells(&self) -> u16 {
        self.recv.cells()
    }

    pub fn can_send(&self) -> bool {
        self.send.cells() > 0
    }

    pub(crate) fn data_sent(&mut self) -> Result<bool, WindowError> {
        self.send.take()?;
        Ok(self.send.should_record_tag())
    }

    pub(crate) fn data_received(&mut self) -> bool {
        self.recv.data_received()
    }

    pub(crate) fn sendme_received(&mut self) -> Result<(), WindowError> {
        self.send.put()
    }
}
