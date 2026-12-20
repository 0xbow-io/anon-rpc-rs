use core::sync::atomic::{Ordering, fence};
use std::io::{ErrorKind, Read, Write};

use crate::runtime::INTERRUPTS_MAX;
use crate::runtime::shared::Flag;
use crate::seam::NetError;
use crate::sys;

#[cfg(unix)]
type WakeSocket = std::os::unix::net::UnixStream;
#[cfg(windows)]
type WakeSocket = std::net::TcpStream;

const WAKE_DRAINS_MAX: u32 = 64;
#[cfg(windows)]
const PAIR_ACCEPTS_MAX: u32 = 8;

pub(crate) struct WakeReader {
    socket: WakeSocket,
    raw: sys::Raw,
}

pub(crate) struct WakeSignal {
    socket: WakeSocket,
    armed: Flag,
}

pub(crate) struct WakePair {
    reader: WakeSocket,
    writer: WakeSocket,
}

impl WakePair {
    pub(crate) fn open() -> Result<Self, NetError> {
        let (reader, writer) = connected_pair().map_err(|error| NetError::Io(error.kind()))?;
        reader
            .set_nonblocking(true)
            .and_then(|()| writer.set_nonblocking(true))
            .map_err(|error| NetError::Io(error.kind()))?;
        Ok(Self { reader, writer })
    }

    pub(crate) fn split(self) -> Result<(WakeReader, WakeSignal), NetError> {
        let raw = sys::raw(&self.reader).ok_or(NetError::Io(ErrorKind::InvalidInput))?;
        let reader = WakeReader {
            socket: self.reader,
            raw,
        };
        let signal = WakeSignal {
            socket: self.writer,
            armed: Flag::new(false),
        };
        Ok((reader, signal))
    }
}

#[cfg(unix)]
fn connected_pair() -> std::io::Result<(WakeSocket, WakeSocket)> {
    WakeSocket::pair()
}

#[cfg(windows)]
fn connected_pair() -> std::io::Result<(WakeSocket, WakeSocket)> {
    use std::net::{Ipv4Addr, TcpListener};
    let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, 0))?;
    let writer = WakeSocket::connect(listener.local_addr()?)?;
    writer.set_nodelay(true)?;
    let expected = writer.local_addr()?;
    for _ in 0..PAIR_ACCEPTS_MAX {
        let (reader, peer) = listener.accept()?;
        if peer == expected {
            return Ok((reader, writer));
        }
    }
    Err(ErrorKind::ConnectionRefused.into())
}

impl WakeReader {
    pub(crate) fn raw(&self) -> sys::Raw {
        self.raw
    }

    pub(crate) fn drain(&self) {
        let mut sink = [0_u8; 64];
        for _ in 0..WAKE_DRAINS_MAX {
            match (&self.socket).read(&mut sink) {
                Ok(read) if read == sink.len() => {}
                Err(error) if error.kind() == ErrorKind::Interrupted => {}
                Ok(_) | Err(_) => return,
            }
        }
    }
}

impl WakeSignal {
    pub(crate) fn arm(&self) {
        self.armed.set();
        fence(Ordering::SeqCst);
    }

    pub(crate) fn disarm(&self) {
        self.armed.clear();
    }

    pub(crate) fn signal(&self) {
        fence(Ordering::SeqCst);
        if !self.armed.take() {
            return;
        }
        for _ in 0..INTERRUPTS_MAX {
            match (&self.socket).write(&[1]) {
                Err(error) if error.kind() == ErrorKind::Interrupted => {}
                Ok(_) | Err(_) => return,
            }
        }
    }
}
