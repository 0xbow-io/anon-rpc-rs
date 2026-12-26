use std::io::{ErrorKind, Read, Write};
use std::net::{Shutdown, SocketAddr, TcpStream};
use std::sync::Arc;
use std::task::{Context, Poll};

use super::shared::Permit;
use super::{Direction, Handle, INTERRUPTS_MAX, readiness};
use crate::seam::{Bound, ByteStream, NetError};

pub(super) async fn connect(
    handle: Arc<Handle>,
    address: SocketAddr,
) -> Result<Box<dyn ByteStream>, NetError> {
    if handle.shared.closed.is_set() {
        return Err(NetError::Shutdown);
    }
    let permit = Permit::take(&handle.shared.counters, Bound::Sockets)?;
    let watched = readiness::connect(&handle, address).await?;
    Ok(Box::new(TcpByteStream {
        watched,
        handle,
        blocked: [None; 2],
        _permit: permit,
    }))
}

pub(super) fn net_error(error: &std::io::Error) -> NetError {
    match error.kind() {
        ErrorKind::ConnectionReset | ErrorKind::ConnectionAborted | ErrorKind::BrokenPipe => {
            NetError::Reset
        }
        ErrorKind::ConnectionRefused => NetError::Refused,
        ErrorKind::TimedOut => NetError::Timeout,
        kind => NetError::Io(kind),
    }
}

struct TcpByteStream {
    watched: readiness::Watched,
    handle: Arc<Handle>,
    blocked: [Option<readiness::Seen>; 2],
    _permit: Permit,
}

fn side(direction: Direction) -> usize {
    match direction {
        Direction::Read => 0,
        Direction::Write => 1,
    }
}

impl TcpByteStream {
    fn attempt(
        &mut self,
        context: &mut Context<'_>,
        direction: Direction,
        wanted: usize,
        mut call: impl FnMut(&TcpStream) -> std::io::Result<usize>,
    ) -> Poll<Result<usize, NetError>> {
        if self.handle.shared.closed.is_set() {
            return Poll::Ready(Err(NetError::Shutdown));
        }
        let blocked = self.blocked.get_mut(side(direction));
        let Some(blocked) = blocked else {
            return Poll::Ready(Err(NetError::Io(ErrorKind::InvalidInput)));
        };
        let seen = self.watched.seen(direction);
        if readiness::unchanged(*blocked, seen) {
            match self.watched.park(&self.handle, direction, seen, context) {
                Poll::Ready(Ok(())) => {}
                Poll::Ready(Err(error)) => return Poll::Ready(Err(error)),
                Poll::Pending => return Poll::Pending,
            }
        }
        for _ in 0..INTERRUPTS_MAX {
            let seen = self.watched.seen(direction);
            match call(self.watched.stream()) {
                Ok(done) => {
                    let drained = matches!(direction, Direction::Read)
                        && done > 0
                        && done < wanted
                        && self.watched.drained_by_short_read();
                    *blocked = drained.then_some(seen);
                    return Poll::Ready(Ok(done));
                }
                Err(error) if error.kind() == ErrorKind::Interrupted => {}
                Err(error) if error.kind() == ErrorKind::WouldBlock => {
                    *blocked = Some(seen);
                    match self.watched.park(&self.handle, direction, seen, context) {
                        Poll::Ready(Ok(())) => {}
                        Poll::Pending => return Poll::Pending,
                        Poll::Ready(Err(error)) => return Poll::Ready(Err(error)),
                    }
                }
                Err(error) => return Poll::Ready(Err(net_error(&error))),
            }
        }
        Poll::Ready(Err(NetError::Io(ErrorKind::Interrupted)))
    }
}

impl ByteStream for TcpByteStream {
    fn poll_read(
        &mut self,
        context: &mut Context<'_>,
        buf: &mut [u8],
    ) -> Poll<Result<usize, NetError>> {
        let wanted = buf.len();
        self.attempt(context, Direction::Read, wanted, |mut stream| {
            stream.read(buf)
        })
    }

    fn poll_write(
        &mut self,
        context: &mut Context<'_>,
        buf: &[u8],
    ) -> Poll<Result<usize, NetError>> {
        let wanted = buf.len();
        self.attempt(context, Direction::Write, wanted, |mut stream| {
            stream.write(buf)
        })
    }

    fn poll_close(&mut self, _context: &mut Context<'_>) -> Poll<Result<(), NetError>> {
        if self.handle.shared.closed.is_set() {
            return Poll::Ready(Err(NetError::Shutdown));
        }
        match self.watched.stream().shutdown(Shutdown::Write) {
            Ok(()) => Poll::Ready(Ok(())),
            Err(error) if error.kind() == ErrorKind::NotConnected => Poll::Ready(Ok(())),
            Err(error) => Poll::Ready(Err(net_error(&error))),
        }
    }
}

impl Drop for TcpByteStream {
    fn drop(&mut self) {
        self.watched.release(&self.handle);
    }
}
