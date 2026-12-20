use std::io::{ErrorKind, Read, Write};
use std::net::{Shutdown, SocketAddr, TcpStream};
use std::sync::Arc;
use std::task::{Context, Poll};

use super::shared::Permit;
use super::{Direction, Handle, INTERRUPTS_MAX, Socket, readiness};
use crate::seam::{Bound, ByteStream, NetError};

pub(super) async fn connect(
    handle: Arc<Handle>,
    address: SocketAddr,
) -> Result<Box<dyn ByteStream>, NetError> {
    if handle.shared.closed.is_set() {
        return Err(NetError::Shutdown);
    }
    let permit = Permit::take(&handle.shared.counters, Bound::Sockets)?;
    let socket = readiness::connect(&handle, address).await?;
    Ok(Box::new(TcpByteStream {
        socket,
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
    socket: Arc<Socket>,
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
        let seen = readiness::seen(&self.socket, direction);
        if readiness::unchanged(*blocked, seen) {
            match readiness::interest(&self.handle, &self.socket, direction, seen, context) {
                Poll::Ready(Ok(())) => {}
                Poll::Ready(Err(error)) => return Poll::Ready(Err(error)),
                Poll::Pending => return Poll::Pending,
            }
        }
        for _ in 0..INTERRUPTS_MAX {
            let seen = readiness::seen(&self.socket, direction);
            match call(&self.socket.stream) {
                Ok(done) => {
                    let drained = matches!(direction, Direction::Read)
                        && done > 0
                        && done < wanted
                        && readiness::drained_by_short_read(&self.socket);
                    *blocked = drained.then_some(seen);
                    return Poll::Ready(Ok(done));
                }
                Err(error) if error.kind() == ErrorKind::Interrupted => {}
                Err(error) if error.kind() == ErrorKind::WouldBlock => {
                    *blocked = Some(seen);
                    match readiness::interest(&self.handle, &self.socket, direction, seen, context)
                    {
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
        match self.socket.stream.shutdown(Shutdown::Write) {
            Ok(()) => Poll::Ready(Ok(())),
            Err(error) if error.kind() == ErrorKind::NotConnected => Poll::Ready(Ok(())),
            Err(error) => Poll::Ready(Err(net_error(&error))),
        }
    }
}

impl Drop for TcpByteStream {
    fn drop(&mut self) {
        readiness::release(&self.socket);
    }
}
