use std::io::{ErrorKind, Read, Write};
use std::net::{Shutdown, SocketAddr, TcpStream};
use std::sync::Arc;
use std::task::{Context, Poll};
use std::time::Duration;

use super::shared::{Locked, Permit};
use super::{Handle, INTERRUPTS_MAX, Socket, Watch, helpers};
use crate::bounds::CONNECT_TIMEOUT_MS;
use crate::seam::{Bound, ByteStream, NetError};
use crate::sys;

pub(super) async fn connect(
    handle: Arc<Handle>,
    address: SocketAddr,
) -> Result<Box<dyn ByteStream>, NetError> {
    if handle.shared.closed.is_set() {
        return Err(NetError::Shutdown);
    }
    let permit = Permit::take(&handle.shared.counters, Bound::Sockets)?;
    let stream = helpers::run(&handle.shared, move || open(address)).await?;
    let raw = sys::raw(&stream).ok_or(NetError::Io(ErrorKind::InvalidInput))?;
    Ok(Box::new(TcpByteStream {
        socket: Arc::new(Socket {
            stream,
            raw,
            watch: Locked::new(Watch::default()),
        }),
        handle,
        _permit: permit,
    }))
}

fn open(address: SocketAddr) -> Result<TcpStream, NetError> {
    let timeout = Duration::from_millis(CONNECT_TIMEOUT_MS);
    let stream =
        TcpStream::connect_timeout(&address, timeout).map_err(|error| net_error(&error))?;
    stream
        .set_nonblocking(true)
        .and_then(|()| stream.set_nodelay(true))
        .map_err(|error| net_error(&error))?;
    Ok(stream)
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
    _permit: Permit,
}

#[derive(Clone, Copy)]
enum Direction {
    Read,
    Write,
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
        if self.waiting(context, direction) {
            return Poll::Pending;
        }
        for _ in 0..INTERRUPTS_MAX {
            match call(&self.socket.stream) {
                Ok(done) => {
                    if done > 0 && done < wanted {
                        let _ = self.interest(context, direction);
                    }
                    return Poll::Ready(Ok(done));
                }
                Err(error) if error.kind() == ErrorKind::Interrupted => {}
                Err(error) if error.kind() == ErrorKind::WouldBlock => {
                    return self.interest(context, direction);
                }
                Err(error) => return Poll::Ready(Err(net_error(&error))),
            }
        }
        Poll::Ready(Err(NetError::Io(ErrorKind::Interrupted)))
    }

    fn waiting(&self, context: &mut Context<'_>, direction: Direction) -> bool {
        self.socket.watch.with(|watch| {
            let slot = match direction {
                Direction::Read => &mut watch.read,
                Direction::Write => &mut watch.write,
            };
            slot.as_mut()
                .map(|kept| kept.clone_from(context.waker()))
                .is_some()
        })
    }

    fn interest(
        &self,
        context: &mut Context<'_>,
        direction: Direction,
    ) -> Poll<Result<usize, NetError>> {
        let queue = self.socket.watch.with(|watch| {
            let slot = match direction {
                Direction::Read => &mut watch.read,
                Direction::Write => &mut watch.write,
            };
            match slot {
                Some(kept) => kept.clone_from(context.waker()),
                None => *slot = Some(context.waker().clone()),
            }
            !std::mem::replace(&mut watch.queued, true)
        });
        if !queue {
            return Poll::Pending;
        }
        match self.handle.watch(Arc::clone(&self.socket)) {
            Ok(()) => Poll::Pending,
            Err(error) => Poll::Ready(Err(error)),
        }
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
        self.attempt(context, Direction::Write, buf.len(), |mut stream| {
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
        drop(self.socket.stream.shutdown(Shutdown::Both));
    }
}
