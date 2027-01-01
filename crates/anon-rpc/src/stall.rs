use std::{
    future::{Future, poll_fn},
    io,
    pin::{Pin, pin},
    sync::Arc,
    task::{Context, Poll},
};

use channel::oneshot;
use poll_loop::{ByteStream, Net, NetError};

use crate::{Error, ErrorCode, network::Name};

pub(crate) const HANDSHAKE_STALL_MS: u64 = 30_000;

struct Watched {
    inner: Box<dyn ByteStream>,
    answered: Option<oneshot::Sender<()>>,
}

impl ByteStream for Watched {
    fn poll_read(&mut self, cx: &mut Context<'_>, buf: &mut [u8]) -> Poll<Result<usize, NetError>> {
        let read = self.inner.poll_read(cx, buf);
        if self.answered.is_some()
            && self.inner.answered() == Some(true)
            && !sim_canary!("tls-stall-answer-unheard")
        {
            let _ = self.answered.take().map(|answered| answered.send(()));
        }
        read
    }

    fn poll_write(&mut self, cx: &mut Context<'_>, buf: &[u8]) -> Poll<Result<usize, NetError>> {
        self.inner.poll_write(cx, buf)
    }

    fn poll_close(&mut self, cx: &mut Context<'_>) -> Poll<Result<(), NetError>> {
        self.inner.poll_close(cx)
    }

    fn answered(&self) -> Option<bool> {
        self.inner.answered()
    }

    fn rest(&mut self) -> bool {
        self.inner.rest()
    }
}

pub(crate) fn watched(
    stream: Box<dyn ByteStream>,
) -> (Box<dyn ByteStream>, Option<oneshot::Receiver<()>>) {
    let Some(now) = stream.answered() else {
        return (stream, None);
    };
    let (answered, heard) = oneshot::channel();
    let answered = if now {
        let _ = answered.send(());
        None
    } else {
        Some(answered)
    };
    let stream = Watched {
        inner: stream,
        answered,
    };
    (Box::new(stream), Some(heard))
}

pub(crate) async fn heavy<T>(work: impl Future<Output = T>, net: &Arc<dyn Net>) -> T {
    let mut work = pin!(work);
    let shared = !sim_canary!("tls-handshake-skips-its-turn-share");
    poll_fn(|cx| {
        if shared && net.poll_heavy(cx).is_pending() {
            return Poll::Pending;
        }
        work.as_mut().poll(cx)
    })
    .await
}

pub(crate) async fn unless_stalled<T>(
    handshake: impl Future<Output = T>,
    answered: Option<oneshot::Receiver<()>>,
    net: &Arc<dyn Net>,
) -> Option<T> {
    let Some(answered) = answered else {
        return Some(handshake.await);
    };
    let mut handshake = pin!(handshake);
    let mut answered = Some(answered);
    let mut timer = None;
    poll_fn(|cx| {
        if let Poll::Ready(done) = handshake.as_mut().poll(cx) {
            return Poll::Ready(Some(done));
        }
        let heard = answered
            .as_mut()
            .is_some_and(|answered| Pin::new(answered).poll(cx).is_ready());
        if heard {
            answered = None;
            if !sim_canary!("tls-stall-unbounded") {
                let at_ms = net.now_ms().saturating_add(HANDSHAKE_STALL_MS);
                timer = Some(net.sleep_until_ms(at_ms));
            }
        }
        match timer.as_mut() {
            Some(timer) => timer.as_mut().poll(cx).map(|_| None),
            None => Poll::Pending,
        }
    })
    .await
}

pub(crate) fn lost(network: Name, failure: Error, error: &NetError) -> Error {
    let kind = match error {
        NetError::Failed(kind) => Some(*kind),
        NetError::Io(io::ErrorKind::UnexpectedEof) => network.closed_kind(),
        _ => None,
    };
    match kind {
        Some(kind) if !sim_canary!("tls-loss-unnamed") => network.with_kind(failure, kind),
        _ => failure,
    }
}

pub(crate) fn stalled(network: Name) -> Error {
    let error = Error::new(
        ErrorCode::Timeout,
        "TLS: the handshake did not finish in time after the exit connected",
    );
    network.with_kind(error, network.stall_kind())
}

pub(crate) fn stalled_connection(network: Name) -> Error {
    let error = Error::new(
        ErrorCode::Timeout,
        "HTTP/2: the connection did not answer a ping in time",
    );
    network.with_kind(error, network.stall_kind())
}
