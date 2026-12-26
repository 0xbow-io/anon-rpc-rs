use std::future::poll_fn;
use std::io::ErrorKind;
use std::net::{SocketAddr, ToSocketAddrs};
use std::sync::Arc;
use std::task::{Context, Poll, Waker};

use channel::oneshot;

use super::Shared;
use super::shared::{Pending, Permit, start_thread};
use crate::bounds::ADDRESSES_MAX;
use crate::seam::{Bound, NetError};

pub(super) async fn run<T: Send + 'static>(
    shared: &Arc<Shared>,
    job: impl FnOnce() -> Result<T, NetError> + Send + 'static,
) -> Result<T, NetError> {
    let mut queued = None;
    let permit = poll_fn(|cx| poll_permit(shared, &mut queued, cx)).await?;
    let (answer, answered) = oneshot::channel();
    let releaser = Arc::clone(shared);
    let started = start_thread(&format!("{}-helper", shared.name), move || {
        let result = job();
        drop(answer.send(result));
        drop(permit);
        wake_waiters(&releaser);
    });
    if let Err(error) = started {
        wake_waiters(shared);
        return Err(error);
    }
    let result = answered.await.map_err(|_| NetError::Io(ErrorKind::Other))?;
    if shared.closed.is_set() {
        return Err(NetError::Shutdown);
    }
    result
}

struct Queued {
    waker: Waker,
    round: u32,
}

fn poll_permit(
    shared: &Shared,
    queued: &mut Option<Queued>,
    cx: &mut Context<'_>,
) -> Poll<Result<Permit, NetError>> {
    if shared.closed.is_set() {
        return Poll::Ready(Err(NetError::Shutdown));
    }
    if let Ok(permit) = Permit::take(&shared.counters, Bound::Helpers) {
        return Poll::Ready(Ok(permit));
    }
    let round = shared.helper_rounds.read();
    let waits = queued
        .as_ref()
        .is_some_and(|kept| kept.round == round && kept.waker.will_wake(cx.waker()));
    if !waits {
        let mut waiter = Some(cx.waker().clone());
        match shared.helper_waiters.try_send(&mut waiter) {
            Poll::Ready(Ok(())) => {
                *queued = Some(Queued {
                    waker: cx.waker().clone(),
                    round,
                });
            }
            Poll::Ready(Err(_)) => return Poll::Ready(Err(NetError::Shutdown)),
            Poll::Pending => return Poll::Ready(Err(NetError::Full(Bound::Helpers))),
        }
        if shared.closed.is_set() {
            return Poll::Ready(Err(NetError::Shutdown));
        }
    }
    match Permit::take(&shared.counters, Bound::Helpers) {
        Ok(permit) => Poll::Ready(Ok(permit)),
        Err(_) => Poll::Pending,
    }
}

pub(super) fn wake_waiters(shared: &Shared) {
    shared.queued(Pending::HELPERS);
}

pub(super) fn resolve(host: &str, port: u16) -> Result<Vec<SocketAddr>, NetError> {
    let found = (host, port)
        .to_socket_addrs()
        .map_err(|_| NetError::Resolve)?;
    let addresses: Vec<SocketAddr> = found
        .take(usize::try_from(ADDRESSES_MAX).unwrap_or(usize::MAX))
        .collect();
    if addresses.is_empty() {
        return Err(NetError::Resolve);
    }
    Ok(addresses)
}
