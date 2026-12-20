use std::io::ErrorKind;
use std::net::{SocketAddr, ToSocketAddrs};
use std::sync::Arc;

use channel::oneshot;

use super::Shared;
use super::shared::{Permit, start_thread};
use crate::bounds::ADDRESSES_MAX;
use crate::seam::{Bound, NetError};

pub(super) async fn run<T: Send + 'static>(
    shared: &Arc<Shared>,
    job: impl FnOnce() -> Result<T, NetError> + Send + 'static,
) -> Result<T, NetError> {
    if shared.closed.is_set() {
        return Err(NetError::Shutdown);
    }
    let permit = Permit::take(&shared.counters, Bound::Helpers)?;
    let (answer, answered) = oneshot::channel();
    start_thread(format!("{}-helper", shared.name), move || {
        let result = job();
        drop(answer.send(result));
        drop(permit);
    })?;
    let result = answered.await.map_err(|_| NetError::Io(ErrorKind::Other))?;
    if shared.closed.is_set() {
        return Err(NetError::Shutdown);
    }
    result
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
