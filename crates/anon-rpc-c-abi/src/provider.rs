//! The RPC provider of a worker started from its specifier, which the caller
//! fulfills: it waits for each request and supplies its result or error.

use std::{
    collections::HashMap,
    future::Future,
    pin::Pin,
    sync::{
        Arc, Mutex,
        atomic::{AtomicU64, Ordering},
    },
};

use anon_rpc::{Error, ErrorCode, RpcProvider};
use serde_json::Value;
use tokio::sync::{mpsc, oneshot};
use tokio_util::sync::CancellationToken;

use crate::{error::AbiError, error::lock, operation::Done};

type Reply = oneshot::Sender<Result<Value, Error>>;

struct Request {
    method: String,
    params: Value,
    reply: Reply,
}

/// The caller's end: the requests the worker sends and those awaiting a
/// response.
pub(crate) struct Provider {
    requests: tokio::sync::Mutex<mpsc::UnboundedReceiver<Request>>,
    outstanding: Mutex<HashMap<u64, Reply>>,
    next_id: AtomicU64,
    freed: CancellationToken,
}

#[expect(
    dead_code,
    reason = "no worker reads a specifier since the bundle host left; the provider exports stay until the packages drop them"
)]
/// The worker's end, which forwards each request to the caller.
struct Bridge {
    sender: mpsc::UnboundedSender<Request>,
    freed: CancellationToken,
}

#[expect(
    dead_code,
    reason = "no worker reads a specifier since the bundle host left; the provider exports stay until the packages drop them"
)]
/// A provider and the [`RpcProvider`] a worker reads its specifier through.
pub(crate) fn provider() -> (Arc<Provider>, Arc<dyn RpcProvider>) {
    let (sender, receiver) = mpsc::unbounded_channel();
    let freed = CancellationToken::new();
    let provider = Arc::new(Provider {
        requests: tokio::sync::Mutex::new(receiver),
        outstanding: Mutex::default(),
        next_id: AtomicU64::new(1),
        freed: freed.clone(),
    });
    (provider, Arc::new(Bridge { sender, freed }))
}

#[expect(
    dead_code,
    reason = "no worker reads a specifier since the bundle host left; the provider exports stay until the packages drop them"
)]
fn freed() -> Error {
    Error::provider("the RPC provider was freed")
}

impl RpcProvider for Bridge {
    fn request<'a>(
        &'a self,
        method: &'a str,
        params: Value,
    ) -> Pin<Box<dyn Future<Output = Result<Value, Error>> + Send + 'a>> {
        Box::pin(async move {
            let (reply, response) = oneshot::channel();
            let request = Request {
                method: method.to_owned(),
                params,
                reply,
            };
            if self.freed.is_cancelled() || self.sender.send(request).is_err() {
                return Err(freed());
            }
            tokio::select! {
                () = self.freed.cancelled() => Err(freed()),
                response = response => response.unwrap_or_else(|_| Err(freed())),
            }
        })
    }
}

impl Provider {
    /// Wait for the worker's next request. Fails with `closed` after the
    /// worker stops reading through this provider.
    pub(crate) async fn next(&self) -> Result<Done, AbiError> {
        let request = tokio::select! {
            () = self.freed.cancelled() => None,
            request = async { self.requests.lock().await.recv().await } => request,
        };
        let Some(request) = request else {
            return Err(AbiError::new(
                ErrorCode::Closed,
                "the worker no longer reads through this provider",
            ));
        };
        let id = self.next_id.fetch_add(1, Ordering::Relaxed);
        lock(&self.outstanding).insert(id, request.reply);
        Ok(Done::ProviderRequest {
            id,
            method: request.method,
            params: request.params,
        })
    }

    /// Settle request `id` with `result`.
    pub(crate) fn respond(&self, id: u64, result: Result<Value, Error>) -> Result<(), AbiError> {
        let reply = lock(&self.outstanding)
            .remove(&id)
            .ok_or_else(|| AbiError::unsupported("no outstanding provider request has this id"))?;
        // A worker that has closed no longer awaits the response.
        let _ = reply.send(result);
        Ok(())
    }

    /// Fail outstanding and later requests, and end waits for the next one.
    pub(crate) fn free(&self) {
        self.freed.cancel();
        lock(&self.outstanding).clear();
    }
}
