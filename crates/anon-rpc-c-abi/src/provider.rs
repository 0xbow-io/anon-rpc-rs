use std::{collections::HashMap, future::Future, pin::Pin, sync::Arc};

use anon_rpc::{Error, ErrorCode, RpcProvider};
use anon_rpc_wire::Value;
use tokio::sync::{mpsc, oneshot};
use tokio_util::sync::CancellationToken;

use crate::{error::AbiError, handles, operation::Done};

type Reply = oneshot::Sender<Result<Value, Error>>;

struct Request {
    method: String,
    params: Value,
    reply: Reply,
}

pub(crate) struct Provider {
    requests: Option<mpsc::UnboundedReceiver<Request>>,
    outstanding: HashMap<u64, Reply>,
    last_id: u64,
    freed: CancellationToken,
}

#[expect(
    dead_code,
    reason = "no worker reads a specifier since the bundle host left; the provider exports stay until the packages drop them"
)]
struct Bridge {
    sender: mpsc::UnboundedSender<Request>,
    freed: CancellationToken,
}

#[expect(
    dead_code,
    reason = "no worker reads a specifier since the bundle host left; the provider exports stay until the packages drop them"
)]
pub(crate) fn provider() -> (Provider, Arc<dyn RpcProvider>) {
    let (sender, receiver) = mpsc::unbounded_channel();
    let freed = CancellationToken::new();
    let provider = Provider {
        requests: Some(receiver),
        outstanding: HashMap::new(),
        last_id: 0,
        freed: freed.clone(),
    };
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

fn closed() -> AbiError {
    AbiError::new(
        ErrorCode::Closed,
        "the worker no longer reads through this provider",
    )
}

impl Provider {
    pub(crate) fn next(
        &mut self,
        handle: u64,
    ) -> Result<impl Future<Output = Result<Done, AbiError>> + Send + use<>, AbiError> {
        let mut requests = self
            .requests
            .take()
            .ok_or_else(|| AbiError::unsupported("another read of this provider is pending"))?;
        let freed = self.freed.clone();
        Ok(async move {
            let request = tokio::select! {
                () = freed.cancelled() => None,
                request = requests.recv() => request,
            };
            let Some(Request {
                method,
                params,
                reply,
            }) = request
            else {
                let _ = handles::with(handle, move |object| {
                    handles::provider(object).map(|provider| provider.requests = Some(requests))
                });
                return Err(closed());
            };
            let id = handles::with(handle, move |object| {
                let provider = handles::provider(object)?;
                provider.requests = Some(requests);
                provider.last_id += 1;
                provider.outstanding.insert(provider.last_id, reply);
                Some(provider.last_id)
            })
            .map_err(|_| closed())?;
            Ok(Done::ProviderRequest { id, method, params })
        })
    }

    pub(crate) fn respond(
        &mut self,
        id: u64,
        result: Result<Value, Error>,
    ) -> Result<(), AbiError> {
        let reply = self
            .outstanding
            .remove(&id)
            .ok_or_else(|| AbiError::unsupported("no outstanding provider request has this id"))?;
        let _ = reply.send(result);
        Ok(())
    }

    pub(crate) fn free(&mut self) {
        self.freed.cancel();
        self.outstanding.clear();
    }
}
