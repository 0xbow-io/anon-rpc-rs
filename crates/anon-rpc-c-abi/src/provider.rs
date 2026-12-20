use std::{
    collections::HashMap,
    future::{Future, poll_fn},
    pin::Pin,
    sync::Arc,
    task::Poll,
};

use anon_rpc::{Error, ErrorCode, RpcProvider};
use anon_rpc_wire::Value;
use channel::{mpsc, oneshot};

use crate::{error::AbiError, handles, operation::Done};

pub(crate) const PROVIDER_REQUESTS_MAX: u32 = 64;

type Reply = oneshot::Sender<Result<Value, Error>>;

struct Request {
    method: String,
    params: Value,
    reply: Reply,
}

struct Requests {
    receiver: mpsc::Receiver<Request>,
    freed: oneshot::Receiver<()>,
}

pub(crate) struct Provider {
    requests: Option<Requests>,
    outstanding: HashMap<u64, Reply>,
    last_id: u64,
    freed: Option<oneshot::Sender<()>>,
}

#[expect(
    dead_code,
    reason = "no worker reads a specifier since the bundle host left; the provider exports stay until the packages drop them"
)]
struct Bridge {
    sender: mpsc::Sender<Request>,
}

#[expect(
    dead_code,
    reason = "no worker reads a specifier since the bundle host left; the provider exports stay until the packages drop them"
)]
pub(crate) fn provider() -> (Provider, Arc<dyn RpcProvider>) {
    let (sender, receiver) = mpsc::channel(PROVIDER_REQUESTS_MAX);
    let (freed, freed_receiver) = oneshot::channel();
    let provider = Provider {
        requests: Some(Requests {
            receiver,
            freed: freed_receiver,
        }),
        outstanding: HashMap::new(),
        last_id: 0,
        freed: Some(freed),
    };
    (provider, Arc::new(Bridge { sender }))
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
            if self.sender.send(request).await.is_err() {
                return Err(freed());
            }
            response.await.unwrap_or_else(|_| Err(freed()))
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
        Ok(async move {
            let request = poll_fn(|context| {
                if Pin::new(&mut requests.freed).poll(context).is_ready() {
                    return Poll::Ready(None);
                }
                requests.receiver.poll_recv(context)
            })
            .await;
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
        self.freed = None;
        self.requests = None;
        self.outstanding.clear();
    }
}
