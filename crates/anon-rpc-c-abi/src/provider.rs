use std::{
    collections::HashMap,
    future::{Future, poll_fn},
    pin::Pin,
    sync::{
        Arc, Mutex,
        atomic::{AtomicU64, Ordering},
    },
    task::{Poll, Waker},
};

use anon_rpc::{Error, ErrorCode, RpcProvider};
use anon_rpc_wire::{Value, host::WAITERS_MAX};
use channel::{mpsc, oneshot};

use crate::{error::AbiError, error::lock, operation::Done};

pub(crate) const PROVIDER_REQUESTS_MAX: u32 = 64;

type Reply = oneshot::Sender<Result<Value, Error>>;

struct Request {
    method: String,
    params: Value,
    reply: Reply,
}

struct Requests {
    receiver: Option<mpsc::Receiver<Request>>,
    waiting: Vec<Waker>,
}

pub(crate) struct Provider {
    requests: Mutex<Requests>,
    outstanding: Mutex<HashMap<u64, Reply>>,
    next_id: AtomicU64,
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
pub(crate) fn provider() -> (Arc<Provider>, Arc<dyn RpcProvider>) {
    let (sender, receiver) = mpsc::channel(PROVIDER_REQUESTS_MAX);
    let provider = Arc::new(Provider {
        requests: Mutex::new(Requests {
            receiver: Some(receiver),
            waiting: Vec::new(),
        }),
        outstanding: Mutex::default(),
        next_id: AtomicU64::new(1),
    });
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

impl Provider {
    pub(crate) async fn next(&self) -> Result<Done, AbiError> {
        let request = poll_fn(|cx| {
            let mut requests = lock(&self.requests);
            let Some(receiver) = requests.receiver.as_mut() else {
                return Poll::Ready(None);
            };
            let polled = receiver.poll_recv(cx);
            if polled.is_pending() {
                let waiting = &mut requests.waiting;
                if !waiting.iter().any(|waker| waker.will_wake(cx.waker())) {
                    if waiting.len() >= WAITERS_MAX {
                        waiting.remove(0);
                    }
                    waiting.push(cx.waker().clone());
                }
            }
            polled
        })
        .await;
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

    pub(crate) fn respond(&self, id: u64, result: Result<Value, Error>) -> Result<(), AbiError> {
        let reply = lock(&self.outstanding)
            .remove(&id)
            .ok_or_else(|| AbiError::unsupported("no outstanding provider request has this id"))?;
        let _ = reply.send(result);
        Ok(())
    }

    pub(crate) fn free(&self) {
        let (receiver, waiting) = {
            let mut requests = lock(&self.requests);
            (
                requests.receiver.take(),
                std::mem::take(&mut requests.waiting),
            )
        };
        drop(receiver);
        lock(&self.outstanding).clear();
        for waker in waiting {
            waker.wake();
        }
    }
}
