use std::future::Future;
use std::pin::Pin;
use std::sync::Arc;
use std::task::{Context, Poll};

use anon_rpc_nym::kind::Kind;
use anon_rpc_nym::route::Entry;
use poll_loop::{BoxFuture, ByteStream, Net, NetError};
use tls_stream::TlsConfig;

use crate::bounds::{DIAL_HEDGE_MS, DIAL_MS_MAX, GATEWAY_ADDRESSES_MAX};
use crate::failure::Failure;

pub(crate) struct Door {
    pub(crate) host: String,
    pub(crate) port: u16,
    pub(crate) tls: bool,
}

impl Door {
    pub(crate) fn of(entry: &Entry) -> Door {
        Door {
            host: entry.host.clone(),
            port: entry.wss_port.unwrap_or(entry.ws_port),
            tls: entry.wss_port.is_some(),
        }
    }
}

pub(crate) enum Missed {
    Failed(Failure),
    Silent(Failure),
}

pub(crate) type Dialing = BoxFuture<Result<Box<dyn ByteStream>, Missed>>;

type Attempt = BoxFuture<Result<Box<dyn ByteStream>, Failure>>;

struct Dial {
    net: Arc<dyn Net>,
    tls: Arc<TlsConfig>,
    door: Arc<Door>,
    attempts: Vec<Attempt>,
    hedge: Option<Timer>,
    limit: Timer,
}

type Timer = BoxFuture<Result<(), NetError>>;

pub(crate) fn dial(net: Arc<dyn Net>, tls: Arc<TlsConfig>, door: Door) -> Dialing {
    let door = Arc::new(door);
    let started_ms = net.now_ms();
    let hedge = net.sleep_until_ms(started_ms.saturating_add(DIAL_HEDGE_MS));
    let limit = net.sleep_until_ms(started_ms.saturating_add(DIAL_MS_MAX));
    let first = attempt(Arc::clone(&net), Arc::clone(&tls), Arc::clone(&door), 0);
    Box::pin(Dial {
        net,
        tls,
        door,
        attempts: vec![first],
        hedge: Some(hedge),
        limit,
    })
}

impl Door {
    fn unavailable(&self, what: &str) -> Failure {
        let detail = format!("the gateway {}:{} {what}", self.host, self.port);
        Failure::nym(Kind::GatewayUnavailable, detail)
    }
}

impl Dial {
    fn poll_attempts(&mut self, cx: &mut Context<'_>) -> Poll<<Attempt as Future>::Output> {
        let mut index = 0;
        let mut last = None;
        // Bound: each pass advances or shortens a list of at most two attempts.
        while let Some(attempt) = self.attempts.get_mut(index) {
            match attempt.as_mut().poll(cx) {
                Poll::Pending => index += 1,
                Poll::Ready(Ok(stream)) => return Poll::Ready(Ok(stream)),
                Poll::Ready(Err(failure)) => {
                    last = Some(failure);
                    drop(self.attempts.swap_remove(index));
                }
            }
        }
        match last {
            Some(failure) if self.attempts.is_empty() => Poll::Ready(Err(failure)),
            _ => Poll::Pending,
        }
    }
}

impl Future for Dial {
    type Output = <Dialing as Future>::Output;

    fn poll(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Self::Output> {
        if let Poll::Ready(dialed) = self.poll_attempts(cx) {
            return Poll::Ready(dialed.map_err(Missed::Failed));
        }
        if let Some(hedge) = &mut self.hedge
            && hedge.as_mut().poll(cx).is_ready()
        {
            self.hedge = None;
            if !sim_canary!("slow-dial-never-hedged") {
                let (net, tls) = (Arc::clone(&self.net), Arc::clone(&self.tls));
                let second = attempt(net, tls, Arc::clone(&self.door), 1);
                self.attempts.push(second);
                if let Poll::Ready(dialed) = self.poll_attempts(cx) {
                    return Poll::Ready(dialed.map_err(Missed::Failed));
                }
            }
        }
        if self.limit.as_mut().poll(cx).is_ready() && !sim_canary!("dial-unbounded") {
            let silent = self.door.unavailable("did not answer in time");
            return Poll::Ready(Err(Missed::Silent(silent)));
        }
        Poll::Pending
    }
}

fn attempt(net: Arc<dyn Net>, tls: Arc<TlsConfig>, door: Arc<Door>, skip: usize) -> Attempt {
    Box::pin(async move {
        let addresses = net.resolve(&door.host, door.port).await;
        let mut addresses =
            addresses.map_err(|error| door.unavailable(&format!("did not resolve: {error}")))?;
        addresses.truncate(GATEWAY_ADDRESSES_MAX);
        let count = addresses.len().max(1);
        addresses.rotate_left(skip % count);
        let mut last = door.unavailable("has no address");
        for address in addresses {
            let stream = match net.connect(address).await {
                Ok(stream) => stream,
                Err(error) => {
                    last = door.unavailable(&format!("refused the connection: {error}"));
                    continue;
                }
            };
            if !door.tls {
                return Ok(stream);
            }
            match tls_stream::connect(&tls, &door.host, stream, &net).await {
                Ok(stream) => return Ok(Box::new(stream) as Box<dyn ByteStream>),
                Err(error) => {
                    last = door.unavailable(&format!("failed its TLS handshake: {error}"));
                }
            }
        }
        Err(last)
    })
}
