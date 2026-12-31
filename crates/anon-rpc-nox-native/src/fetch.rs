use std::future::{Future, poll_fn};
use std::pin::pin;
use std::sync::Arc;
use std::task::Poll;

use anon_rpc_nox::directory::{
    self, Answer, Directory, Outcome, Pinned, Times, batch_body, seed_from_pinned,
};
use anon_rpc_nox::kind::{Error, Kind};
use anon_rpc_nox::topology::{Seed, parse_seed};
use poll_loop::Net;
use tls_stream::TlsConfig;

use crate::bounds::{PROVIDER_MS_MAX, SEED_MS_MAX};
use crate::https::{Conn, Method, Request};

pub const SEED_HOST: &str = "api.hisoka.io";
pub const SEED_PATH: &str = "/seed/topology";
pub const PROVIDERS: [(&str, &str); 2] = [
    ("sepolia-rollup.arbitrum.io", "/rpc"),
    ("arbitrum-sepolia-testnet.api.pocket.network", "/"),
];
const JSON: &str = "application/json";
const HEAD_BODY: &[u8] = br#"[{"jsonrpc":"2.0","id":0,"method":"eth_blockNumber","params":[]}]"#;

async fn both<A, B>(first: impl Future<Output = A>, second: impl Future<Output = B>) -> (A, B) {
    let mut first = pin!(first);
    let mut second = pin!(second);
    let mut done_first = None;
    let mut done_second = None;
    poll_fn(|cx| {
        if done_first.is_none()
            && let Poll::Ready(value) = first.as_mut().poll(cx)
        {
            done_first = Some(value);
        }
        if done_second.is_none()
            && let Poll::Ready(value) = second.as_mut().poll(cx)
        {
            done_second = Some(value);
        }
        match (done_first.take(), done_second.take()) {
            (Some(a), Some(b)) => Poll::Ready((a, b)),
            (a, b) => {
                done_first = a;
                done_second = b;
                Poll::Pending
            }
        }
    })
    .await
}

async fn seed(net: &Arc<dyn Net>, tls: &Arc<TlsConfig>) -> Result<Seed, Error> {
    let request = Request {
        method: Method::Get,
        path: SEED_PATH,
        content_type: None,
        body: &[],
        timeout_ms: SEED_MS_MAX,
    };
    let response = Conn::new(SEED_HOST)
        .send(net, tls, request)
        .await
        .map_err(|_| Error::new(Kind::DirectoryUnavailable, "the seed API did not answer"))?;
    if response.status != 200 {
        return Err(Error::new(
            Kind::DirectoryUnavailable,
            "the seed API refused the topology",
        ));
    }
    parse_seed(&response.body)
}

async fn provider(
    net: &Arc<dyn Net>,
    tls: &Arc<TlsConfig>,
    at: usize,
    body: &[u8],
    members: usize,
) -> Outcome {
    let (host, path) = PROVIDERS.get(at).copied().ok_or(Answer::Unavailable)?;
    let request = Request {
        method: Method::Post,
        path,
        content_type: Some(JSON),
        body,
        timeout_ms: PROVIDER_MS_MAX,
    };
    let response = Conn::new(host)
        .send(net, tls, request)
        .await
        .map_err(|_| Answer::Unavailable)?;
    if response.status != 200 {
        return Err(Answer::Unavailable);
    }
    directory::parse_view(&response.body, members)
}

async fn views(
    net: &Arc<dyn Net>,
    tls: &Arc<TlsConfig>,
    pinned: &Pinned,
    seed: &Seed,
) -> [Outcome; 2] {
    let body = batch_body(&pinned.registry, seed);
    let members = seed.members.len();
    let (first, second) = both(
        provider(net, tls, 0, &body, members),
        provider(net, tls, 1, &body, members),
    )
    .await;
    [first, second]
}

async fn head(net: &Arc<dyn Net>, tls: &Arc<TlsConfig>, at: usize) -> Option<u64> {
    let (host, path) = PROVIDERS.get(at).copied()?;
    let request = Request {
        method: Method::Post,
        path,
        content_type: Some(JSON),
        body: HEAD_BODY,
        timeout_ms: PROVIDER_MS_MAX,
    };
    let response = Conn::new(host).send(net, tls, request).await.ok()?;
    (response.status == 200)
        .then(|| directory::parse_head(&response.body))
        .flatten()
}

async fn heads(net: &Arc<dyn Net>, tls: &Arc<TlsConfig>) -> Option<u64> {
    let (first, second) = both(head(net, tls, 0), head(net, tls, 1)).await;
    first.into_iter().chain(second).min()
}

pub async fn fetch(
    net: &Arc<dyn Net>,
    tls: &Arc<TlsConfig>,
    pinned: &Pinned,
) -> Result<Directory, Error> {
    let times = Times {
        unix_s: net.unix_time_s(),
    };
    let seed = match seed(net, tls).await {
        Ok(seed) => seed,
        Err(error)
            if error.kind == Kind::DirectoryUntrusted
                || error.kind == Kind::DirectoryUnavailable =>
        {
            let head = heads(net, tls).await.ok_or(error)?;
            seed_from_pinned(pinned, head, times.unix_s)
        }
        Err(error) => return Err(error),
    };
    let [first, second] = views(net, tls, pinned, &seed).await;
    directory::verify(&seed, [&first, &second], pinned, &times)
}
