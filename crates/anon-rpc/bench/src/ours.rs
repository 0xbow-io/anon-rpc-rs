use std::future::{Future, poll_fn};
use std::net::{Ipv4Addr, SocketAddr};
use std::pin::pin;
use std::sync::Arc;
use std::task::Poll;

use tokio::io::Interest;
use tokio::io::unix::AsyncFd;

use anon_rpc::vectors::{Events, NoEvents, Name, Network, NetworkError};
use anon_rpc::{AnonRpcWorker, Body, ErrorCode, Request, TlsRoots};
use poll_loop::{BoxFuture, ByteStream, Net};

use crate::scenario::{self, Client, HOST, Kind, REQUEST, Scenario};

struct Loopback {
    net: Arc<dyn Net>,
}

impl Network for Loopback {
    fn name(&self) -> Name {
        Name::Tor
    }

    fn isolated(&self) -> Arc<dyn Network> {
        Arc::new(Loopback {
            net: Arc::clone(&self.net),
        })
    }

    fn bootstrap(&self) -> BoxFuture<Result<(), NetworkError>> {
        Box::pin(async { Ok(()) })
    }

    fn bootstrap_events(&self) -> Events {
        Box::pin(NoEvents)
    }

    fn connect(
        &self,
        _host: String,
        port: u16,
    ) -> BoxFuture<Result<Box<dyn ByteStream>, NetworkError>> {
        let net = Arc::clone(&self.net);
        Box::pin(async move {
            net.connect(SocketAddr::from((Ipv4Addr::LOCALHOST, port)))
                .await
                .map_err(|error| NetworkError::new(Name::Tor, ErrorCode::NetworkError, error.to_string()))
        })
    }
}

struct Ours {
    worker: AnonRpcWorker,
    base: String,
}

impl Client for Ours {
    async fn call(&self, kind: Kind) -> usize {
        let url = format!("{}{}", self.base, kind.path());
        let request = match kind {
            Kind::Small | Kind::Cold => Request::post(url)
                .header("content-type", "application/json")
                .expect("a header")
                .with_body(Body::from(REQUEST)),
            Kind::Big => Request::get(url),
        };
        let response = self.worker.fetch(request).await.expect("a response");
        assert_eq!(response.status(), 200);
        response.into_body().bytes().await.expect("the body").len()
    }
}

pub(crate) fn run(scenario: Scenario, port: u16, root: &[u8], timed: bool) -> String {
    let config = poll_loop::RuntimeConfig {
        name: "anon-rpc-bench".to_owned(),
        storage_dir: None,
    };
    let runtime = poll_loop::Runtime::start(config).expect("the loop");
    let driver = (std::env::var("BENCH_DRIVER").as_deref() != Ok("0"))
        .then(|| runtime.driver().expect("a driver on this thread"));
    let net: Arc<dyn Net> = Arc::new(runtime);
    let tor = Arc::new(Loopback {
        net: Arc::clone(&net),
    });
    let roots = TlsRoots::from_der_roots(root).expect("the bench root");
    let worker = AnonRpcWorker::for_tests(tor, Some(net), Some(&roots));
    let client = Ours {
        worker,
        base: format!("https://{HOST}:{port}"),
    };
    let runtime = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .expect("a current-thread runtime");
    runtime.block_on(turning(driver, async move {
        client.worker.ready().await.expect("the worker is ready");
        scenario::run(client, scenario, timed).await
    }))
}

const TURNS_MAX: u32 = 64;

#[expect(
    deprecated,
    reason = "the AsyncFd owns the driver, so the queue it registers stays open until the registration ends"
)]
fn register(driver: poll_loop::Driver) -> AsyncFd<poll_loop::Driver> {
    AsyncFd::with_interest(driver, Interest::READABLE).expect("the driver's queue registers")
}

async fn turning<F: Future>(driver: Option<poll_loop::Driver>, work: F) -> F::Output {
    let Some(driver) = driver else {
        return work.await;
    };
    let mut queue = register(driver);
    let mut work = pin!(work);
    poll_fn(|context| {
        for _ in 0..TURNS_MAX {
            let Poll::Ready(ready) = queue.poll_read_ready_mut(context) else {
                break;
            };
            let mut guard = ready.expect("the queue's readiness");
            guard.get_inner_mut().turn();
            guard.clear_ready();
        }
        work.as_mut().poll(context)
    })
    .await
}
