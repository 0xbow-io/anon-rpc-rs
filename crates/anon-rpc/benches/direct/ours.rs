use std::net::{Ipv4Addr, SocketAddr};
use std::sync::Arc;

use anon_rpc::vectors::{Events, NoEvents, Tor, TorError};
use anon_rpc::{AnonRpcWorker, Body, ErrorCode, Request, TlsRoots};
use poll_loop::{BoxFuture, ByteStream, Net};

use crate::scenario::{self, Client, HOST, Kind, REQUEST, Scenario};

struct Loopback {
    net: Arc<dyn Net>,
}

impl Tor for Loopback {
    fn isolated(&self) -> Arc<dyn Tor> {
        Arc::new(Loopback {
            net: Arc::clone(&self.net),
        })
    }

    fn bootstrap(&self) -> BoxFuture<Result<(), TorError>> {
        Box::pin(async { Ok(()) })
    }

    fn bootstrap_events(&self) -> Events {
        Box::pin(NoEvents)
    }

    fn connect(
        &self,
        _host: String,
        port: u16,
    ) -> BoxFuture<Result<Box<dyn ByteStream>, TorError>> {
        let net = Arc::clone(&self.net);
        Box::pin(async move {
            net.connect(SocketAddr::from((Ipv4Addr::LOCALHOST, port)))
                .await
                .map_err(|error| TorError::new(ErrorCode::NetworkError, error.to_string()))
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
    let net: Arc<dyn Net> = Arc::new(poll_loop::Runtime::start(config).expect("the loop"));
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
    runtime.block_on(async move {
        client.worker.ready().await.expect("the worker is ready");
        scenario::run(client, scenario, timed).await
    })
}
