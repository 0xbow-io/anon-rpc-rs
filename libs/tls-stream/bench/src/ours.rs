use std::future::{Future, poll_fn};
use std::net::SocketAddr;
use std::pin::pin;
use std::sync::Arc;
use std::task::{Context, Poll, Wake, Waker};
use std::thread::{self, Thread};

use poll_loop::{ByteStream, Net, Runtime, RuntimeConfig};
use tls_stream::{TlsConfig, TlsStream};

use crate::scenario::{self, Client, NAME, Scenario};

pub(crate) const MOZILLA_ROOTS: &[u8] = include_bytes!("../../crates/tls-stream/src/roots.der");

struct Parker(Thread);

impl Wake for Parker {
    fn wake(self: Arc<Self>) {
        self.0.unpark();
    }

    fn wake_by_ref(self: &Arc<Self>) {
        self.0.unpark();
    }
}

pub(crate) fn block_on<F: Future>(future: F) -> F::Output {
    let mut future = pin!(future);
    let waker = Waker::from(Arc::new(Parker(thread::current())));
    let mut context = Context::from_waker(&waker);
    loop {
        if let Poll::Ready(output) = future.as_mut().poll(&mut context) {
            return output;
        }
        thread::park();
    }
}

struct Ours {
    config: Arc<TlsConfig>,
    net: Arc<dyn Net>,
}

impl Client for Ours {
    type Conn = TlsStream<Box<dyn ByteStream>>;

    async fn open(&self, address: SocketAddr) -> Self::Conn {
        let stream = self.net.connect(address).await.expect("connects");
        tls_stream::connect(&self.config, NAME, stream, &self.net)
            .await
            .expect("a handshake")
    }

    async fn echo(&self, conn: &mut Self::Conn, block: &[u8], back: &mut [u8]) {
        let mut sent = block;
        while !sent.is_empty() {
            let written = poll_fn(|context| conn.poll_write(context, sent))
                .await
                .expect("writes");
            sent = &sent[written..];
        }
        let mut filled = 0;
        while filled < back.len() {
            let read = poll_fn(|context| conn.poll_read(context, &mut back[filled..]))
                .await
                .expect("reads");
            assert!(read > 0, "the echo closed");
            filled += read;
        }
    }

    async fn close(&self, mut conn: Self::Conn) {
        poll_fn(|context| conn.poll_close(context))
            .await
            .expect("closes");
    }
}

pub(crate) fn run(scenario: Scenario, address: SocketAddr, root: &[u8]) -> String {
    let runtime = Runtime::start(RuntimeConfig {
        name: String::from("bench"),
        storage_dir: None,
    })
    .expect("the loop starts");
    let net: Arc<dyn Net> = Arc::new(runtime.clone());
    let mut bundle = MOZILLA_ROOTS.to_vec();
    bundle.extend_from_slice(root);
    let client = Ours {
        config: TlsConfig::from_der_roots(&bundle).expect("the roots"),
        net: Arc::clone(&net),
    };
    let (answer, answered) = channel::oneshot::channel();
    net.spawn(Box::pin(async move {
        let report = scenario::run(&client, scenario, address).await;
        answer.send(report).expect("the bench waits");
    }))
    .expect("spawns");
    block_on(answered).expect("the scenario finishes")
}
