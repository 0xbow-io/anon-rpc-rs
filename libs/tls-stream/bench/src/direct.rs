use std::future::poll_fn;
use std::net::SocketAddr;
use std::sync::Arc;

use poll_loop::{ByteStream, Net, Runtime, RuntimeConfig};
use tls_client::roots::Roots;
use tls_client::{Client as TlsClient, Config, ServerName};
use tls_client_floor::{Entropy, Floor};

use crate::ours::block_on;
use crate::raw::{ALPN, GROUPS, KEY_SHARES_HYBRID, SUITES, now, roots};
use crate::scenario::{self, Client, NAME, Scenario};

struct NetEntropy(Arc<dyn Net>);

impl Entropy for NetEntropy {
    fn fill(&self, out: &mut [u8]) -> bool {
        self.0.fill_entropy(out).is_ok()
    }
}

type Provider = Floor<NetEntropy>;

struct Direct {
    provider: &'static Provider,
    roots: Arc<Roots>,
    net: Arc<dyn Net>,
}

struct Conn {
    client: TlsClient<'static, Provider, Arc<Roots>>,
    stream: Box<dyn ByteStream>,
    incoming: Vec<u8>,
    filled: usize,
}

impl Conn {
    async fn flush(&mut self) {
        let Self { client, stream, .. } = self;
        loop {
            let pending = client.output();
            if pending.is_empty() {
                return;
            }
            let written = poll_fn(|context| stream.poll_write(context, pending))
                .await
                .expect("writes");
            client.consume_output(written);
        }
    }

    async fn pump(&mut self) {
        if self.filled == 0 {
            let Self {
                stream, incoming, ..
            } = self;
            self.filled = poll_fn(|context| stream.poll_read(context, incoming))
                .await
                .expect("reads");
            assert!(self.filled > 0, "the server closed");
        }
        let used = self
            .client
            .input(&self.incoming[..self.filled])
            .expect("a record");
        self.incoming.copy_within(used..self.filled, 0);
        self.filled -= used;
    }
}

impl Client for Direct {
    type Conn = Conn;

    async fn open(&self, address: SocketAddr) -> Conn {
        let stream = self.net.connect(address).await.expect("connects");
        let config = Config {
            cipher_suites: &SUITES,
            groups: &GROUPS,
            key_shares: &KEY_SHARES_HYBRID,
            alpn: &ALPN,
            verifier: Arc::clone(&self.roots),
            time: now(),
        };
        let client = TlsClient::new(
            self.provider,
            config,
            ServerName::Dns(NAME.as_bytes()),
            None,
        )
        .expect("a client");
        let mut conn = Conn {
            client,
            stream,
            incoming: vec![0; tls_stream::INCOMING_BYTES],
            filled: 0,
        };
        loop {
            conn.flush().await;
            if conn.client.is_connected() {
                return conn;
            }
            conn.pump().await;
        }
    }

    async fn echo(&self, conn: &mut Conn, block: &[u8], back: &mut [u8]) {
        let mut sent = 0;
        while sent < block.len() {
            sent += conn.client.write(&block[sent..]).expect("seals");
            conn.flush().await;
        }
        let mut filled = 0;
        while filled < back.len() {
            let read = conn.client.read(&mut back[filled..]).expect("opens");
            if read == 0 {
                conn.pump().await;
            }
            filled += read;
        }
    }

    async fn close(&self, mut conn: Conn) {
        conn.client.close();
        conn.flush().await;
        poll_fn(|context| conn.stream.poll_close(context))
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
    let client = Direct {
        provider: Box::leak(Box::new(Floor::new(NetEntropy(Arc::clone(&net))))),
        roots: roots(root),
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
