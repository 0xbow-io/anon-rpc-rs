use std::fs::File;
use std::io::{Read, Write};
use std::net::{SocketAddr, TcpStream};
use std::sync::Arc;
use std::time::{SystemTime, UNIX_EPOCH};

use tls_client::roots::Roots;
use tls_client::{CipherSuite, Client as TlsClient, Config, NamedGroup, ServerName};
use tls_client_floor::{Entropy, Floor};
use x509_verify::DateTime;
use x509_verify::der::read_tlv;

use crate::ours::{MOZILLA_ROOTS, block_on};
use crate::scenario::{self, Client, NAME, Scenario};

pub(crate) const SUITES: [CipherSuite; 3] = [
    CipherSuite::Aes128GcmSha256,
    CipherSuite::Aes256GcmSha384,
    CipherSuite::ChaCha20Poly1305Sha256,
];
pub(crate) const GROUPS: [NamedGroup; 4] = [
    NamedGroup::X25519MlKem768,
    NamedGroup::SecP384r1MlKem1024,
    NamedGroup::X25519,
    NamedGroup::Secp384r1,
];
pub(crate) const KEY_SHARES_HYBRID: [NamedGroup; 2] =
    [NamedGroup::X25519MlKem768, NamedGroup::X25519];
const KEY_SHARES_CLASSIC: [NamedGroup; 1] = [NamedGroup::X25519];
pub(crate) const ALPN: [&[u8]; 1] = [b"http/1.1"];

struct Urandom(File);

impl Entropy for Urandom {
    fn fill(&self, out: &mut [u8]) -> bool {
        (&self.0).read_exact(out).is_ok()
    }
}

type Provider = Floor<Urandom>;

struct Raw {
    provider: &'static Provider,
    roots: Arc<Roots>,
    key_shares: &'static [NamedGroup],
}

struct Conn {
    client: TlsClient<'static, Provider, Arc<Roots>>,
    socket: TcpStream,
    incoming: Vec<u8>,
    filled: usize,
}

impl Conn {
    fn flush(&mut self) {
        loop {
            let pending = self.client.output();
            if pending.is_empty() {
                return;
            }
            let written = self.socket.write(pending).expect("writes");
            self.client.consume_output(written);
        }
    }

    fn pump(&mut self) {
        if self.filled == 0 {
            self.filled = self.socket.read(&mut self.incoming).expect("reads");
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

pub(crate) fn now() -> DateTime {
    let seconds = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .expect("after 1970")
        .as_secs();
    let days = seconds / 86_400;
    let rest = seconds % 86_400;
    let shifted = days + 719_468;
    let era = shifted / 146_097;
    let day_of_era = shifted % 146_097;
    let year_of_era =
        (day_of_era - day_of_era / 1460 + day_of_era / 36_524 - day_of_era / 146_096) / 365;
    let day_of_year = day_of_era - (365 * year_of_era + year_of_era / 4 - year_of_era / 100);
    let month_from_march = (5 * day_of_year + 2) / 153;
    let day = day_of_year - (153 * month_from_march + 2) / 5 + 1;
    let month = if month_from_march < 10 {
        month_from_march + 3
    } else {
        month_from_march - 9
    };
    let year = year_of_era + era * 400 + u64::from(month <= 2);
    let narrow = |value: u64| u8::try_from(value).expect("small");
    DateTime {
        year: u16::try_from(year).expect("a year"),
        month: narrow(month),
        day: narrow(day),
        hour: narrow(rest / 3600),
        minute: narrow(rest % 3600 / 60),
        second: narrow(rest % 60),
    }
}

#[expect(
    clippy::unused_async_trait_impl,
    reason = "the blocking baseline fills the same async seam as the other clients"
)]
impl Client for Raw {
    type Conn = Conn;

    async fn open(&self, address: SocketAddr) -> Conn {
        let socket = TcpStream::connect(address).expect("connects");
        socket.set_nodelay(true).expect("no delay");
        let config = Config {
            cipher_suites: &SUITES,
            groups: &GROUPS,
            key_shares: self.key_shares,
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
            socket,
            incoming: vec![0; tls_stream::INCOMING_BYTES],
            filled: 0,
        };
        loop {
            conn.flush();
            if conn.client.is_connected() {
                return conn;
            }
            conn.pump();
        }
    }

    async fn echo(&self, conn: &mut Conn, block: &[u8], back: &mut [u8]) {
        let mut sent = 0;
        while sent < block.len() {
            sent += conn.client.write(&block[sent..]).expect("seals");
            conn.flush();
        }
        let mut filled = 0;
        while filled < back.len() {
            let read = conn.client.read(&mut back[filled..]).expect("opens");
            if read == 0 {
                conn.pump();
            }
            filled += read;
        }
    }

    async fn close(&self, mut conn: Conn) {
        conn.client.close();
        conn.flush();
    }
}

pub(crate) fn roots(root: &[u8]) -> Arc<Roots> {
    let mut bundle = MOZILLA_ROOTS.to_vec();
    bundle.extend_from_slice(root);
    let mut roots = Roots::new();
    let mut at = 0;
    while at < bundle.len() {
        let tlv = read_tlv(&bundle, at).expect("a certificate");
        roots.add(bundle[at..tlv.end].to_vec()).expect("a root");
        at = tlv.end;
    }
    Arc::new(roots)
}

pub(crate) fn run(scenario: Scenario, address: SocketAddr, root: &[u8], hybrid: bool) -> String {
    let entropy = Urandom(File::open("/dev/urandom").expect("an entropy source"));
    let client = Raw {
        provider: Box::leak(Box::new(Floor::new(entropy))),
        roots: roots(root),
        key_shares: if hybrid {
            &KEY_SHARES_HYBRID
        } else {
            &KEY_SHARES_CLASSIC
        },
    };
    block_on(scenario::run(&client, scenario, address))
}
