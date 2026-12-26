use std::net::SocketAddr;
use std::time::Instant;

pub(crate) const NAME: &str = "bench.test";
pub(crate) const HANDSHAKES: u32 = 200;
pub(crate) const TRANSFERS: u32 = 32;
pub(crate) const TRANSFER_BYTES: usize = 1 << 20;
pub(crate) const BLOCK_BYTES: usize = 64 * 1024;
pub(crate) const HELD: u32 = 64;
pub(crate) const HELD_ECHO_BYTES: usize = 1024;
#[cfg(feature = "heap")]
pub(crate) const LARGE_ECHO_BYTES: usize = 64 * 1024;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Scenario {
    Handshake,
    Transfer,
    Hold,
    Heap,
}

pub(crate) const SCENARIOS: [(&str, Scenario); 4] = [
    ("handshake", Scenario::Handshake),
    ("transfer-1mib", Scenario::Transfer),
    ("hold-64", Scenario::Hold),
    ("heap-64", Scenario::Heap),
];

pub(crate) trait Client {
    type Conn;

    async fn open(&self, address: SocketAddr) -> Self::Conn;

    async fn echo(&self, conn: &mut Self::Conn, block: &[u8], back: &mut [u8]);

    async fn close(&self, conn: Self::Conn);
}

#[derive(Debug, Default)]
pub(crate) struct Timings {
    open_us: Vec<f64>,
    echo_s: f64,
    echoed_bytes: usize,
    wall_s: f64,
}

impl Timings {
    pub(crate) fn report(mut self) -> String {
        self.open_us.sort_by(f64::total_cmp);
        let count = self.open_us.len();
        let mean = self.open_us.iter().sum::<f64>() / f64::from(u32::try_from(count).expect("few"));
        let median = self.open_us[count / 2];
        let mut line = format!(
            "{:.6} wall s, open mean {mean:.0} us p50 {median:.0} us",
            self.wall_s
        );
        if self.echoed_bytes >= TRANSFER_BYTES {
            let mib = f64::from(u32::try_from(self.echoed_bytes >> 20).expect("small"));
            let rate = mib / self.echo_s;
            line = format!("{line}, echo {rate:.0} MiB/s");
        }
        line
    }
}

async fn timed_open<C: Client>(client: &C, address: SocketAddr, timings: &mut Timings) -> C::Conn {
    let start = Instant::now();
    let conn = client.open(address).await;
    timings.open_us.push(start.elapsed().as_secs_f64() * 1e6);
    conn
}

async fn timed_echo<C: Client>(
    client: &C,
    conn: &mut C::Conn,
    bytes: usize,
    timings: &mut Timings,
) {
    let block = vec![0x5a_u8; BLOCK_BYTES.min(bytes)];
    let mut back = vec![0_u8; block.len()];
    let start = Instant::now();
    let mut left = bytes;
    while left > 0 {
        let size = left.min(block.len());
        client.echo(conn, &block[..size], &mut back[..size]).await;
        assert_eq!(back[..size], block[..size], "the echo matches");
        left -= size;
    }
    timings.echo_s += start.elapsed().as_secs_f64();
    timings.echoed_bytes += bytes;
}

pub(crate) async fn run<C: Client>(client: &C, scenario: Scenario, address: SocketAddr) -> String {
    let mut timings = Timings::default();
    let start = Instant::now();
    match scenario {
        Scenario::Handshake => {
            for _ in 0..HANDSHAKES {
                let conn = timed_open(client, address, &mut timings).await;
                client.close(conn).await;
            }
        }
        Scenario::Transfer => {
            for _ in 0..TRANSFERS {
                let mut conn = timed_open(client, address, &mut timings).await;
                timed_echo(client, &mut conn, TRANSFER_BYTES, &mut timings).await;
                client.close(conn).await;
            }
        }
        Scenario::Hold => {
            let mut held = Vec::new();
            for _ in 0..HELD {
                held.push(timed_open(client, address, &mut timings).await);
            }
            for conn in &mut held {
                timed_echo(client, conn, HELD_ECHO_BYTES, &mut timings).await;
            }
            for conn in held {
                client.close(conn).await;
            }
        }
        #[cfg(feature = "heap")]
        Scenario::Heap => return heap_phases(client, address).await,
        #[cfg(not(feature = "heap"))]
        Scenario::Heap => return String::from("heap-64 needs --features heap"),
    }
    timings.wall_s = start.elapsed().as_secs_f64();
    timings.report()
}

#[cfg(feature = "heap")]
async fn echo_each<C: Client>(client: &C, held: &mut [C::Conn], sent: usize, read: usize) {
    let block = vec![0x5a_u8; sent];
    let mut back = vec![0_u8; read];
    for conn in held {
        client.echo(conn, &block, &mut back).await;
    }
}

#[cfg(feature = "heap")]
async fn heap_phases<C: Client>(client: &C, address: SocketAddr) -> String {
    use crate::heap::{reset_peak, snapshot};
    let warm = client.open(address).await;
    client.close(warm).await;
    let base = snapshot();
    reset_peak();
    let per = |live: u64| live.saturating_sub(base.live_bytes) / u64::from(HELD);
    let mut held = Vec::new();
    for _ in 0..HELD {
        held.push(client.open(address).await);
    }
    let opened = snapshot();
    echo_each(client, &mut held, HELD_ECHO_BYTES, HELD_ECHO_BYTES).await;
    let small = snapshot();
    reset_peak();
    echo_each(client, &mut held, LARGE_ECHO_BYTES, 0).await;
    let writing = snapshot();
    echo_each(client, &mut held, 0, 1).await;
    let reading = snapshot();
    echo_each(client, &mut held, 0, LARGE_ECHO_BYTES - 1).await;
    let after = snapshot();
    for conn in held {
        client.close(conn).await;
    }
    format!(
        "idle {} B/conn, open peak {} B/conn, after 1 KiB echo {} B/conn, writing {} B/conn, \
         reading {} B/conn, after 64 KiB echo {} B/conn, transfer peak {} B/conn, allocations {}",
        per(opened.live_bytes),
        per(opened.peak_bytes),
        per(small.live_bytes),
        per(writing.live_bytes),
        per(reading.live_bytes),
        per(after.live_bytes),
        per(after.peak_bytes),
        after.allocations - base.allocations
    )
}
