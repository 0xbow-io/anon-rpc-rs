use std::future::Future;
use std::sync::Arc;
use std::time::Instant;

pub(crate) const HOST: &str = "localhost";
pub(crate) const REQUEST: &[u8] = br#"{"jsonrpc":"2.0","id":1,"method":"eth_getBalance","params":["0x00000000219ab540356cbb839cbe05303d7705fa","latest"]}"#;
pub(crate) const RESPONSE: &[u8] = br#"{"jsonrpc":"2.0","id":1,"result":"0x000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001"}"#;
pub(crate) const BIG_MIB: u32 = 1;
pub(crate) const BIG_BYTES: usize = (BIG_MIB as usize) << 20;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Kind {
    Small,
    Big,
    Cold,
}

impl Kind {
    pub(crate) fn path(self) -> &'static str {
        match self {
            Kind::Small => "/rpc",
            Kind::Big => "/big",
            Kind::Cold => "/cold",
        }
    }

    pub(crate) fn expected_bytes(self) -> usize {
        match self {
            Kind::Small | Kind::Cold => RESPONSE.len(),
            Kind::Big => BIG_BYTES,
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct Scenario {
    pub(crate) name: &'static str,
    pub(crate) kind: Kind,
    pub(crate) callers: u32,
    pub(crate) requests: u32,
    pub(crate) warmup: u32,
}

pub(crate) const SCENARIOS: [Scenario; 5] = [
    Scenario {
        name: "small-seq",
        kind: Kind::Small,
        callers: 1,
        requests: 20_000,
        warmup: 200,
    },
    Scenario {
        name: "small-c8",
        kind: Kind::Small,
        callers: 8,
        requests: 40_000,
        warmup: 50,
    },
    Scenario {
        name: "small-c64",
        kind: Kind::Small,
        callers: 64,
        requests: 64_000,
        warmup: 10,
    },
    Scenario {
        name: "big-seq",
        kind: Kind::Big,
        callers: 1,
        requests: 400,
        warmup: 10,
    },
    Scenario {
        name: "cold",
        kind: Kind::Cold,
        callers: 1,
        requests: 1_000,
        warmup: 20,
    },
];

pub(crate) fn find(name: &str) -> Scenario {
    *SCENARIOS
        .iter()
        .find(|scenario| scenario.name == name)
        .unwrap_or_else(|| panic!("no scenario {name}"))
}

pub(crate) trait Client: Send + Sync + 'static {
    fn call(&self, kind: Kind) -> impl Future<Output = usize> + Send;
}

async fn caller<C: Client>(client: Arc<C>, kind: Kind, warmup: u32, requests: u32) -> Vec<u64> {
    for _ in 0..warmup {
        assert_eq!(client.call(kind).await, kind.expected_bytes());
    }
    let mut latencies_ns = Vec::new();
    for _ in 0..requests {
        let started = Instant::now();
        assert_eq!(client.call(kind).await, kind.expected_bytes());
        latencies_ns.push(u64::try_from(started.elapsed().as_nanos()).expect("short"));
    }
    latencies_ns
}

async fn round<C: Client>(client: &Arc<C>, scenario: Scenario, warmup: u32, each: u32) -> Vec<u64> {
    let handles: Vec<_> = (0..scenario.callers)
        .map(|_| tokio::spawn(caller(Arc::clone(client), scenario.kind, warmup, each)))
        .collect();
    let mut all = Vec::new();
    for handle in handles {
        all.extend(handle.await.expect("a caller finishes"));
    }
    all
}

pub(crate) async fn run<C: Client>(client: C, scenario: Scenario, timed: bool) -> String {
    let client = Arc::new(client);
    round(&client, scenario, scenario.warmup, 0).await;
    if !timed {
        return format!("threads {}", threads());
    }
    let scale: u32 = std::env::var("BENCH_SCALE")
        .ok()
        .and_then(|scale| scale.parse().ok())
        .unwrap_or(1);
    let each = scenario.requests * scale / scenario.callers;
    let allocations = crate::counting::allocations();
    let started = Instant::now();
    let mut latencies_ns = round(&client, scenario, 0, each).await;
    let wall_s = started.elapsed().as_secs_f64();
    let allocations = crate::counting::allocations() - allocations;
    let threads = threads();
    let (live_bytes, peak_bytes) = crate::counting::heap_bytes();
    latencies_ns.sort_unstable();
    let count = latencies_ns.len();
    let at = |permille: usize| -> f64 {
        let index = (count * permille / 1000).min(count - 1);
        f64::from(u32::try_from(latencies_ns[index]).unwrap_or(u32::MAX)) / 1000.0
    };
    let requests = f64::from(u32::try_from(count).expect("few"));
    let mut line = format!(
        "rps {:.0} p50 {:.1}us p99 {:.1}us threads {threads} allocs/req {:.1} heap {}/{}KiB",
        requests / wall_s,
        at(500),
        at(990),
        f64::from(u32::try_from(allocations).unwrap_or(u32::MAX)) / requests,
        live_bytes / 1024,
        peak_bytes / 1024,
    );
    if scenario.kind == Kind::Big {
        let mib = requests * f64::from(BIG_MIB);
        line = format!("{line} rate {:.0}MiB/s", mib / wall_s);
    }
    line
}

fn threads() -> usize {
    let output = std::process::Command::new("ps")
        .args(["-M", "-p", &std::process::id().to_string()])
        .output()
        .expect("ps runs");
    String::from_utf8_lossy(&output.stdout)
        .lines()
        .count()
        .saturating_sub(1)
}
