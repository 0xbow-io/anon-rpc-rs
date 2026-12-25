#![cfg(unix)]

use std::future::{Future, poll_fn};
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::pin::pin;
use std::sync::Arc;
use std::task::{Context, Poll, Wake, Waker};
use std::thread::{self, Thread};
use std::time::Duration;

use anon_rpc_tor_native::{Config, Dirs, Tor};
use poll_loop::{Net, Runtime, RuntimeConfig};

const MICRODESCS: &str = "microdescs";
const ENTRY: &[u8] = b"onion-key\n";
const DIRECTORY_DEPTH_MAX: usize = 8;
const SETTLE_MS: u64 = 60_000;
const QUIET_MS: u64 = 8_000;
const TURN: Duration = Duration::from_millis(50);

struct Parker(Thread);

impl Wake for Parker {
    fn wake(self: Arc<Self>) {
        self.0.unpark();
    }
}

fn block_on<F: Future>(future: F) -> F::Output {
    let mut future = pin!(future);
    let waker = Waker::from(Arc::new(Parker(thread::current())));
    let mut cx = Context::from_waker(&waker);
    // Bound: the probe waits on the network, and the job's own timeout ends it.
    loop {
        if let Poll::Ready(output) = future.as_mut().poll(&mut cx) {
            return output;
        }
        thread::park_timeout(TURN);
    }
}

fn find_microdescs(root: &Path) -> Option<PathBuf> {
    let mut level = vec![root.to_path_buf()];
    for _ in 0..DIRECTORY_DEPTH_MAX {
        let mut next = Vec::new();
        for dir in level {
            for entry in std::fs::read_dir(dir).into_iter().flatten().flatten() {
                let path = entry.path();
                if path.is_dir() {
                    next.push(path);
                } else if path.file_name().is_some_and(|name| name == MICRODESCS) {
                    return Some(path);
                }
            }
        }
        level = next;
    }
    None
}

fn entries(bytes: &[u8]) -> usize {
    bytes.windows(ENTRY.len()).filter(|w| *w == ENTRY).count()
}

fn boot(root: &Path, settle_ms: u64, done: impl Fn() -> bool) -> u64 {
    let config = RuntimeConfig {
        name: "live-append".into(),
        storage_dir: None,
    };
    let runtime = Runtime::start(config).expect("the runtime");
    let net: Arc<dyn Net> = Arc::new(runtime.clone());
    let dirs = Dirs::under(&root.join("data"), &root.join("cache"));
    let tor = Tor::start(net.clone(), Config::tor_network(), dirs).expect("the client");
    let mut events = tor.events();
    let mut drain = || {
        block_on(poll_fn(|cx| {
            // Bound: the event queue is bounded, and each turn takes one event.
            while let Poll::Ready(Some(_)) = events.poll_next(cx) {}
            Poll::Ready(())
        }));
    };
    let started_ms = net.now_ms();
    block_on(tor.bootstrap()).expect("the bootstrap");
    let ready_ms = net.now_ms() - started_ms;
    let until_ms = net.now_ms() + settle_ms;
    // Bound: the loop ends by `until_ms`.
    while net.now_ms() < until_ms && !done() {
        drain();
        thread::sleep(TURN);
    }
    drain();
    block_on(tor.close());
    runtime.shutdown();
    ready_ms
}

fn temp_root() -> PathBuf {
    let root =
        std::env::temp_dir().join(format!("anon-rpc-tor-native-append-{}", std::process::id()));
    std::fs::remove_dir_all(&root).ok();
    root
}

#[test]
#[ignore = "a live probe: it reaches the real Tor network"]
fn a_cut_microdescriptor_file_grows_back_by_appending() {
    let root = temp_root();
    let ready_ms = boot(&root, SETTLE_MS, || find_microdescs(&root).is_some());
    let file = find_microdescs(&root).expect("the first boot stores the microdescriptors");
    let whole = std::fs::read(&file).expect("the stored microdescriptors");
    println!(
        "boot 1: ready {ready_ms} ms, stored {} bytes, {} entries",
        whole.len(),
        entries(&whole)
    );
    let cut = (whole.len() / 2..whole.len())
        .find(|&at| whole[at..].starts_with(ENTRY))
        .expect("an entry in the second half");
    std::fs::write(&file, &whole[..cut]).expect("the cut");
    let inode = std::fs::metadata(&file).expect("the cut file").ino();
    let grown = || std::fs::metadata(&file).is_ok_and(|m| m.len() > cut as u64);
    let ready_ms = boot(&root, SETTLE_MS, grown);
    let after = std::fs::read(&file).expect("the appended microdescriptors");
    let same_file = std::fs::metadata(&file).expect("the appended file").ino() == inode;
    println!(
        "boot 2: ready {ready_ms} ms, stored {} bytes, {} entries, same file {same_file}",
        after.len(),
        entries(&after)
    );
    let ready_ms = boot(&root, QUIET_MS, || false);
    let last = std::fs::read(&file).expect("the microdescriptors after a third boot");
    println!("boot 3: ready {ready_ms} ms, stored {} bytes", last.len());
    std::fs::remove_dir_all(&root).ok();
    assert!(
        same_file,
        "the second boot replaced the file instead of appending"
    );
    assert!(
        after.starts_with(&whole[..cut]),
        "the append changed the kept entries"
    );
    assert!(
        entries(&after) >= entries(&whole),
        "entries are missing after the append"
    );
    assert_eq!(last, after, "the third boot rewrote the file");
}
