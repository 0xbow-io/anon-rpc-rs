#![cfg(target_os = "linux")]

use std::future::poll_fn;
use std::sync::mpsc::channel;
use std::task::Poll;
use std::time::Duration;

use poll_loop::{Net, Runtime, RuntimeConfig};

const LOOP_NAME: &str = "dropped-sleeps";
const SLEEPS: u64 = 8;
const FIRST_MS: u64 = 100;
const APART_MS: u64 = 20;
const HELD_MS: u64 = 10;
const SETTLE: Duration = Duration::from_millis(20);
const PAST_DEADLINES: Duration = Duration::from_millis(400);
const WAKES_MAX: u64 = 2;

const _: () = assert!(HELD_MS < FIRST_MS);
const _: () = assert!(FIRST_MS + SLEEPS * APART_MS < 400);

fn loop_switches() -> u64 {
    let tasks = std::fs::read_dir("/proc/self/task").expect("the task directory");
    // Bound: one entry for each thread of this process.
    for task in tasks.flatten() {
        let path = task.path();
        let comm = std::fs::read_to_string(path.join("comm")).unwrap_or_default();
        if comm.trim_end() != LOOP_NAME {
            continue;
        }
        let status = std::fs::read_to_string(path.join("status")).expect("the thread's status");
        return status
            .lines()
            .find_map(|line| line.strip_prefix("voluntary_ctxt_switches:"))
            .and_then(|count| count.trim().parse().ok())
            .expect("a voluntary switch count");
    }
    panic!("no thread is named {LOOP_NAME}");
}

#[test]
fn a_dropped_sleep_never_wakes_the_loop() {
    let runtime = Runtime::start(RuntimeConfig {
        name: LOOP_NAME.to_owned(),
        storage_dir: None,
    })
    .expect("the loop starts");
    let net = runtime.clone();
    let (done, finished) = channel();
    runtime
        .spawn(Box::pin(async move {
            let base_ms = net.now_ms();
            let mut sleeps: Vec<_> = (0..SLEEPS)
                .map(|index| net.sleep_until_ms(base_ms + FIRST_MS + index * APART_MS))
                .collect();
            poll_fn(|context| {
                for sleep in &mut sleeps {
                    assert!(sleep.as_mut().poll(context).is_pending());
                }
                Poll::Ready(())
            })
            .await;
            let _held = net.sleep_until_ms(base_ms + HELD_MS).await;
            drop(sleeps);
            let _ = done.send(());
        }))
        .expect("spawns");
    finished.recv().expect("the task reports");
    std::thread::sleep(SETTLE);
    let before = loop_switches();
    std::thread::sleep(PAST_DEADLINES);
    let woken = loop_switches() - before;
    assert!(
        woken <= WAKES_MAX,
        "the loop woke {woken} times for {SLEEPS} dropped sleeps"
    );
    runtime.shutdown();
}
