#![cfg(any(target_os = "macos", target_os = "linux"))]

use std::time::Duration;

use poll_loop::{Runtime, RuntimeConfig};

const RUNTIMES: u32 = 4;
const SETTLE: Duration = Duration::from_millis(50);
const CHECKS_MAX: u32 = 200;

#[cfg(target_os = "macos")]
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

#[cfg(target_os = "linux")]
fn threads() -> usize {
    std::fs::read_dir("/proc/self/task")
        .expect("the task directory")
        .count()
}

#[test]
fn a_dropped_runtime_ends_its_idle_loop_thread() {
    let before = threads();
    for index in 0..RUNTIMES {
        let runtime = Runtime::start(RuntimeConfig {
            name: format!("linger-{index}"),
            storage_dir: None,
        })
        .expect("the loop starts");
        std::thread::sleep(SETTLE);
        drop(runtime);
    }
    let mut after = threads();
    for _ in 0..CHECKS_MAX {
        if after <= before {
            break;
        }
        std::thread::sleep(SETTLE);
        after = threads();
    }
    assert_eq!(
        after, before,
        "every idle loop thread ended with its last handle"
    );
}
