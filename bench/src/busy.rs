use crate::stats::len_f64;
use std::io::{BufRead, BufReader};
use std::process::{Child, Command, Stdio};
use std::sync::{Arc, Mutex, PoisonError};
use std::time::Instant;

const CORES_UNKNOWN: u32 = 16;
const SINCE_BOOT_REPORTS: u32 = 1;
const CPU_AND_LOAD_FIELDS: usize = 6;
const IDLE_FROM_END: usize = 3;

pub(crate) struct Busy {
    child: Child,
    samples: Arc<Mutex<Vec<(Instant, f64)>>>,
}

impl Busy {
    pub(crate) fn start() -> Result<Self, String> {
        let cores = f64::from(
            std::thread::available_parallelism().map_or(CORES_UNKNOWN, |n| {
                u32::try_from(n.get()).unwrap_or(u32::MAX)
            }),
        );
        let mut child = Command::new("iostat")
            .args(["-c", "100000", "-w", "2"])
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .map_err(|e| format!("iostat: {e}"))?;
        let stdout = child.stdout.take().ok_or("iostat gave no stdout")?;
        let samples = Arc::new(Mutex::new(Vec::new()));
        let sink = samples.clone();
        std::thread::spawn(move || {
            let mut seen: u32 = 0;
            for line in BufReader::new(stdout).lines().map_while(Result::ok) {
                if let Some(idle) = idle_percent(&line) {
                    seen = seen.saturating_add(1);
                    if seen > SINCE_BOOT_REPORTS {
                        let busy = (100.0 - idle) * cores / 100.0;
                        sink.lock()
                            .unwrap_or_else(PoisonError::into_inner)
                            .push((Instant::now(), busy));
                    }
                }
            }
        });
        Ok(Self { child, samples })
    }

    pub(crate) fn since(&self, since: Instant) -> Option<f64> {
        let samples = self.samples.lock().unwrap_or_else(PoisonError::into_inner);
        let window: Vec<f64> = samples
            .iter()
            .filter(|(at, _)| *at >= since)
            .map(|(_, busy)| *busy)
            .collect();
        (!window.is_empty()).then(|| window.iter().sum::<f64>() / len_f64(window.len()))
    }
}

impl Drop for Busy {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

fn idle_percent(line: &str) -> Option<f64> {
    let fields: Vec<&str> = line.split_whitespace().collect();
    if fields.len() < CPU_AND_LOAD_FIELDS {
        return None;
    }
    let idle = fields.iter().rev().nth(IDLE_FROM_END)?;
    if !idle.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    idle.parse().ok()
}

#[cfg(test)]
mod tests {
    use serde_json::Value;

    use super::idle_percent;

    #[test]
    fn reads_iostats_real_lines() {
        let vectors: Value = serde_json::from_str(include_str!("../vectors/busy.json")).unwrap();
        let cases = vectors["idle_percent"].as_array().unwrap();
        assert!(!cases.is_empty(), "busy.json has no idle_percent cases");
        for case in cases {
            let idle = idle_percent(case["line"].as_str().unwrap());
            assert_eq!(idle, case["idle"].as_f64(), "{}", case["name"]);
        }
    }
}
