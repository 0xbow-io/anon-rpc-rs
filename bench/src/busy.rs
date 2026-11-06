//! Busy cores over a window, from `iostat`.

use std::io::{BufRead, BufReader};
use std::process::{Child, Command, Stdio};
use std::sync::{Arc, Mutex};
use std::time::Instant;

pub struct Busy {
    child: Child,
    samples: Arc<Mutex<Vec<(Instant, f64)>>>,
}

impl Busy {
    pub fn start() -> Result<Self, String> {
        let cores = std::thread::available_parallelism().map_or(16, |n| n.get()) as f64;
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
            // The first report averages since boot, so it is dropped.
            let mut seen = 0;
            for line in BufReader::new(stdout).lines().map_while(Result::ok) {
                if let Some(idle) = idle_percent(&line) {
                    seen += 1;
                    if seen > 1 {
                        let busy = (100.0 - idle) * cores / 100.0;
                        sink.lock().unwrap().push((Instant::now(), busy));
                    }
                }
            }
        });
        Ok(Self { child, samples })
    }

    /// Mean busy cores since `since`, once a sample has landed.
    pub fn since(&self, since: Instant) -> Option<f64> {
        let samples = self.samples.lock().unwrap();
        let window: Vec<f64> = samples
            .iter()
            .filter(|(at, _)| *at >= since)
            .map(|(_, busy)| *busy)
            .collect();
        (!window.is_empty()).then(|| window.iter().sum::<f64>() / window.len() as f64)
    }
}

impl Drop for Busy {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// The idle percent in a line of `iostat -c N`. The last columns are user,
/// system, idle, and three load averages, and header lines have no numbers
/// there.
fn idle_percent(line: &str) -> Option<f64> {
    let fields: Vec<&str> = line.split_whitespace().collect();
    if fields.len() < 6 {
        return None;
    }
    let idle = fields[fields.len() - 4];
    if !idle.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    idle.parse().ok()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reads_iostats_real_lines() {
        let line = "    4.79 5803 27.13     0.00    0  0.00     0.00    0  0.00  86 14  0  23.69 11.05 7.90";
        assert_eq!(idle_percent(line), Some(0.0));
        let line = "   33.11   12  0.39     0.00    0  0.00     0.00    0  0.00   7  3 90   5.01 6.10 7.20";
        assert_eq!(idle_percent(line), Some(90.0));
        assert_eq!(
            idle_percent(
                "              disk0               disk4               disk5       cpu    load average"
            ),
            None
        );
        assert_eq!(
            idle_percent(
                "    KB/t  tps  MB/s     KB/t  tps  MB/s     KB/t  tps  MB/s  us sy id   1m   5m   15m"
            ),
            None
        );
    }
}
