//! A UDP relay in front of a tor-js gateway, one per sample, so a fault cuts one
//! sample's gateway and nothing else. KPS pins the gateway by its certificate
//! hash, not its address, so the worker dials the relay unchanged.

use std::collections::{HashMap, HashSet};
use std::net::{SocketAddr, UdpSocket};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::time::Duration;

/// What a drop does to the flows from before it.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum DropMode {
    /// None forwards again, as when the gateway restarts and loses its peers.
    Restart,
    /// All resume.
    Partition,
}

struct Shared {
    cut: AtomicBool,
    stop: AtomicBool,
    dead: Mutex<HashSet<SocketAddr>>,
    flows: Mutex<HashMap<SocketAddr, Arc<UdpSocket>>>,
    forwarded: AtomicU64,
    dropped: AtomicU64,
}

pub struct Relay {
    /// What to give the worker in place of the gateway.
    pub address: String,
    shared: Arc<Shared>,
}

impl Relay {
    /// Starts a relay for `gateway`, given as `ip:port:certhash`, on loopback. A
    /// browser needs `LOOPBACK_ICE` to reach it.
    pub fn start(gateway: &str) -> Result<Self, String> {
        let bind_ip = "127.0.0.1";
        let mut parts = gateway.splitn(3, ':');
        let (Some(ip), Some(port), Some(hash)) = (parts.next(), parts.next(), parts.next()) else {
            return Err(format!("bad gateway address {gateway}"));
        };
        let upstream: SocketAddr = format!("{ip}:{port}").parse().map_err(|e| format!("{e}"))?;
        let down = UdpSocket::bind((bind_ip, 0)).map_err(|e| format!("bind {bind_ip}: {e}"))?;
        down.set_read_timeout(Some(Duration::from_millis(200)))
            .map_err(|e| e.to_string())?;
        let port = down.local_addr().map_err(|e| e.to_string())?.port();
        let shared = Arc::new(Shared {
            cut: AtomicBool::new(false),
            stop: AtomicBool::new(false),
            dead: Mutex::new(HashSet::new()),
            flows: Mutex::new(HashMap::new()),
            forwarded: AtomicU64::new(0),
            dropped: AtomicU64::new(0),
        });
        let serving = shared.clone();
        let down = Arc::new(down);
        std::thread::spawn(move || relay_loop(&down, upstream, &serving));
        Ok(Self {
            address: format!("{bind_ip}:{port}:{hash}"),
            shared,
        })
    }

    pub fn drop_now(&self, mode: DropMode) {
        self.shared.cut.store(true, Ordering::SeqCst);
        if mode == DropMode::Restart {
            let mut flows = self.shared.flows.lock().unwrap();
            let mut dead = self.shared.dead.lock().unwrap();
            for key in flows.keys() {
                dead.insert(*key);
            }
            flows.clear();
        }
    }

    pub fn restore(&self) {
        self.shared.cut.store(false, Ordering::SeqCst);
    }

    /// Packets forwarded and dropped, so a run can show its fault took effect.
    pub fn counts(&self) -> (u64, u64) {
        (
            self.shared.forwarded.load(Ordering::SeqCst),
            self.shared.dropped.load(Ordering::SeqCst),
        )
    }
}

impl Drop for Relay {
    fn drop(&mut self) {
        self.shared.stop.store(true, Ordering::SeqCst);
    }
}

fn relay_loop(down: &Arc<UdpSocket>, upstream: SocketAddr, shared: &Arc<Shared>) {
    let mut buffer = [0u8; 65_535];
    while !shared.stop.load(Ordering::SeqCst) {
        let Ok((len, from)) = down.recv_from(&mut buffer) else {
            continue;
        };
        let blocked =
            shared.cut.load(Ordering::SeqCst) || shared.dead.lock().unwrap().contains(&from);
        if blocked {
            shared.dropped.fetch_add(1, Ordering::SeqCst);
            continue;
        }
        let up = {
            let mut flows = shared.flows.lock().unwrap();
            match flows.get(&from) {
                Some(up) => up.clone(),
                None => {
                    let Ok(up) = UdpSocket::bind("0.0.0.0:0") else {
                        continue;
                    };
                    let _ = up.set_read_timeout(Some(Duration::from_millis(200)));
                    let up = Arc::new(up);
                    flows.insert(from, up.clone());
                    let reader = up.clone();
                    let down = down.clone();
                    let shared = shared.clone();
                    std::thread::spawn(move || flow_loop(&reader, &down, from, &shared));
                    up
                }
            }
        };
        shared.forwarded.fetch_add(1, Ordering::SeqCst);
        let _ = up.send_to(&buffer[..len], upstream);
    }
}

fn flow_loop(up: &UdpSocket, down: &UdpSocket, client: SocketAddr, shared: &Shared) {
    let mut buffer = [0u8; 65_535];
    while !shared.stop.load(Ordering::SeqCst) && !shared.dead.lock().unwrap().contains(&client) {
        let Ok((len, _)) = up.recv_from(&mut buffer) else {
            continue;
        };
        if shared.cut.load(Ordering::SeqCst) {
            shared.dropped.fetch_add(1, Ordering::SeqCst);
            continue;
        }
        shared.forwarded.fetch_add(1, Ordering::SeqCst);
        let _ = down.send_to(&buffer[..len], client);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn echo() -> SocketAddr {
        let socket = UdpSocket::bind("127.0.0.1:0").unwrap();
        let address = socket.local_addr().unwrap();
        std::thread::spawn(move || {
            let mut buffer = [0u8; 2048];
            while let Ok((len, from)) = socket.recv_from(&mut buffer) {
                let _ = socket.send_to(&buffer[..len], from);
            }
        });
        address
    }

    fn client(relay: &Relay) -> UdpSocket {
        let socket = UdpSocket::bind("127.0.0.1:0").unwrap();
        socket
            .set_read_timeout(Some(Duration::from_millis(300)))
            .unwrap();
        let mut parts = relay.address.rsplitn(2, ':');
        let _hash = parts.next();
        socket.connect(parts.next().unwrap()).unwrap();
        socket
    }

    fn answered(socket: &UdpSocket) -> bool {
        socket.send(b"hi").unwrap();
        let mut buffer = [0u8; 16];
        socket.recv(&mut buffer).is_ok()
    }

    #[test]
    fn partition_resumes_old_flows() {
        let gateway = echo();
        let relay = Relay::start(&format!("{}:{}:hash", gateway.ip(), gateway.port())).unwrap();
        let socket = client(&relay);
        assert!(answered(&socket));
        relay.drop_now(DropMode::Partition);
        assert!(!answered(&socket));
        relay.restore();
        assert!(answered(&socket));
    }

    #[test]
    fn restart_forgets_old_flows_and_takes_new_ones() {
        let gateway = echo();
        let relay = Relay::start(&format!("{}:{}:hash", gateway.ip(), gateway.port())).unwrap();
        let old = client(&relay);
        assert!(answered(&old));
        relay.drop_now(DropMode::Restart);
        relay.restore();
        assert!(!answered(&old));
        let new = client(&relay);
        assert!(answered(&new));
        assert!(relay.counts().1 > 0);
    }
}
