use std::collections::{HashMap, HashSet};
use std::net::{SocketAddr, UdpSocket};
use std::sync::mpsc::{Receiver, SyncSender, TryRecvError, sync_channel};
use std::time::Duration;

const UDP_PAYLOAD_LEN_MAX: usize = 65_535;
const STOP_CHECK_INTERVAL: Duration = Duration::from_millis(200);
const RELAY_MAILBOX_CAPACITY: usize = 1024;

#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) enum DropMode {
    Restart,
    Partition,
}

enum Event {
    FromClient {
        from: SocketAddr,
        datagram: Vec<u8>,
    },
    FromGateway {
        client: SocketAddr,
        datagram: Vec<u8>,
    },
    Drop(DropMode),
    Restore,
    Counts(SyncSender<(u64, u64)>),
    Stop,
}

pub(crate) struct Relay {
    pub(crate) address: String,
    mailbox: SyncSender<Event>,
}

struct Flow {
    up: UdpSocket,
    _running: SyncSender<()>,
}

struct Owner {
    down: UdpSocket,
    upstream: SocketAddr,
    mailbox: SyncSender<Event>,
    cut: bool,
    dead: HashSet<SocketAddr>,
    flows: HashMap<SocketAddr, Flow>,
    forwarded: u64,
    dropped: u64,
}

impl Relay {
    pub(crate) fn start(gateway: &str) -> Result<Self, String> {
        let bind_ip = "127.0.0.1";
        let mut parts = gateway.splitn(3, ':');
        let (Some(ip), Some(port), Some(hash)) = (parts.next(), parts.next(), parts.next()) else {
            return Err(format!("bad gateway address {gateway}"));
        };
        let upstream: SocketAddr = format!("{ip}:{port}").parse().map_err(|e| format!("{e}"))?;
        let down = UdpSocket::bind((bind_ip, 0)).map_err(|e| format!("bind {bind_ip}: {e}"))?;
        down.set_read_timeout(Some(STOP_CHECK_INTERVAL))
            .map_err(|e| e.to_string())?;
        let port = down.local_addr().map_err(|e| e.to_string())?.port();
        let reader = down.try_clone().map_err(|e| e.to_string())?;
        let (mailbox, inbox) = sync_channel(RELAY_MAILBOX_CAPACITY);
        let (running, run) = sync_channel(1);
        let owner = Owner {
            down,
            upstream,
            mailbox: mailbox.clone(),
            cut: false,
            dead: HashSet::new(),
            flows: HashMap::new(),
            forwarded: 0,
            dropped: 0,
        };
        std::thread::spawn(move || owner.serve(&inbox, running));
        let sink = mailbox.clone();
        std::thread::spawn(move || {
            pump(&reader, &run, &sink, |from, datagram| Event::FromClient {
                from,
                datagram,
            });
        });
        Ok(Self {
            address: format!("{bind_ip}:{port}:{hash}"),
            mailbox,
        })
    }

    pub(crate) fn drop_now(&self, mode: DropMode) {
        let _ = self.mailbox.send(Event::Drop(mode));
    }

    pub(crate) fn restore(&self) {
        let _ = self.mailbox.send(Event::Restore);
    }

    pub(crate) fn counts(&self) -> (u64, u64) {
        let (reply, answer) = sync_channel(1);
        if self.mailbox.send(Event::Counts(reply)).is_err() {
            return (0, 0);
        }
        answer.recv().unwrap_or((0, 0))
    }
}

impl Drop for Relay {
    fn drop(&mut self) {
        let _ = self.mailbox.send(Event::Stop);
    }
}

impl Owner {
    fn serve(mut self, inbox: &Receiver<Event>, _running: SyncSender<()>) {
        for event in inbox {
            match event {
                Event::FromClient { from, datagram } => self.client_sent(from, &datagram),
                Event::FromGateway { client, datagram } => self.gateway_sent(client, &datagram),
                Event::Drop(mode) => {
                    self.cut = true;
                    if mode == DropMode::Restart {
                        self.dead.extend(self.flows.keys().copied());
                        self.flows.clear();
                    }
                }
                Event::Restore => self.cut = false,
                Event::Counts(reply) => {
                    let _ = reply.send((self.forwarded, self.dropped));
                }
                Event::Stop => return,
            }
        }
    }

    fn client_sent(&mut self, from: SocketAddr, datagram: &[u8]) {
        if self.cut || self.dead.contains(&from) {
            self.dropped += 1;
            return;
        }
        let upstream = self.upstream;
        let Some(flow) = self.flow_for(from) else {
            return;
        };
        let _ = flow.up.send_to(datagram, upstream);
        self.forwarded += 1;
    }

    fn gateway_sent(&mut self, client: SocketAddr, datagram: &[u8]) {
        if self.cut {
            self.dropped += 1;
            return;
        }
        if !self.flows.contains_key(&client) {
            return;
        }
        self.forwarded += 1;
        let _ = self.down.send_to(datagram, client);
    }

    fn flow_for(&mut self, client: SocketAddr) -> Option<&Flow> {
        if !self.flows.contains_key(&client) {
            let up = UdpSocket::bind("0.0.0.0:0").ok()?;
            let _ = up.set_read_timeout(Some(STOP_CHECK_INTERVAL));
            let reader = up.try_clone().ok()?;
            let (running, run) = sync_channel(1);
            let sink = self.mailbox.clone();
            std::thread::spawn(move || {
                pump(&reader, &run, &sink, |_, datagram| Event::FromGateway {
                    client,
                    datagram,
                });
            });
            self.flows.insert(
                client,
                Flow {
                    up,
                    _running: running,
                },
            );
        }
        self.flows.get(&client)
    }
}

fn pump(
    socket: &UdpSocket,
    run: &Receiver<()>,
    sink: &SyncSender<Event>,
    event: impl Fn(SocketAddr, Vec<u8>) -> Event,
) {
    let mut buffer = vec![0u8; UDP_PAYLOAD_LEN_MAX];
    // Bound: ends when the owner drops this pump's run sender, at a restart or when the relay stops; each read times out at STOP_CHECK_INTERVAL, so the drop is seen.
    while matches!(run.try_recv(), Err(TryRecvError::Empty)) {
        let Ok((len, from)) = socket.recv_from(&mut buffer) else {
            continue;
        };
        let Some(datagram) = buffer.get(..len) else {
            continue;
        };
        if sink.send(event(from, datagram.to_vec())).is_err() {
            return;
        }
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
