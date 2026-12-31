use crate::run::Task;

#[derive(Debug, Clone, Copy)]
pub struct Tuning {
    pub buffer_bytes: usize,
    pub keep_alive_ms: Option<u64>,
    pub mtu: usize,
}

impl Tuning {
    pub const NYM_NATIVE: Tuning = Tuning {
        buffer_bytes: 512 * 1024,
        keep_alive_ms: None,
        mtu: 1280,
    };
    pub const NYM_WASM: Tuning = Tuning {
        buffer_bytes: 65535,
        keep_alive_ms: Some(10_000),
        mtu: 1280,
    };
}

macro_rules! host {
    ($module:ident, $smoltcp:ident) => {
        pub mod $module {
            use std::collections::VecDeque;

            use $smoltcp::iface::{Config, Interface, SocketHandle, SocketSet};
            use $smoltcp::phy::{Device, DeviceCapabilities, Medium, RxToken, TxToken};
            use $smoltcp::socket::tcp;
            use $smoltcp::time::{Duration, Instant};
            use $smoltcp::wire::{HardwareAddress, IpAddress, IpCidr, IpEndpoint, Ipv4Address};

            use super::Tuning;
            use crate::run::Task;
            use crate::{CLIENT_V4, Endpoint, SERVER_PORT, SERVER_V4};

            pub struct Queue {
                rx: VecDeque<Vec<u8>>,
                tx: Vec<Vec<u8>>,
                mtu: usize,
            }

            pub struct Rx(Vec<u8>);
            pub struct Tx<'a>(&'a mut Vec<Vec<u8>>);

            impl RxToken for Rx {
                fn consume<R, F: FnOnce(&[u8]) -> R>(self, f: F) -> R {
                    f(&self.0)
                }
            }

            impl TxToken for Tx<'_> {
                fn consume<R, F: FnOnce(&mut [u8]) -> R>(self, len: usize, f: F) -> R {
                    let mut buffer = crate::run::outside_client(|| vec![0u8; len]);
                    let result = f(&mut buffer);
                    crate::run::outside_client(|| self.0.push(buffer));
                    result
                }
            }

            impl Device for Queue {
                type RxToken<'a> = Rx;
                type TxToken<'a> = Tx<'a>;

                fn receive(&mut self, _: Instant) -> Option<(Rx, Tx<'_>)> {
                    let packet = self.rx.pop_front()?;
                    Some((Rx(packet), Tx(&mut self.tx)))
                }

                fn transmit(&mut self, _: Instant) -> Option<Tx<'_>> {
                    Some(Tx(&mut self.tx))
                }

                fn capabilities(&self) -> DeviceCapabilities {
                    let mut capabilities = DeviceCapabilities::default();
                    capabilities.medium = Medium::Ip;
                    capabilities.max_transmission_unit = self.mtu;
                    capabilities
                }
            }

            enum Role {
                Server {
                    task: Task,
                    response: Vec<u8>,
                    written: usize,
                    closed: bool,
                },
                Client {
                    request: Vec<u8>,
                    written: usize,
                    closed: bool,
                },
            }

            pub struct Host {
                iface: Interface,
                sockets: SocketSet<'static>,
                device: Queue,
                handle: SocketHandle,
                role: Role,
                pub received: Vec<u8>,
                pub buffer_bytes: usize,
            }

            fn now(ms: u64) -> Instant {
                Instant::from_millis(i64::try_from(ms).unwrap_or(i64::MAX))
            }

            fn interface(device: &mut Queue, own: [u8; 4], seed: u64) -> Interface {
                let mut config = Config::new(HardwareAddress::Ip);
                config.random_seed = seed;
                let mut iface = Interface::new(config, device, now(0));
                let [a, b, c, d] = own;
                iface.update_ip_addrs(|addrs| {
                    let _ = addrs.push(IpCidr::new(IpAddress::v4(a, b, c, d), 0));
                });
                let _ = iface
                    .routes_mut()
                    .add_default_ipv4_route(Ipv4Address::new(a, b, c, d));
                iface
            }

            fn socket(tuning: Tuning) -> tcp::Socket<'static> {
                let rx = tcp::SocketBuffer::new(vec![0; tuning.buffer_bytes]);
                let tx = tcp::SocketBuffer::new(vec![0; tuning.buffer_bytes]);
                let mut socket = tcp::Socket::new(rx, tx);
                socket.set_keep_alive(tuning.keep_alive_ms.map(Duration::from_millis));
                socket
            }

            impl Host {
                pub fn server(task: Task, tuning: Tuning, seed: u64) -> Host {
                    let mut device = Queue {
                        rx: VecDeque::new(),
                        tx: Vec::new(),
                        mtu: tuning.mtu,
                    };
                    let iface = interface(&mut device, SERVER_V4, seed);
                    let mut socket = socket(tuning);
                    socket.listen(SERVER_PORT).expect("listen");
                    let mut sockets = SocketSet::new(Vec::new());
                    let handle = sockets.add(socket);
                    let response = task.response();
                    Host {
                        iface,
                        sockets,
                        device,
                        handle,
                        role: Role::Server {
                            task,
                            response,
                            written: 0,
                            closed: false,
                        },
                        received: Vec::new(),
                        buffer_bytes: tuning.buffer_bytes,
                    }
                }

                pub fn client(task: &Task, tuning: Tuning, seed: u64) -> Host {
                    let mut device = Queue {
                        rx: VecDeque::new(),
                        tx: Vec::new(),
                        mtu: tuning.mtu,
                    };
                    let mut iface = interface(&mut device, CLIENT_V4, seed);
                    let mut socket = socket(tuning);
                    let [a, b, c, d] = SERVER_V4;
                    let remote = IpEndpoint::new(IpAddress::v4(a, b, c, d), SERVER_PORT);
                    let local = 49152 + u16::try_from(seed % 16384).unwrap_or(0);
                    socket
                        .connect(iface.context(), remote, local)
                        .expect("connect");
                    let mut sockets = SocketSet::new(Vec::new());
                    let handle = sockets.add(socket);
                    Host {
                        iface,
                        sockets,
                        device,
                        handle,
                        role: Role::Client {
                            request: task.request(),
                            written: 0,
                            closed: false,
                        },
                        received: Vec::new(),
                        buffer_bytes: tuning.buffer_bytes,
                    }
                }

                pub fn state(&self) -> tcp::State {
                    self.sockets.get::<tcp::Socket<'_>>(self.handle).state()
                }

                pub fn closed(&self) -> bool {
                    matches!(self.state(), tcp::State::Closed | tcp::State::TimeWait)
                }

                fn serve(&mut self) {
                    let socket = self.sockets.get_mut::<tcp::Socket<'_>>(self.handle);
                    // Bound: each pass drains the receive buffer, at most `buffer_bytes`.
                    while socket.can_recv() {
                        let Ok(read) = socket.recv(|data| {
                            (data.len(), crate::run::outside_client(|| data.to_vec()))
                        }) else {
                            break;
                        };
                        if read.is_empty() {
                            break;
                        }
                        crate::run::outside_client(|| self.received.extend_from_slice(&read));
                    }
                    match &mut self.role {
                        Role::Server {
                            task,
                            response,
                            written,
                            closed,
                        } => {
                            if let Task::Echo { .. } = task {
                                response.extend_from_slice(
                                    &self.received[response.len().min(self.received.len())..],
                                );
                            }
                            if socket.can_send() && *written < response.len() {
                                *written += socket.send_slice(&response[*written..]).unwrap_or(0);
                            }
                            let peer_done = socket.state() == tcp::State::CloseWait;
                            let ready = *written == response.len()
                                && (matches!(task, Task::Download { .. }) || peer_done);
                            if ready && !*closed && socket.is_active() {
                                socket.close();
                                *closed = true;
                            }
                        }
                        Role::Client {
                            request,
                            written,
                            closed,
                        } => {
                            if socket.can_send() && *written < request.len() {
                                *written += socket.send_slice(&request[*written..]).unwrap_or(0);
                            }
                            if *written == request.len()
                                && !*closed
                                && socket.may_send()
                                && (socket.state() == tcp::State::CloseWait || !request.is_empty())
                            {
                                socket.close();
                                *closed = true;
                            }
                        }
                    }
                }

                pub fn memory_bytes(&self) -> usize {
                    2 * self.buffer_bytes + std::mem::size_of::<tcp::Socket<'static>>()
                }
            }

            impl Endpoint for Host {
                fn receive(&mut self, packet: &[u8], _now_ms: u64) {
                    crate::run::outside_client(|| self.device.rx.push_back(packet.to_vec()));
                }

                fn transmit(&mut self, now_ms: u64, out: &mut Vec<Vec<u8>>) {
                    // Bound: each pass polls once; smoltcp's work per poll is bounded by its queues.
                    for _ in 0..64 {
                        let _ = self
                            .iface
                            .poll(now(now_ms), &mut self.device, &mut self.sockets);
                        self.serve();
                        if self.device.rx.is_empty() {
                            break;
                        }
                    }
                    let _ = self
                        .iface
                        .poll(now(now_ms), &mut self.device, &mut self.sockets);
                    crate::run::outside_client(|| out.append(&mut self.device.tx));
                }

                fn next_ms(&mut self, now_ms: u64) -> Option<u64> {
                    let at = self.iface.poll_at(now(now_ms), &self.sockets)?;
                    Some(u64::try_from(at.total_millis()).unwrap_or(0).max(now_ms))
                }
            }
        }
    };
}

host!(vanilla, smoltcp);
host!(fork, smoltcp_nym);

pub fn describe(task: &Task) -> String {
    format!("{task:?}")
}
