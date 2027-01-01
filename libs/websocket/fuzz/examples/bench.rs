#![expect(
    clippy::disallowed_types,
    reason = "the global allocator is process-wide, so its counters are too"
)]

use std::alloc::{GlobalAlloc, Layout, System};
use std::hint::black_box;
use std::io::{self, Read, Write};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

use bytes::Bytes;
use tungstenite::Message;
use tungstenite::protocol::{Role, WebSocket, WebSocketConfig};
use websocket::{Connection, Event, HEADER_BYTES_MAX, frame_len};

const ROUNDS: usize = 15;
const SEND_ITERATIONS: u32 = 200_000;
const RECEIVE_PASSES: u32 = 200;
const SPHINX_BYTES: usize = 2_458;
const SHORT_FRAMES: usize = 2_000;
const LONG_FRAMES: usize = 200;
const READ_BYTES_MAX: usize = 16 << 10;
const MASK: [u8; 4] = [0x37, 0xfa, 0x21, 0x3d];

struct Counting;

static LIVE: AtomicUsize = AtomicUsize::new(0);
static PEAK: AtomicUsize = AtomicUsize::new(0);
static ALLOCATIONS: AtomicUsize = AtomicUsize::new(0);
static ALLOCATED: AtomicUsize = AtomicUsize::new(0);

#[expect(unsafe_code, reason = "a counting allocator measures each side's heap")]
// SAFETY: every call goes to the system allocator with the caller's layout and pointer.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let live = LIVE.fetch_add(layout.size(), Ordering::Relaxed) + layout.size();
        PEAK.fetch_max(live, Ordering::Relaxed);
        ALLOCATIONS.fetch_add(1, Ordering::Relaxed);
        ALLOCATED.fetch_add(layout.size(), Ordering::Relaxed);
        // SAFETY: the caller's layout goes to the system allocator unchanged.
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        LIVE.fetch_sub(layout.size(), Ordering::Relaxed);
        // SAFETY: the pointer came from `alloc` with this layout.
        unsafe { System.dealloc(ptr, layout) }
    }
}

#[global_allocator]
static ALLOCATOR: Counting = Counting;

struct Heap {
    peak_above_start: usize,
    allocations: usize,
    allocated: usize,
}

fn heap(work: &mut dyn FnMut()) -> Heap {
    let start = LIVE.load(Ordering::Relaxed);
    PEAK.store(start, Ordering::Relaxed);
    let allocations = ALLOCATIONS.load(Ordering::Relaxed);
    let allocated = ALLOCATED.load(Ordering::Relaxed);
    work();
    Heap {
        peak_above_start: PEAK.load(Ordering::Relaxed) - start,
        allocations: ALLOCATIONS.load(Ordering::Relaxed) - allocations,
        allocated: ALLOCATED.load(Ordering::Relaxed) - allocated,
    }
}

#[expect(
    clippy::disallowed_methods,
    reason = "the benchmark measures wall time"
)]
fn timed(work: &mut dyn FnMut()) -> Duration {
    let start = Instant::now();
    work();
    start.elapsed()
}

struct Sink {
    writes: usize,
    bytes: usize,
}

impl Write for Sink {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        self.writes += 1;
        self.bytes += buf.len();
        black_box(buf);
        Ok(buf.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

impl Read for Sink {
    fn read(&mut self, _: &mut [u8]) -> io::Result<usize> {
        Err(io::ErrorKind::WouldBlock.into())
    }
}

struct Cycle {
    stream: Vec<u8>,
    at: usize,
    reads: usize,
}

impl Cycle {
    fn next_chunk(&mut self) -> &[u8] {
        if self.at == self.stream.len() {
            self.at = 0;
        }
        let start = self.at;
        let end = (start + READ_BYTES_MAX).min(self.stream.len());
        self.at = end;
        self.reads += 1;
        &self.stream[start..end]
    }
}

impl Read for Cycle {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        let room = buf.len();
        let chunk = self.next_chunk();
        let take = chunk.len().min(room);
        buf[..take].copy_from_slice(&chunk[..take]);
        let back = chunk.len() - take;
        self.at -= back;
        Ok(take)
    }
}

impl Write for Cycle {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        Ok(buf.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

fn server_stream(frames: usize, len_of: impl Fn(usize) -> usize) -> Vec<u8> {
    let mut stream = Vec::new();
    stream.reserve_exact(
        (0..frames)
            .map(|i| len_of(i) + if len_of(i) <= 125 { 2 } else { 4 })
            .sum(),
    );
    for i in 0..frames {
        let len = len_of(i);
        stream.push(0x82);
        if len <= 125 {
            stream.push(len as u8);
        } else {
            stream.push(126);
            stream.extend_from_slice(&(len as u16).to_be_bytes());
        }
        stream.extend((0..len).map(|b| (b + i) as u8));
    }
    stream
}

struct Row {
    name: &'static str,
    unit: &'static str,
    per: f64,
    theirs: Vec<f64>,
    ours: Vec<f64>,
}

fn median(values: &mut [f64]) -> f64 {
    values.sort_by(f64::total_cmp);
    values[values.len() / 2]
}

fn interleave(row: &mut Row, theirs: &mut dyn FnMut(), ours: &mut dyn FnMut()) {
    for round in 0..ROUNDS {
        let (first, second): (&mut dyn FnMut(), &mut dyn FnMut()) = if round % 2 == 0 {
            (theirs, ours)
        } else {
            (ours, theirs)
        };
        let a = timed(first).as_secs_f64() * 1e9 / row.per;
        let b = timed(second).as_secs_f64() * 1e9 / row.per;
        let (t, o) = if round % 2 == 0 { (a, b) } else { (b, a) };
        row.theirs.push(t);
        row.ours.push(o);
    }
}

fn print(row: &mut Row) {
    let theirs_best = row.theirs.iter().copied().fold(f64::MAX, f64::min);
    let ours_best = row.ours.iter().copied().fold(f64::MAX, f64::min);
    let theirs = median(&mut row.theirs);
    let ours = median(&mut row.ours);
    println!(
        "{:<44} tungstenite {theirs:>8.1} {unit} (best {theirs_best:.1})  websocket {ours:>8.1} {unit} (best {ours_best:.1})  ratio {:.2}",
        row.name,
        theirs / ours,
        unit = row.unit,
    );
}

fn print_heap(name: &str, theirs: &Heap, ours: &Heap) {
    println!(
        "{name:<44} tungstenite peak {} B, {} allocations, {} B allocated  websocket peak {} B, {} allocations, {} B allocated",
        theirs.peak_above_start,
        theirs.allocations,
        theirs.allocated,
        ours.peak_above_start,
        ours.allocations,
        ours.allocated,
    );
}

fn send_rows() {
    let payload = Bytes::from((0..SPHINX_BYTES).map(|i| i as u8).collect::<Vec<u8>>());
    let mut socket = WebSocket::from_raw_socket(
        Sink {
            writes: 0,
            bytes: 0,
        },
        Role::Client,
        None,
    );
    let mut theirs = || {
        for _ in 0..SEND_ITERATIONS {
            socket.send(Message::Binary(payload.clone())).unwrap();
        }
    };
    let mut connection = Connection::new();
    let mut buf = vec![0; HEADER_BYTES_MAX + SPHINX_BYTES];
    buf[HEADER_BYTES_MAX..].copy_from_slice(&payload);
    let mut sink = Sink {
        writes: 0,
        bytes: 0,
    };
    let mut in_place = || {
        for _ in 0..SEND_ITERATIONS {
            let range = connection
                .send_binary_in_place(&mut buf, SPHINX_BYTES, MASK)
                .unwrap();
            sink.write_all(&buf[range]).unwrap();
        }
    };
    let mut row = Row {
        name: "send 2,458-byte binary, in place",
        unit: "ns/frame",
        per: f64::from(SEND_ITERATIONS),
        theirs: Vec::new(),
        ours: Vec::new(),
    };
    interleave(&mut row, &mut theirs, &mut in_place);
    print(&mut row);
    let mut out = vec![0; frame_len(SPHINX_BYTES)];
    let mut copy_connection = Connection::new();
    let mut copy = || {
        for _ in 0..SEND_ITERATIONS {
            let len = copy_connection
                .send_binary(&payload, MASK, &mut out)
                .unwrap();
            sink.write_all(&out[..len]).unwrap();
        }
    };
    let mut row = Row {
        name: "send 2,458-byte binary, into caller buffer",
        unit: "ns/frame",
        per: f64::from(SEND_ITERATIONS),
        theirs: Vec::new(),
        ours: Vec::new(),
    };
    interleave(&mut row, &mut theirs, &mut copy);
    print(&mut row);
    send_heap(
        &mut socket,
        &payload,
        &mut copy_connection,
        &mut out,
        &mut sink,
    );
}

fn send_heap(
    socket: &mut WebSocket<Sink>,
    payload: &Bytes,
    connection: &mut Connection,
    out: &mut [u8],
    sink: &mut Sink,
) {
    let their_heap = heap(&mut || {
        for _ in 0..1_000 {
            socket.send(Message::Binary(payload.clone())).unwrap();
        }
    });
    let our_heap = heap(&mut || {
        for _ in 0..1_000 {
            let len = connection.send_binary(payload, MASK, out).unwrap();
            sink.write_all(&out[..len]).unwrap();
        }
    });
    print_heap("send heap, 1,000 frames", &their_heap, &our_heap);
    let before = socket.get_ref().writes;
    socket.send(Message::Binary(payload.clone())).unwrap();
    println!(
        "send writes per frame: tungstenite {}, websocket 1",
        socket.get_ref().writes - before
    );
}

fn ours_receive(connection: &mut Connection, cycle: &mut Cycle, frames: usize) -> usize {
    let mut seen = 0;
    let mut total = 0;
    // Bound: each pass reads `frames` frames from a stream of whole frames.
    while seen < frames {
        let chunk = cycle.next_chunk();
        let mut at = 0;
        // Bound: each call consumes at least one byte or ends the chunk.
        while at < chunk.len() {
            let received = connection.receive(&chunk[at..]).unwrap();
            at += received.consumed;
            if let Some(Event::Binary(bytes)) = received.event {
                total += black_box(bytes).len();
                seen += 1;
            }
        }
    }
    total
}

fn theirs_receive(socket: &mut WebSocket<Cycle>, frames: usize) -> usize {
    let mut total = 0;
    for _ in 0..frames {
        if let Message::Binary(bytes) = socket.read().unwrap() {
            total += black_box(bytes).len();
        }
    }
    total
}

fn receive_row(name: &'static str, frames: usize, len_of: impl Fn(usize) -> usize) {
    let stream = server_stream(frames, len_of);
    let config = WebSocketConfig::default()
        .max_frame_size(Some(websocket::FRAME_BYTES_MAX))
        .max_message_size(Some(websocket::MESSAGE_BYTES_MAX));
    let mut their_cycle = Some(Cycle {
        stream: stream.clone(),
        at: 0,
        reads: 0,
    });
    let mut cycle = Cycle {
        stream,
        at: 0,
        reads: 0,
    };
    let mut socket = None;
    let their_heap = heap(&mut || {
        let mut fresh =
            WebSocket::from_raw_socket(their_cycle.take().unwrap(), Role::Client, Some(config));
        black_box(theirs_receive(&mut fresh, frames));
        socket = Some(fresh);
    });
    let mut socket = socket.unwrap();
    let mut connection = None;
    let our_heap = heap(&mut || {
        let mut fresh = Connection::new();
        black_box(ours_receive(&mut fresh, &mut cycle, frames));
        connection = Some(fresh);
    });
    let mut connection = connection.unwrap();
    let mut theirs = || {
        for _ in 0..RECEIVE_PASSES {
            black_box(theirs_receive(&mut socket, frames));
        }
    };
    let mut ours = || {
        for _ in 0..RECEIVE_PASSES {
            black_box(ours_receive(&mut connection, &mut cycle, frames));
        }
    };
    let mut row = Row {
        name,
        unit: "ns/frame",
        per: f64::from(RECEIVE_PASSES) * f64::from(u32::try_from(frames).unwrap()),
        theirs: Vec::new(),
        ours: Vec::new(),
    };
    interleave(&mut row, &mut theirs, &mut ours);
    print(&mut row);
    print_heap(
        "  new connection and first pass heap",
        &their_heap,
        &our_heap,
    );
    let (their_reads, our_reads) = (socket.get_ref().reads, cycle.reads);
    black_box(theirs_receive(&mut socket, frames));
    black_box(ours_receive(&mut connection, &mut cycle, frames));
    println!(
        "  reads per pass of {} bytes: tungstenite {}, websocket {}",
        cycle.stream.len(),
        socket.get_ref().reads - their_reads,
        cycle.reads - our_reads
    );
    let steady_theirs = heap(&mut || {
        black_box(theirs_receive(&mut socket, frames));
    });
    let steady_ours = heap(&mut || {
        black_box(ours_receive(&mut connection, &mut cycle, frames));
    });
    print_heap("  steady pass heap", &steady_theirs, &steady_ours);
}

fn short_len(i: usize) -> usize {
    16 + (i * 37) % 180
}

fn solo(side: &str) {
    let payload = Bytes::from((0..SPHINX_BYTES).map(|i| i as u8).collect::<Vec<u8>>());
    let config = WebSocketConfig::default()
        .max_frame_size(Some(websocket::FRAME_BYTES_MAX))
        .max_message_size(Some(websocket::MESSAGE_BYTES_MAX));
    let streams = [
        (server_stream(SHORT_FRAMES, short_len), SHORT_FRAMES),
        (server_stream(LONG_FRAMES, |_| SPHINX_BYTES), LONG_FRAMES),
    ];
    if side == "theirs" {
        let mut socket = WebSocket::from_raw_socket(
            Sink {
                writes: 0,
                bytes: 0,
            },
            Role::Client,
            None,
        );
        for _ in 0..SEND_ITERATIONS {
            socket.send(Message::Binary(payload.clone())).unwrap();
        }
        for (stream, frames) in streams {
            let cycle = Cycle {
                stream,
                at: 0,
                reads: 0,
            };
            let mut socket = WebSocket::from_raw_socket(cycle, Role::Client, Some(config));
            for _ in 0..RECEIVE_PASSES {
                black_box(theirs_receive(&mut socket, frames));
            }
        }
    } else {
        let mut connection = Connection::new();
        let mut buf = vec![0; HEADER_BYTES_MAX + SPHINX_BYTES];
        buf[HEADER_BYTES_MAX..].copy_from_slice(&payload);
        let mut sink = Sink {
            writes: 0,
            bytes: 0,
        };
        for _ in 0..SEND_ITERATIONS {
            let range = connection
                .send_binary_in_place(&mut buf, SPHINX_BYTES, MASK)
                .unwrap();
            sink.write_all(&buf[range]).unwrap();
        }
        for (stream, frames) in streams {
            let mut cycle = Cycle {
                stream,
                at: 0,
                reads: 0,
            };
            let mut connection = Connection::new();
            for _ in 0..RECEIVE_PASSES {
                black_box(ours_receive(&mut connection, &mut cycle, frames));
            }
        }
    }
}

fn main() {
    if let Some(side) = std::env::args().nth(1) {
        solo(&side);
        eprintln!(
            "peak heap {} B, {} allocations",
            PEAK.load(Ordering::Relaxed),
            ALLOCATIONS.load(Ordering::Relaxed)
        );
        return;
    }
    println!(
        "state: websocket Connection {} B inline; tungstenite WebSocket<Sink> {} B inline",
        size_of::<Connection>(),
        size_of::<WebSocket<Sink>>()
    );
    send_rows();
    receive_row(
        "receive short binary frames, 16 KiB reads",
        SHORT_FRAMES,
        short_len,
    );
    receive_row(
        "receive 2,458-byte binary frames, 16 KiB reads",
        LONG_FRAMES,
        |_| SPHINX_BYTES,
    );
}
