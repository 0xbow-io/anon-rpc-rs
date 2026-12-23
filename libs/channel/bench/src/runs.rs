use std::future::{Future, poll_fn};
use std::pin::{Pin, pin};
use std::sync::Arc;
use std::sync::mpsc as std_mpsc;
use std::task::{Context, Poll, Wake, Waker};
use std::thread::{self, Thread};

use crate::counting;

const CAPACITY: u32 = 64;

struct Parker(Thread);

impl Wake for Parker {
    fn wake(self: Arc<Self>) {
        self.0.unpark();
    }

    fn wake_by_ref(self: &Arc<Self>) {
        self.0.unpark();
    }
}

fn block_on<F: Future>(waker: &Waker, future: F) -> F::Output {
    let mut future = pin!(future);
    let mut context = Context::from_waker(waker);
    loop {
        if let Poll::Ready(output) = future.as_mut().poll(&mut context) {
            return output;
        }
        thread::park();
    }
}

fn ready<F: Future>(future: F) -> F::Output {
    let mut future = pin!(future);
    match future
        .as_mut()
        .poll(&mut Context::from_waker(Waker::noop()))
    {
        Poll::Ready(output) => output,
        Poll::Pending => panic!("a same-thread step is ready at once"),
    }
}

fn parker() -> Waker {
    Waker::from(Arc::new(Parker(thread::current())))
}

pub(crate) fn child(channel: &str, scenario: &str, operations: u64) {
    let (allocations, bytes) = counting::snapshot();
    match (channel, scenario) {
        ("channel", "mpsc-same") => ours_mpsc_same(operations),
        ("tokio", "mpsc-same") => tokio_mpsc_same(operations),
        ("futures", "mpsc-same") => futures_mpsc_same(operations),
        ("channel", "mpsc-cross") => ours_mpsc_cross(operations),
        ("tokio", "mpsc-cross") => tokio_mpsc_cross(operations),
        ("futures", "mpsc-cross") => futures_mpsc_cross(operations),
        ("channel", "oneshot-same") => ours_oneshot_same(operations),
        ("tokio", "oneshot-same") => tokio_oneshot_same(operations),
        ("futures", "oneshot-same") => futures_oneshot_same(operations),
        ("channel", "oneshot-cross") => ours_oneshot_cross(operations),
        ("tokio", "oneshot-cross") => tokio_oneshot_cross(operations),
        ("futures", "oneshot-cross") => futures_oneshot_cross(operations),
        _ => panic!("no {channel} {scenario}"),
    }
    let (after, after_bytes) = counting::snapshot();
    println!(
        "allocations {} bytes {}",
        after - allocations,
        after_bytes - bytes
    );
}

fn ours_mpsc_same(operations: u64) {
    let (mut sender, mut receiver) = channel::mpsc::channel::<u64>(CAPACITY);
    for value in 0..operations {
        ready(sender.send(value)).expect("the receiver lives");
        assert_eq!(ready(receiver.recv()), Some(value));
    }
}

fn tokio_mpsc_same(operations: u64) {
    let (sender, mut receiver) = tokio::sync::mpsc::channel::<u64>(CAPACITY as usize);
    for value in 0..operations {
        ready(sender.send(value)).expect("the receiver lives");
        assert_eq!(ready(receiver.recv()), Some(value));
    }
}

fn futures_next(
    receiver: &mut futures_channel::mpsc::Receiver<u64>,
) -> impl Future<Output = Option<u64>> + '_ {
    poll_fn(move |context| futures_core::Stream::poll_next(Pin::new(&mut *receiver), context))
}

fn futures_send(
    sender: &mut futures_channel::mpsc::Sender<u64>,
    value: u64,
) -> impl Future<Output = ()> + '_ {
    let mut value = Some(value);
    poll_fn(move |context| {
        if sender.poll_ready(context).is_pending() {
            return Poll::Pending;
        }
        sender
            .start_send(value.take().expect("sent once"))
            .expect("the receiver lives");
        Poll::Ready(())
    })
}

fn futures_mpsc_same(operations: u64) {
    let (mut sender, mut receiver) = futures_channel::mpsc::channel::<u64>(CAPACITY as usize);
    for value in 0..operations {
        ready(futures_send(&mut sender, value));
        assert_eq!(ready(futures_next(&mut receiver)), Some(value));
    }
}

fn ours_mpsc_cross(operations: u64) {
    let (mut sender, mut receiver) = channel::mpsc::channel::<u64>(CAPACITY);
    let producer = thread::spawn(move || {
        let waker = parker();
        for value in 0..operations {
            block_on(&waker, sender.send(value)).expect("the receiver lives");
        }
    });
    let waker = parker();
    for value in 0..operations {
        assert_eq!(block_on(&waker, receiver.recv()), Some(value));
    }
    producer.join().expect("the producer ends");
}

fn tokio_mpsc_cross(operations: u64) {
    let (sender, mut receiver) = tokio::sync::mpsc::channel::<u64>(CAPACITY as usize);
    let producer = thread::spawn(move || {
        let waker = parker();
        for value in 0..operations {
            block_on(&waker, sender.send(value)).expect("the receiver lives");
        }
    });
    let waker = parker();
    for value in 0..operations {
        assert_eq!(block_on(&waker, receiver.recv()), Some(value));
    }
    producer.join().expect("the producer ends");
}

fn futures_mpsc_cross(operations: u64) {
    let (mut sender, mut receiver) = futures_channel::mpsc::channel::<u64>(CAPACITY as usize);
    let producer = thread::spawn(move || {
        let waker = parker();
        for value in 0..operations {
            block_on(&waker, futures_send(&mut sender, value));
        }
    });
    let waker = parker();
    for value in 0..operations {
        assert_eq!(block_on(&waker, futures_next(&mut receiver)), Some(value));
    }
    producer.join().expect("the producer ends");
}

fn ours_oneshot_same(operations: u64) {
    for value in 0..operations {
        let (sender, receiver) = channel::oneshot::channel::<u64>();
        sender.send(value).expect("the receiver lives");
        assert_eq!(ready(receiver), Ok(value));
    }
}

fn tokio_oneshot_same(operations: u64) {
    for value in 0..operations {
        let (sender, receiver) = tokio::sync::oneshot::channel::<u64>();
        sender.send(value).expect("the receiver lives");
        assert_eq!(ready(receiver), Ok(value));
    }
}

fn futures_oneshot_same(operations: u64) {
    for value in 0..operations {
        let (sender, receiver) = futures_channel::oneshot::channel::<u64>();
        sender.send(value).expect("the receiver lives");
        assert_eq!(ready(receiver), Ok(value));
    }
}

macro_rules! oneshot_cross {
    ($name:ident, $channel:path) => {
        fn $name(operations: u64) {
            use $channel as oneshot;
            let (hand, handed) = std_mpsc::sync_channel::<(u64, oneshot::Sender<u64>)>(1);
            let peer = thread::spawn(move || {
                while let Ok((value, answer)) = handed.recv() {
                    answer.send(value).expect("the receiver lives");
                }
            });
            let waker = parker();
            for value in 0..operations {
                let (answer, answered) = oneshot::channel::<u64>();
                hand.send((value, answer)).expect("the peer lives");
                assert_eq!(block_on(&waker, answered), Ok(value));
            }
            drop(hand);
            peer.join().expect("the peer ends");
        }
    };
}

oneshot_cross!(ours_oneshot_cross, channel::oneshot);
oneshot_cross!(tokio_oneshot_cross, tokio::sync::oneshot);
oneshot_cross!(futures_oneshot_cross, futures_channel::oneshot);
