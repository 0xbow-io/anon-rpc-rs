use std::sync::Arc;
use std::task::{Context, Poll, Wake, Waker};
use std::thread::Thread;

use channel::mpsc;

use super::{Disk, Job, Keeper};
use crate::failure::Failure;

const THREAD_NAME: &str = "anon-rpc-tor-storage";

struct Unpark(Thread);

impl Wake for Unpark {
    fn wake(self: Arc<Self>) {
        self.0.unpark();
    }

    fn wake_by_ref(self: &Arc<Self>) {
        self.0.unpark();
    }
}

#[expect(
    clippy::disallowed_methods,
    reason = "the storage seam owns the one thread that blocks on files, so the poll loop never does"
)]
pub(super) fn start(
    keeper: Keeper<Box<dyn Disk>>,
    inbox: mpsc::Receiver<Job>,
) -> Result<(), Failure> {
    std::thread::Builder::new()
        .name(THREAD_NAME.to_owned())
        .spawn(move || serve(keeper, inbox))
        .map(drop)
        .map_err(|_| Failure::Full("storage threads"))
}

fn serve(mut keeper: Keeper<Box<dyn Disk>>, mut inbox: mpsc::Receiver<Job>) {
    let waker = Waker::from(Arc::new(Unpark(std::thread::current())));
    let mut cx = Context::from_waker(&waker);
    // Bound: each turn takes one job or parks until one comes; it ends when every sender is gone.
    loop {
        match inbox.poll_recv(&mut cx) {
            Poll::Ready(Some(job)) => run(&mut keeper, job),
            Poll::Ready(None) => return,
            Poll::Pending => std::thread::park(),
        }
    }
}

fn run(keeper: &mut Keeper<Box<dyn Disk>>, job: Job) {
    match job {
        Job::Load(key, reply) => {
            drop(reply.send(keeper.load(key)));
            keeper.settle();
        }
        Job::Store(key, bytes, reply) => drop(reply.send(keeper.store(key, &bytes))),
        Job::Append(key, offset_bytes, bytes, reply) => {
            reply.send(keeper.append(key, offset_bytes, &bytes)).ok();
        }
        Job::MoveAside(reply) => drop(reply.send(keeper.move_aside())),
    }
}
