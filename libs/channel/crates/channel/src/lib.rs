#![cfg_attr(doc, doc = include_str!("../../../README.md"))]
#![cfg_attr(
    not(test),
    deny(
        clippy::expect_used,
        clippy::get_unwrap,
        clippy::indexing_slicing,
        clippy::multiple_unsafe_ops_per_block,
        clippy::panic,
        clippy::todo,
        clippy::undocumented_unsafe_blocks,
        clippy::unimplemented,
        clippy::unreachable,
        clippy::unwrap_used
    )
)]

pub mod mpsc;
pub mod oneshot;
#[cfg_attr(
    not(loom),
    expect(
        clippy::disallowed_types,
        reason = "the channels' shared state lives here: each atomic word has one protocol, \
                  written down at the cells it guards, and no state is global"
    )
)]
#[expect(
    unsafe_code,
    reason = "the oneshot's value and waker cells, the atomic waker, the mpsc queue's blocks and \
              the wait stack's nodes move values between threads under atomic protocols that \
              safe std types can't express without a lock or a narrower `Send`"
)]
mod raw;

#[cfg(test)]
#[cfg(not(loom))]
const _: () = {
    use std::cell::Cell;
    use std::panic::{RefUnwindSafe, UnwindSafe};

    const fn shared<T: Send + Sync + Unpin + UnwindSafe + RefUnwindSafe>() {}

    shared::<mpsc::Sender<Cell<u8>>>();
    shared::<mpsc::Receiver<Cell<u8>>>();
    shared::<oneshot::Sender<Cell<u8>>>();
    shared::<oneshot::Receiver<Cell<u8>>>();
};

#[cfg(test)]
#[cfg(loom)]
const PREEMPTIONS_MAX: usize = 3;

#[cfg(test)]
#[cfg(loom)]
const PREEMPTIONS_TWO_SENDERS_MAX: usize = 2;

#[cfg(test)]
#[cfg(loom)]
const PREEMPTIONS_THREE_SENDERS_MAX: usize = 1;

#[cfg(test)]
#[cfg(loom)]
fn bounded(preemptions_max: usize, model: impl Fn() + Sync + Send + 'static) {
    let mut builder = loom::model::Builder::new();
    builder.preemption_bound = Some(preemptions_max);
    builder.check(model);
}

#[cfg(test)]
#[cfg(loom)]
pub(crate) fn model(model: impl Fn() + Sync + Send + 'static) {
    bounded(PREEMPTIONS_MAX, model);
}

#[cfg(test)]
#[cfg(loom)]
pub(crate) fn model_two_senders(model: impl Fn() + Sync + Send + 'static) {
    bounded(PREEMPTIONS_TWO_SENDERS_MAX, model);
}

#[cfg(test)]
#[cfg(loom)]
pub(crate) fn model_three_senders(model: impl Fn() + Sync + Send + 'static) {
    bounded(PREEMPTIONS_THREE_SENDERS_MAX, model);
}
