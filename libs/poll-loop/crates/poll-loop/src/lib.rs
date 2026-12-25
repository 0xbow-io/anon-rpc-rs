#![cfg_attr(doc, doc = include_str!("../../../README.md"))]
#![cfg_attr(
    not(test),
    deny(
        clippy::expect_used,
        clippy::get_unwrap,
        clippy::indexing_slicing,
        clippy::panic,
        clippy::todo,
        clippy::unimplemented,
        clippy::unreachable,
        clippy::unwrap_used
    )
)]

#[cfg(any(unix, windows, kani))]
macro_rules! kernel_queue {
    ($($item:item)*) => {$(
        #[cfg(any(
            target_vendor = "apple",
            all(
                any(target_os = "linux", target_os = "android"),
                any(
                    target_arch = "x86_64",
                    target_arch = "aarch64",
                    target_arch = "x86",
                    target_arch = "arm",
                    target_arch = "riscv64"
                )
            )
        ))]
        $item
    )*};
}

#[cfg(any(unix, windows, kani))]
macro_rules! no_kernel_queue {
    ($($item:item)*) => {$(
        #[cfg(not(any(
            target_vendor = "apple",
            all(
                any(target_os = "linux", target_os = "android"),
                any(
                    target_arch = "x86_64",
                    target_arch = "aarch64",
                    target_arch = "x86",
                    target_arch = "arm",
                    target_arch = "riscv64"
                )
            )
        )))]
        $item
    )*};
}

#[cfg(not(loom))]
macro_rules! loom_canary {
    ($name:literal) => {
        false
    };
}

mod bounds;
#[cfg(any(unix, windows, feature = "sim"))]
mod key;
#[cfg(kani)]
#[expect(
    clippy::indexing_slicing,
    reason = "Kani proves every index of its harnesses in bounds"
)]
mod proofs;
#[cfg(any(unix, windows))]
mod runtime;
mod seam;
#[cfg(feature = "sim")]
pub mod sim;
#[cfg(any(unix, windows, kani))]
#[expect(
    unsafe_code,
    reason = "the crate's one crossing into the operating system: poll(), WSAPoll, kqueue, epoll and the non-blocking connect, each `unsafe` block under its SAFETY note"
)]
mod sys;

pub use bounds::{
    ADDRESSES_MAX, CONNECT_TIMEOUT_MS, HEAVY_STEPS_PER_TURN_MAX, HELPER_WAITERS_MAX, HELPERS_MAX,
    HOST_TASKS_MAX, KEY_BYTES_MAX, SOCKETS_MAX, STORED_BYTES_MAX, TASKS_MAX, TIMERS_MAX,
};
#[cfg(any(unix, windows))]
pub use runtime::{Driver, Runtime, RuntimeConfig, Sleep, on_loop_thread};
pub use seam::{Bound, BoxFuture, ByteStream, Net, NetError};
