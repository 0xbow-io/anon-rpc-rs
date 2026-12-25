#![cfg(all(loom, test))]
#![expect(
    unsafe_code,
    reason = "the claims module's chunks, under the SAFETY notes of poll-loop"
)]

macro_rules! loom_canary {
    ($name:literal) => {
        crate::canary::armed($name)
    };
}

mod canary;

mod bounds {
    pub(crate) const TIMERS_MAX: u32 = 128;
}

#[path = "../../crates/poll-loop/src/runtime/claims.rs"]
#[expect(
    dead_code,
    reason = "the models claim and release; only the loop counts live claims"
)]
mod claims;
#[path = "../../crates/poll-loop/src/runtime/start.rs"]
#[expect(
    dead_code,
    reason = "the models call ensure and retire; only the runtime reads the started flag"
)]
mod start;

mod models;
