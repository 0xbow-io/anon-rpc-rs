#![cfg(loom)]

mod models;

const CANARY: &str = "ANON_RPC_WIRE_LOOM_CANARY";

fn caught(canary: &str, model: fn()) -> bool {
    // SAFETY: this binary's one test sets the variable between models, while no other
    // thread runs.
    unsafe { std::env::set_var(CANARY, canary) };
    let failed = std::panic::catch_unwind(|| models::check(model)).is_err();
    // SAFETY: as above.
    unsafe { std::env::remove_var(CANARY) };
    failed
}

#[test]
fn every_canary_is_caught() {
    for (canary, model) in [
        (
            "a-body-ends-before-its-last-piece",
            models::a_finished_body_delivers_its_last_piece as fn(),
        ),
        (
            "a-body-ends-before-its-last-piece",
            models::a_finished_and_dropped_body_delivers_its_last_piece,
        ),
        (
            "an-abandoned-body-reads-as-complete",
            models::an_abandoned_body_fails_after_its_last_piece,
        ),
    ] {
        assert!(caught(canary, model), "canary {canary} was not caught");
    }
}
