#![cfg(loom)]

mod models;

use std::{env, process::Command};

const CANARY: &str = "ANON_RPC_WIRE_LOOM_CANARY";
const MODEL: &str = "ANON_RPC_WIRE_LOOM_MODEL";

const ARMED: &[(&str, &str, fn())] = &[
    (
        "a-body-ends-before-its-last-piece",
        "a_finished_body_delivers_its_last_piece",
        models::a_finished_body_delivers_its_last_piece,
    ),
    (
        "a-body-ends-before-its-last-piece",
        "a_finished_and_dropped_body_delivers_its_last_piece",
        models::a_finished_and_dropped_body_delivers_its_last_piece,
    ),
    (
        "an-abandoned-body-reads-as-complete",
        "an_abandoned_body_fails_after_its_last_piece",
        models::an_abandoned_body_fails_after_its_last_piece,
    ),
    (
        "a-refused-write-waits-for-its-fetch",
        "a_refused_write_returns_while_its_fetch_goes_on",
        models::a_refused_write_returns_while_its_fetch_goes_on,
    ),
];

#[test]
fn armed_model() {
    let Ok(name) = env::var(MODEL) else {
        return;
    };
    let armed = ARMED.iter().find(|(_, model, _)| *model == name);
    let (_, _, model) = armed.expect("the model is listed");
    models::check(*model);
}

#[test]
fn every_canary_is_caught() {
    if env::var_os(MODEL).is_some() {
        return;
    }
    let binary = env::current_exe().expect("the test binary");
    for (canary, model, _) in ARMED {
        let run = Command::new(&binary)
            .args(["--exact", "armed_model", "--test-threads=1"])
            .env(CANARY, canary)
            .env(MODEL, model)
            .output()
            .expect("the test binary runs");
        assert!(
            !run.status.success(),
            "canary {canary} was not caught by {model}"
        );
    }
}
