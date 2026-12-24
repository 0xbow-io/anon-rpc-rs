#![cfg(loom)]

mod models;

#[test]
fn a_finished_body_delivers_its_last_piece() {
    models::check(models::a_finished_body_delivers_its_last_piece);
}

#[test]
fn a_finished_and_dropped_body_delivers_its_last_piece() {
    models::check(models::a_finished_and_dropped_body_delivers_its_last_piece);
}

#[test]
fn a_refused_write_returns_while_its_fetch_goes_on() {
    models::check(models::a_refused_write_returns_while_its_fetch_goes_on);
}

#[test]
fn an_abandoned_body_fails_after_its_last_piece() {
    models::check(models::an_abandoned_body_fails_after_its_last_piece);
}
