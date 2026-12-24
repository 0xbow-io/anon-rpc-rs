use anon_rpc::{Body, Error};
use host::RequestBody;
use loom::thread;

const PREEMPTIONS_MAX: usize = 3;

pub fn check(model: fn()) {
    let mut builder = loom::model::Builder::new();
    builder.preemption_bound = Some(PREEMPTIONS_MAX);
    builder.check(model);
}

fn read(body: Body) -> Result<Vec<u8>, Error> {
    loom::future::block_on(body.bytes())
}

pub fn a_finished_body_delivers_its_last_piece() {
    let (writer, body) = RequestBody::new();
    let writing = thread::spawn(move || {
        let written = loom::future::block_on(writer.write(b"last".to_vec()));
        writer.finish();
        (written.is_ok(), writer)
    });
    let read = read(body);
    let (written, writer) = writing.join().expect("the writer returns");
    assert!(written, "the reader takes the write");
    assert_eq!(read.ok(), Some(b"last".to_vec()), "the body ends complete");
    drop(writer);
}

pub fn a_finished_and_dropped_body_delivers_its_last_piece() {
    let (writer, body) = RequestBody::new();
    let writing = thread::spawn(move || {
        let written = loom::future::block_on(writer.write(b"last".to_vec()));
        writer.finish();
        drop(writer);
        written.is_ok()
    });
    let read = read(body);
    let written = writing.join().expect("the writer returns");
    assert!(written, "the reader takes the write");
    assert_eq!(read.ok(), Some(b"last".to_vec()), "the body ends complete");
}

pub fn an_abandoned_body_fails_after_its_last_piece() {
    let (writer, body) = RequestBody::new();
    let writing = thread::spawn(move || {
        let written = loom::future::block_on(writer.write(b"part".to_vec()));
        writer.abandon();
        (written.is_ok(), writer)
    });
    let read = read(body);
    let (written, writer) = writing.join().expect("the writer returns");
    assert!(written, "the reader takes the write");
    assert!(read.is_err(), "an abandoned body never reads as complete");
    drop(writer);
}
