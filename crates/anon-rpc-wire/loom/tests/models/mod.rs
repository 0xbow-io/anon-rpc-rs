use anon_rpc::{Body, Error, ErrorCode};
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

pub fn a_refused_write_returns_while_its_fetch_goes_on() {
    let (writer, body) = RequestBody::new();
    let failure = writer.fetch_failure();
    let fetching = thread::spawn(move || {
        drop(body);
        failure
    });
    let first = loom::future::block_on(writer.write(b"a".to_vec()));
    let second = loom::future::block_on(writer.write(b"b".to_vec()));
    let failure = fetching.join().expect("the fetch hands back its failure");
    assert!(second.is_err(), "nothing reads the second write");
    for written in [first, second] {
        if let Err(error) = written {
            assert_eq!(error.code(), ErrorCode::Cancelled, "{error}");
        }
    }
    failure.set(&Error::new(ErrorCode::NetworkError, "the fetch failed"));
    let later = loom::future::block_on(writer.write(b"c".to_vec()));
    assert_eq!(
        later.err().map(|error| error.code()),
        Some(ErrorCode::NetworkError),
        "a write after the failure reports it"
    );
}
