#![no_main]

use anon_rpc_tor::dirclient::{HEADERS_MAX, parse_head};
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    let ours = parse_head(data);
    let mut headers = [httparse::EMPTY_HEADER; HEADERS_MAX];
    let mut response = httparse::Response::new(&mut headers);
    let theirs = response.parse(data);
    match (ours, theirs) {
        (Ok(None), Ok(httparse::Status::Partial)) => {}
        (Ok(Some((head, used))), Ok(httparse::Status::Complete(their_used))) => {
            assert_eq!(used, their_used);
            assert_eq!(Some(head.status), response.code);
            let reason = if head.reason.is_ascii() {
                std::str::from_utf8(head.reason).ok()
            } else {
                Some("")
            };
            assert_eq!(reason, response.reason);
            let encoding = response
                .headers
                .iter()
                .find(|h| h.name == "Content-Encoding")
                .map(|h| h.value);
            assert_eq!(head.content_encoding, encoding);
        }
        (Err(_), Err(_)) => {}
        (ours, theirs) => panic!("ours {ours:?} theirs {theirs:?}"),
    }
});
