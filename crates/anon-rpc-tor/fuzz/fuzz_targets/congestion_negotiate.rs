#![no_main]

use std::panic::{self, AssertUnwindSafe};

use anon_rpc_tor::congestion::negotiate::{NegotiationError, accept_reply, request_message};
use anon_rpc_tor::congestion::params::{CircuitParams, NetParams, PathKind};
use anon_rpc_tor_cc_oracle::driver;
use libfuzzer_sys::fuzz_target;

fn oracle<T>(step: impl FnOnce() -> T) -> Option<T> {
    let hook = panic::take_hook();
    panic::set_hook(Box::new(|_| {}));
    let result = panic::catch_unwind(AssertUnwindSafe(step));
    panic::set_hook(hook);
    result.ok()
}

fuzz_target!(|data: &[u8]| {
    let Some((&[flags, sendme_inc], message)) = data.split_first_chunk::<2>() else {
        return;
    };
    let pairs = [("cc_sendme_inc", i32::from(sendme_inc))];
    let owned = [("cc_sendme_inc".to_owned(), i32::from(sendme_inc))];
    let mut ours = CircuitParams::new(&NetParams::from_pairs(&pairs).unwrap(), PathKind::Exit);
    let Some(mut theirs) = oracle(|| driver::exit_params(&owned)) else {
        return;
    };
    if flags & 1 == 1 {
        ours.use_fixed_window();
        theirs.use_fallback_alg();
    }
    assert_eq!(request_message(&ours), theirs.request_message());
    let mine = accept_reply(&mut ours, message);
    let Some(arti) = oracle(|| theirs.accept_reply(message)) else {
        return;
    };
    match (mine, arti) {
        (Ok(()), Ok(_)) => assert_eq!(ours.cwnd().sendme_inc_cells, theirs.sendme_inc()),
        (Err(_), Err(_)) => {}
        // Ruled divergence: Arti applies each of several CcResponse
        // extensions in turn; this client refuses a reply that repeats one.
        (Err(NegotiationError::DuplicateResponse), Ok(extensions)) => assert!(extensions > 1),
        (mine, arti) => panic!("{message:02x?}: ours {mine:?}, Arti {arti:?}"),
    }
});
