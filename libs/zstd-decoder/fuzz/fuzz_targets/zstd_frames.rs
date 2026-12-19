#![no_main]

use std::cell::RefCell;

use libfuzzer_sys::fuzz_target;
use zstd_decoder_fuzz::{Counts, Input, Oracle, check};

thread_local! {
    static ORACLE: RefCell<Oracle> = RefCell::new(Oracle::new());
}

fuzz_target!(|data: &[u8]| {
    #[expect(
        clippy::disallowed_methods,
        reason = "the target keeps libzstd's contexts across inputs"
    )]
    ORACLE.with(|oracle| {
        check(
            &Input::read(data),
            &mut oracle.borrow_mut(),
            &mut Counts::default(),
        );
    });
});
