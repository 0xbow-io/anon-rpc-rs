#![no_main]

use anon_rpc_tor::onion::address::{ADDRESS_CHARS, AddressError, OnionAddress, SUFFIX};
use libfuzzer_sys::fuzz_target;
use tor_hscrypto::pk::HsId;

fuzz_target!(|data: &[u8]| {
    let Ok(name) = std::str::from_utf8(data) else {
        return;
    };
    let ours = OnionAddress::parse(name);
    let arti = name.parse::<HsId>();
    match (&ours, &arti) {
        (Ok(ours), Ok(arti)) => {
            assert_eq!(&ours.identity, arti.as_ref());
            let encoded = ours.to_name().parse::<HsId>();
            assert_eq!(encoded.as_ref().ok(), Some(arti));
        }
        (Err(_), Err(_)) => {}
        (Ok(_), Err(error)) => panic!("Arti refuses an address we accept: {error:?}"),
        (Err(error), Ok(_)) => {
            let label_chars = name.len() - SUFFIX.len();
            assert!(
                *error == AddressError::Length && label_chars > ADDRESS_CHARS,
                "we refuse only the longer labels Arti accepts by ignoring trailing \
                 bytes, as the progress file records: {error:?}",
            );
        }
    }
    if let Ok(ours) = ours {
        assert_eq!(OnionAddress::parse(&ours.to_name()), Ok(ours));
    }
});
