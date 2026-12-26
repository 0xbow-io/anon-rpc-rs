#![no_main]

use anon_rpc_tor::cert::{EdCert, RsaCrossCert};
use anon_rpc_tor::link::{self, AuthChallenge, Certs, NetAddress, Netinfo};
use libfuzzer_sys::fuzz_target;
use tor_bytes::Reader;
use tor_cell::chancell::msg;
use tor_checkable::{ExternallySigned, Timebound};
use tor_llcrypto::pk::ValidatableSignature;

fuzz_target!(|data: &[u8]| {
    let Some((&which, body)) = data.split_first() else {
        return;
    };
    match which % 6 {
        0 => versions(body),
        1 => certs(body),
        2 => auth_challenge(body),
        3 => netinfo(body),
        4 => ed_cert(body),
        _ => cross_cert(body),
    }
});

fn versions(body: &[u8]) {
    let ours = link::negotiate(body).ok();
    let arti = Reader::from_slice(body)
        .extract::<msg::Versions>()
        .ok()
        .and_then(|v| v.best_shared_link_protocol(&link::LINK_VERSIONS));
    assert_eq!(ours, arti);
}

fn certs(body: &[u8]) {
    let ours = Certs::parse(body);
    let arti = Reader::from_slice(body).extract::<msg::Certs>();
    assert_eq!(ours.is_ok(), arti.is_ok(), "{ours:?}");
    if let (Ok(ours), Ok(arti)) = (ours, arti) {
        for cert_type in 0..=u8::MAX {
            assert_eq!(ours.get(cert_type), arti.cert_body(cert_type.into()));
        }
    }
}

fn auth_challenge(body: &[u8]) {
    let ours = AuthChallenge::parse(body);
    let arti = Reader::from_slice(body).extract::<msg::AuthChallenge>();
    assert_eq!(ours.is_ok(), arti.is_ok(), "{ours:?}");
    if let (Ok(ours), Ok(arti)) = (ours, arti) {
        assert_eq!(usize::from(ours.methods), arti.methods().len());
    }
}

fn netinfo(body: &[u8]) {
    let ours = Netinfo::parse(body);
    let arti = Reader::from_slice(body).extract::<msg::Netinfo>();
    assert_eq!(ours.is_ok(), arti.is_ok(), "{ours:?}");
    if let (Ok(ours), Ok(arti)) = (ours, arti) {
        let time = arti
            .timestamp()
            .and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok())
            .map_or(0, |d| d.as_secs());
        assert_eq!(u64::from(ours.time_s), time);
        let other = match ours.other {
            NetAddress::V4(octets) => Some(std::net::IpAddr::from(octets)),
            NetAddress::V6(octets) => Some(std::net::IpAddr::from(octets)),
            NetAddress::Other => None,
        };
        assert_eq!(
            other.filter(|a| !a.is_unspecified()).as_ref(),
            arti.their_addr()
        );
    }
}

fn ed_cert(body: &[u8]) {
    let ours = EdCert::parse(body);
    let arti = tor_cert::Ed25519Cert::decode(body);
    assert_eq!(ours.is_ok(), arti.is_ok(), "{ours:?}");
    let (Ok(ours), Ok(arti)) = (ours, arti) else {
        return;
    };
    assert_eq!(ours.cert_type, u8::from(arti.peek_cert_type()));
    let Ok(signer) = ours.signer(None) else {
        assert!(arti.should_have_signing_key().is_err());
        return;
    };
    let unchecked = arti
        .should_have_signing_key()
        .expect("Arti finds the included key");
    assert_eq!(&signer, unchecked.peek_signing_key().as_bytes());
    let Ok((cert, signature)) = unchecked.dangerously_split() else {
        assert!(ours.verify(&signer, 0).is_err());
        return;
    };
    let expiry_s = cert
        .dangerously_assume_timely()
        .expiry()
        .duration_since(std::time::UNIX_EPOCH)
        .expect("expiry follows the epoch")
        .as_secs();
    assert_eq!(ours.expires_s(), expiry_s);
    let valid = ours.verify(&signer, 0).is_ok();
    if valid {
        assert!(signature.is_valid());
    }
}

fn cross_cert(body: &[u8]) {
    let ours = RsaCrossCert::parse(body);
    let arti = tor_cert::rsa::RsaCrosscert::decode(body);
    assert_eq!(ours.is_ok(), arti.is_ok(), "{ours:?}");
    if let (Ok(ours), Ok(arti)) = (ours, arti) {
        let arti = arti
            .dangerously_assume_wellsigned()
            .dangerously_assume_timely();
        assert_eq!(&ours.digest(), arti.digest());
        assert!(arti.subject_key_matches(&ours.ed25519_key.into()));
    }
}
