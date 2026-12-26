#![no_main]

use std::time::{Duration, UNIX_EPOCH};

use anon_rpc_tor::dir::{AuthCert, ParseError, authcerts};
use dir_common::{
    FIXTURES, FIXTURES_LEN, POST_TOLERANCE, PRE_TOLERANCE, ruled_divergence, secs, v3idents,
};
use libfuzzer_sys::fuzz_target;
use tor_checkable::Timebound;
use tor_netdoc::doc::authcert::AuthCertUnverified;
use tor_netdoc::parse2::{self, NetdocParseableUnverified, ParseInput};

const EDIT_LEN: usize = 3;
const EDITS_MAX: usize = 8;

fuzz_target!(|data: &[u8]| {
    let Some((&mode, rest)) = data.split_first() else {
        return;
    };
    let fixture = &FIXTURES[data.len() % FIXTURES_LEN];
    let now_s = fixture
        .valid_after_s
        .saturating_add_signed(i64::from(mode) * 30 * 86_400 - 128 * 86_400);
    if mode & 1 == 0 {
        documents(&String::from_utf8_lossy(rest), now_s);
    } else {
        let mut text = fixture.certs().as_bytes().to_vec();
        for &[a, b, byte] in rest.as_chunks::<EDIT_LEN>().0.iter().take(EDITS_MAX) {
            let at = usize::from(u16::from_le_bytes([a, b])) % text.len();
            text[at] = byte & 0x7f;
        }
        if let Ok(text) = String::from_utf8(text) {
            documents(&text, now_s);
        }
    }
});

fn documents(text: &str, now_s: u64) {
    let arti = parse2::parse_netdoc_multiple_sophisticated::<AuthCertUnverified>(&ParseInput::new(
        text, "",
    ))
    .expect("no bug");
    let ours: Vec<_> = authcerts(text).collect();
    if ours
        .iter()
        .any(|document| matches!(document.parsed, Err(ParseError::TooLarge)))
    {
        return;
    }
    assert_eq!(ours.len(), arti.len(), "document counts differ");
    let mut start = 0;
    for (ours, (arti, arti_start, arti_end)) in ours.into_iter().zip(arti) {
        assert_eq!((start, start + ours.text.len()), (arti_start, arti_end));
        start += ours.text.len();
        assert_eq!(AuthCert::parse(ours.text).is_ok(), ours.parsed.is_ok());
        match (ours.parsed, arti) {
            (Ok(ours), Ok(arti)) => compare(ours, arti, now_s),
            (Err(_), Err(_)) => {}
            (Err(error), Ok(_)) if ruled_divergence(&error) => {}
            (ours, arti) => panic!("verdicts differ: ours {ours:?}, Arti {:?}", arti.err()),
        }
    }
}

fn compare(ours: AuthCert<'_>, arti: AuthCertUnverified, now_s: u64) {
    let (body, _) = arti.inspect_unverified();
    assert_eq!(ours.dir_address, body.dir_address);
    assert_eq!(&ours.fingerprint, body.fingerprint.as_bytes());
    assert_eq!(ours.published_s, secs(*body.dir_key_published));
    assert_eq!(ours.expires_s, secs(*body.dir_key_expires));
    assert_eq!(ours.identity_key_der(), body.dir_identity_key.to_der());
    assert_eq!(ours.signing_key_der(), body.dir_signing_key.to_der());
    assert_eq!(
        &ours.signing_key_digest(),
        body.key_ids().sk_fingerprint.as_bytes()
    );
    let now = UNIX_EPOCH + Duration::from_secs(now_s);
    let ours = ours.verify(now_s);
    let arti = arti.verify(v3idents()).map(|bound| {
        bound
            .extend_end_bound(POST_TOLERANCE)
            .extend_start_bound(PRE_TOLERANCE)
            .check_valid_at(&now)
    });
    assert_eq!(
        ours.is_ok(),
        matches!(arti, Ok(Ok(()))),
        "verification verdicts differ: ours {ours:?}, Arti {arti:?}"
    );
}
