#![expect(
    clippy::missing_panics_doc,
    reason = "a fuzz harness reports a mismatch by panicking"
)]
#![expect(
    clippy::disallowed_types,
    reason = "the harness inflates each fixture once per process"
)]

use std::sync::OnceLock;
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use anon_rpc_tor::client::VerifiedDirectory;
use anon_rpc_tor::dir::{
    AUTHORITIES, FALLBACK_DIRS, ParseError, ProtoKind, Protocols, microdesc_digest,
};
use tor_checkable::Timebound;
use tor_linkspec::{HasAddrs, HasRelayIdsLegacy};
use tor_llcrypto::pk::rsa::RsaIdentity;
use tor_netdir::{MdReceiver, NetDir, PartialNetDir};
use tor_netdoc::doc::authcert::{AuthCert, AuthCertUnverified};
use tor_netdoc::doc::microdesc::{Microdesc, MicrodescAndHash};
use tor_netdoc::doc::netstatus::md::NetworkStatusUnverified;
use tor_netdoc::parse2::{self, ParseInput};

const CONSENSUS_ZST: &[u8] =
    include_bytes!("../../fixtures/dir-2026-12-19/consensus-microdesc.zst");
const CERTS_ZST: &[u8] = include_bytes!("../../fixtures/dir-2026-12-19/authority-certs.zst");
const MICRODESCS_ZST: &[u8] = include_bytes!("../../fixtures/dir-2026-12-19/microdescs.zst");
const CONSENSUS_LEN: usize = 3_594_933;
const CERTS_LEN: usize = 28_525;
const MICRODESCS_LEN: usize = 4_795_243;
const WINDOW_MAX: u64 = 1 << 23;
pub const VALID_AFTER_S: u64 = 1_797_710_400;
pub const PRE_TOLERANCE: Duration = Duration::from_hours(24);
pub const POST_TOLERANCE: Duration = Duration::from_hours(72);

const KINDS: [ProtoKind; 13] = [
    ProtoKind::Link,
    ProtoKind::LinkAuth,
    ProtoKind::Relay,
    ProtoKind::DirCache,
    ProtoKind::HSDir,
    ProtoKind::HSIntro,
    ProtoKind::HSRend,
    ProtoKind::Desc,
    ProtoKind::Microdesc,
    ProtoKind::Cons,
    ProtoKind::Padding,
    ProtoKind::FlowCtrl,
    ProtoKind::Conflux,
];

fn inflate(frame: &[u8], len: usize) -> &'static str {
    let (text, _) = zstd_decoder::decode(frame, len, WINDOW_MAX).expect("fixture decodes");
    String::from_utf8(text).expect("fixture is UTF-8").leak()
}

#[must_use]
pub fn real_consensus() -> &'static str {
    static TEXT: OnceLock<&'static str> = OnceLock::new();
    TEXT.get_or_init(|| inflate(CONSENSUS_ZST, CONSENSUS_LEN))
}

#[must_use]
pub fn real_certs() -> &'static str {
    static TEXT: OnceLock<&'static str> = OnceLock::new();
    TEXT.get_or_init(|| inflate(CERTS_ZST, CERTS_LEN))
}

#[must_use]
pub fn real_microdescs() -> &'static str {
    static TEXT: OnceLock<&'static str> = OnceLock::new();
    TEXT.get_or_init(|| inflate(MICRODESCS_ZST, MICRODESCS_LEN))
}

#[must_use]
pub fn real_verified() -> VerifiedDirectory {
    let authorities: Vec<[u8; 20]> = AUTHORITIES
        .iter()
        .map(|authority| authority.v3ident)
        .collect();
    VerifiedDirectory::verify(
        &authorities,
        real_consensus(),
        real_certs(),
        real_microdescs(),
        VALID_AFTER_S,
    )
    .expect("the client verifies the real directory")
}

#[must_use]
pub fn real_netdir() -> NetDir {
    let now = UNIX_EPOCH + Duration::from_secs(VALID_AFTER_S);
    let certs: Vec<AuthCert> = parse2::parse_netdoc_multiple_sophisticated::<AuthCertUnverified>(
        &ParseInput::new(real_certs(), ""),
    )
    .expect("certificates lex")
    .into_iter()
    .filter_map(|(cert, _, _)| {
        cert.ok()?
            .verify(v3idents())
            .ok()?
            .extend_end_bound(POST_TOLERANCE)
            .extend_start_bound(PRE_TOLERANCE)
            .if_valid_at(&now)
            .ok()
    })
    .collect();
    let consensus =
        parse2::parse_netdoc::<NetworkStatusUnverified>(&ParseInput::new(real_consensus(), ""))
            .expect("consensus parses")
            .verify(v3idents(), &certs)
            .expect("consensus verifies")
            .extend_end_bound(POST_TOLERANCE)
            .extend_start_bound(PRE_TOLERANCE)
            .if_valid_at(&now)
            .expect("consensus is timely");
    let mut partial = PartialNetDir::new(consensus, None);
    let text = real_microdescs();
    for (parsed, start, end) in
        parse2::parse_netdoc_multiple_sophisticated::<Microdesc>(&ParseInput::new(text, ""))
            .expect("microdescriptors lex")
    {
        let sha256 = microdesc_digest(&text[start..end]);
        let md = parsed.expect("microdescriptor parses");
        partial.add_microdesc(MicrodescAndHash { md, sha256 });
    }
    let Ok(netdir) = partial.unwrap_if_sufficient() else {
        panic!("the fixtures make a usable directory");
    };
    netdir
}

#[must_use]
pub fn v3idents() -> &'static [RsaIdentity] {
    static IDS: OnceLock<Vec<RsaIdentity>> = OnceLock::new();
    IDS.get_or_init(|| {
        let arti = tor_dircommon::authority::AuthorityContacts::builder()
            .build()
            .expect("Arti's default authorities");
        let ours: Vec<RsaIdentity> = AUTHORITIES
            .iter()
            .map(|authority| RsaIdentity::from(authority.v3ident))
            .collect();
        assert_eq!(&ours, arti.v3idents(), "authority identities match Arti's");
        let addresses: Vec<Vec<_>> = AUTHORITIES
            .iter()
            .map(|authority| authority.dir_ports.to_vec())
            .collect();
        assert_eq!(
            &addresses,
            arti.uploads(),
            "authority addresses match Arti's"
        );
        check_fallbacks();
        ours
    })
}

fn check_fallbacks() {
    let arti = tor_dircommon::fallback::FallbackListBuilder::default()
        .build()
        .expect("Arti's default fallbacks");
    assert_eq!(arti.len(), FALLBACK_DIRS.len());
    for (ours, arti) in FALLBACK_DIRS.iter().zip(arti.iter()) {
        assert_eq!(ours.rsa_identity, *arti.rsa_identity().as_bytes());
        assert_eq!(ours.ed25519_identity, *arti.ed_identity().as_bytes());
        assert_eq!(ours.or_ports.to_vec(), arti.addrs().collect::<Vec<_>>());
    }
}

#[must_use]
pub fn secs(time: SystemTime) -> i64 {
    match time.duration_since(UNIX_EPOCH) {
        Ok(after) => i64::try_from(after.as_secs()).expect("time in range"),
        Err(before) => -i64::try_from(before.duration().as_secs()).expect("time in range"),
    }
}

#[must_use]
pub fn ruled_divergence(error: &ParseError) -> bool {
    matches!(
        error,
        ParseError::TooLarge | ParseError::TooMany(_) | ParseError::RelaysOutOfOrder
    )
}

pub fn same_protocols(ours: &Protocols<'_>, arti: &tor_protover::Protocols) {
    let mut entries: Vec<String> = Vec::new();
    for (kind, name) in KINDS.iter().zip([
        "Link",
        "LinkAuth",
        "Relay",
        "DirCache",
        "HSDir",
        "HSIntro",
        "HSRend",
        "Desc",
        "Microdesc",
        "Cons",
        "Padding",
        "FlowCtrl",
        "Conflux",
    ]) {
        let mask = ours.known_mask(*kind);
        if mask != 0 {
            entries.push(format!("{name}={}", dump_mask(mask)));
        }
    }
    for (name, mask) in ours.unknown() {
        entries.push(format!("{name}={}", dump_mask(*mask)));
    }
    entries.sort();
    assert_eq!(entries.join(" "), arti.to_string());
}

fn dump_mask(mask: u64) -> String {
    let mut ranges = Vec::new();
    let mut version = 0;
    while version < 64 {
        if mask & (1 << version) == 0 {
            version += 1;
            continue;
        }
        let low = version;
        while version < 64 && mask & (1 << version) != 0 {
            version += 1;
        }
        let high = version - 1;
        ranges.push(if low == high {
            format!("{low}")
        } else {
            format!("{low}-{high}")
        });
    }
    ranges.join(",")
}
