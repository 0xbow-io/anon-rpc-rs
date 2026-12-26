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

const WINDOW_MAX: u64 = 1 << 23;
pub const PRE_TOLERANCE: Duration = Duration::from_hours(24);
pub const POST_TOLERANCE: Duration = Duration::from_hours(72);
pub const FIXTURES_LEN: usize = 4;

macro_rules! fixture {
    ($index:expr, $name:literal, $consensus_len:expr, $certs_len:expr, $microdescs_len:expr, $valid_after_s:expr) => {
        Fixture {
            index: $index,
            name: $name,
            consensus_zst: include_bytes!(concat!(
                "../../fixtures/",
                $name,
                "/consensus-microdesc.zst"
            )),
            certs_zst: include_bytes!(concat!("../../fixtures/", $name, "/authority-certs.zst")),
            microdescs_zst: include_bytes!(concat!("../../fixtures/", $name, "/microdescs.zst")),
            lens: [$consensus_len, $certs_len, $microdescs_len],
            valid_after_s: $valid_after_s,
        }
    };
}

pub struct Fixture {
    index: usize,
    pub name: &'static str,
    consensus_zst: &'static [u8],
    certs_zst: &'static [u8],
    microdescs_zst: &'static [u8],
    lens: [usize; 3],
    pub valid_after_s: u64,
}

pub static FIXTURES: [Fixture; FIXTURES_LEN] = [
    fixture!(
        0,
        "dir-2026-12-19",
        3_594_933,
        28_525,
        4_795_243,
        1_797_710_400
    ),
    fixture!(
        1,
        "dir-2026-09-15",
        3_357_862,
        17_864,
        36_916_248,
        1_789_473_600
    ),
    fixture!(
        2,
        "dir-2026-03-15",
        3_422_498,
        17_864,
        38_709_767,
        1_773_576_000
    ),
    fixture!(
        3,
        "dir-2025-09-15",
        3_286_793,
        20_442,
        37_466_473,
        1_757_937_600
    ),
];

static TEXTS: [[OnceLock<&'static str>; 3]; FIXTURES_LEN] =
    [const { [const { OnceLock::new() }; 3] }; FIXTURES_LEN];

impl Fixture {
    fn text(&self, part: usize) -> &'static str {
        let frame = [self.consensus_zst, self.certs_zst, self.microdescs_zst][part];
        TEXTS[self.index][part].get_or_init(|| inflate(frame, self.lens[part]))
    }

    #[must_use]
    pub fn consensus(&self) -> &'static str {
        self.text(0)
    }

    #[must_use]
    pub fn certs(&self) -> &'static str {
        self.text(1)
    }

    #[must_use]
    pub fn microdescs(&self) -> &'static str {
        self.text(2)
    }

    #[must_use]
    pub fn verified(&self) -> VerifiedDirectory {
        let authorities: Vec<[u8; 20]> = AUTHORITIES
            .iter()
            .map(|authority| authority.v3ident)
            .collect();
        VerifiedDirectory::verify(
            &authorities,
            self.consensus(),
            self.certs(),
            self.microdescs(),
            self.valid_after_s,
        )
        .unwrap_or_else(|error| {
            panic!("{}: the client refuses the directory: {error:?}", self.name)
        })
    }

    #[must_use]
    pub fn netdir(&self) -> NetDir {
        let Ok(netdir) = self.partial(|_, _| true).unwrap_if_sufficient() else {
            panic!("{}: the fixtures make a usable directory", self.name);
        };
        netdir
    }

    pub fn partial(&self, keep: impl Fn(usize, &str) -> bool) -> PartialNetDir {
        let now = UNIX_EPOCH + Duration::from_secs(self.valid_after_s);
        let consensus =
            parse2::parse_netdoc::<NetworkStatusUnverified>(&ParseInput::new(self.consensus(), ""))
                .expect("consensus parses")
                .verify(v3idents(), &arti_certs(self.certs(), now))
                .expect("consensus verifies")
                .extend_end_bound(POST_TOLERANCE)
                .extend_start_bound(PRE_TOLERANCE)
                .if_valid_at(&now)
                .expect("consensus is timely");
        let mut partial = PartialNetDir::new(consensus, None);
        let text = self.microdescs();
        let documents =
            parse2::parse_netdoc_multiple_sophisticated::<Microdesc>(&ParseInput::new(text, ""))
                .expect("microdescriptors lex");
        for (index, (parsed, start, end)) in documents.into_iter().enumerate() {
            if !keep(index, &text[start..end]) {
                continue;
            }
            let sha256 = microdesc_digest(&text[start..end]);
            let md = parsed.expect("microdescriptor parses");
            partial.add_microdesc(MicrodescAndHash { md, sha256 });
        }
        partial
    }

    #[must_use]
    pub fn verified_with(&self, keep: impl Fn(usize, &str) -> bool) -> VerifiedDirectory {
        let kept: String = anon_rpc_tor::dir::microdescs(self.microdescs())
            .enumerate()
            .filter(|(index, document)| keep(*index, document.text))
            .map(|(_, document)| document.text)
            .collect();
        let authorities: Vec<[u8; 20]> = AUTHORITIES
            .iter()
            .map(|authority| authority.v3ident)
            .collect();
        VerifiedDirectory::verify(
            &authorities,
            self.consensus(),
            self.certs(),
            &kept,
            self.valid_after_s,
        )
        .unwrap_or_else(|error| {
            panic!("{}: the client refuses the directory: {error:?}", self.name)
        })
    }
}

#[must_use]
pub fn newest() -> &'static Fixture {
    &FIXTURES[0]
}

fn arti_certs(text: &str, now: SystemTime) -> Vec<AuthCert> {
    parse2::parse_netdoc_multiple_sophisticated::<AuthCertUnverified>(&ParseInput::new(text, ""))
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
        .collect()
}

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
