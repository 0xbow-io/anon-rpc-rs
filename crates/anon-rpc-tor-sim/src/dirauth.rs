use std::collections::BTreeMap;
use std::fmt::Write as _;

use ct_base64::Alphabet;

use crate::identity::Identity;
use crate::keys::RsaKey;

pub const CONSENSUS_LIFETIME_S: u64 = 3 * 3_600;
pub const FRESH_S: u64 = 3_600;
pub const CERT_LIFETIME_S: u64 = 365 * 24 * 3_600;
pub const OR_PORT: u16 = 9001;
const PEM_LINE_LEN: usize = 64;
const RELAY_PROTOCOLS: &str = "Conflux=1 Cons=1-2 Desc=1-4 DirCache=2 FlowCtrl=1-2 HSDir=2 \
HSIntro=4-5 HSRend=1-2 Link=3-5 LinkAuth=3 Microdesc=1-3 Padding=2 Relay=2-6";
const RELAY_PROTOCOLS_NO_CGO: &str = "Conflux=1 Cons=1-2 Desc=1-4 DirCache=2 FlowCtrl=1-2 HSDir=2 \
HSIntro=4-5 HSRend=1-2 Link=3-5 LinkAuth=3 Microdesc=1-3 Padding=2 Relay=2-5";
const RELAY_PROTOCOLS_NO_CC: &str = "Cons=1-2 Desc=1-4 DirCache=2 FlowCtrl=1 HSDir=2 \
HSIntro=4-5 HSRend=1-2 Link=3-5 LinkAuth=3 Microdesc=1-3 Relay=2-4";
const RELAY_PROTOCOLS_LEGACY: &str = "Cons=1-2 Desc=1-4 DirCache=2 FlowCtrl=1 HSDir=2 \
HSIntro=4-5 HSRend=1-2 Link=3-5 LinkAuth=3 Microdesc=1-3 Relay=2-3";
const REQUIRED_CLIENT: &str = "Cons=2 Desc=2 FlowCtrl=1 Link=4 Microdesc=2 Relay=2";
const REQUIRED_CLIENT_FUTURE: &str = "Cons=2 Desc=2 FlowCtrl=1 Link=4 Microdesc=2 Relay=2-7";
const PARAMS_CC: &str = "cc_alg=2 cc_cwnd_inc=1 cc_cwnd_inc_rate=31 cc_cwnd_min=124 \
cc_sscap_exit=600 cc_vegas_alpha_exit=186 cc_vegas_delta_exit=310 cbttestfreq=10 \
guard-n-primary-guards-to-use=2 nf_ito_high=8000 nf_ito_low=1000 sendme_accept_min_version=1";
pub const PAD_WINDOW_CC_MS: (u64, u64) = (1_000, 8_000);
const PARAMS_FIXED: &str = "cc_alg=0 cbttestfreq=10 guard-n-primary-guards-to-use=2 \
sendme_accept_min_version=1";
const WEIGHTS: &str = "Wbd=369 Wbe=0 Wbg=3787 Wbm=10000 Wdb=10000 Web=10000 Wed=9262 \
Wee=10000 Weg=9262 Wem=10000 Wgb=10000 Wgd=369 Wgg=6213 Wgm=6213 Wmb=10000 Wmd=369 Wme=0 \
Wmg=3787 Wmm=10000";

pub struct Authority {
    pub nickname: String,
    pub identity: RsaKey,
    pub signing: RsaKey,
    pub address: [u8; 4],
}

#[derive(Clone, Debug, PartialEq, Eq)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "each flag is an independent fact, not a state"
)]
pub struct RelayDesc {
    pub nickname: String,
    pub rsa_id: [u8; 20],
    pub address: [u8; 4],
    pub guard: bool,
    pub exit: bool,
    pub congestion_control: bool,
    pub relay_crypt: RelayCrypt,
    pub bandwidth: u32,
    pub microdesc: String,
    pub listing: Listing,
    pub legacy: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RelayCrypt {
    Tor1,
    Cgo,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Listing {
    Serving,
    ListedOnly,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConsensusPlan {
    pub valid_after_s: u64,
    pub congestion_control: bool,
    pub future_protocols: bool,
    pub shared_random: Option<SharedRandom>,
    pub desc_len_max: Option<u32>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SharedRandom {
    pub previous: [u8; 32],
    pub current: [u8; 32],
}

pub const SHARED_RANDOM_REVEALS: u32 = 9;

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Docs {
    pub consensus: String,
    pub certs: String,
    pub microdescs: BTreeMap<[u8; 32], String>,
}

fn upper_hex(bytes: &[u8]) -> String {
    bytes.iter().fold(String::new(), |mut out, byte| {
        let _ = write!(out, "{byte:02X}");
        out
    })
}

pub fn b64(bytes: &[u8]) -> String {
    ct_base64::encode(bytes, Alphabet::StandardUnpadded)
}

fn pem(label: &str, bytes: &[u8]) -> String {
    let body = ct_base64::encode(bytes, Alphabet::Standard);
    let mut out = format!("-----BEGIN {label}-----\n");
    for line in body.as_bytes().chunks(PEM_LINE_LEN) {
        out.push_str(std::str::from_utf8(line).expect("base64 is ASCII"));
        out.push('\n');
    }
    let _ = writeln!(out, "-----END {label}-----");
    out
}

pub fn utc(unix_s: u64) -> String {
    let days = unix_s / 86_400;
    let rest = unix_s % 86_400;
    let z = days + 719_468;
    let era = z / 146_097;
    let doe = z - era * 146_097;
    let yoe = (doe - doe / 1_460 + doe / 36_524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let day = doy - (153 * mp + 2) / 5 + 1;
    let month = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = yoe + era * 400 + u64::from(month <= 2);
    format!(
        "{year:04}-{month:02}-{day:02} {:02}:{:02}:{:02}",
        rest / 3_600,
        rest / 60 % 60,
        rest % 60
    )
}

impl Authority {
    pub fn v3ident(&self) -> [u8; 20] {
        self.identity.rsa_id()
    }

    pub fn cert(&self, published_s: u64) -> String {
        let mut body = String::from("dir-key-certificate-version 3\n");
        let _ = writeln!(body, "fingerprint {}", upper_hex(&self.v3ident()));
        let _ = writeln!(body, "dir-key-published {}", utc(published_s));
        let _ = writeln!(
            body,
            "dir-key-expires {}",
            utc(published_s + CERT_LIFETIME_S)
        );
        body.push_str("dir-identity-key\n");
        body.push_str(&pem("RSA PUBLIC KEY", &self.identity.public_der));
        body.push_str("dir-signing-key\n");
        body.push_str(&pem("RSA PUBLIC KEY", &self.signing.public_der));
        body.push_str("dir-key-crosscert\n");
        let crosscert = self.signing.sign_unprefixed(&self.v3ident());
        body.push_str(&pem("ID SIGNATURE", &crosscert));
        body.push_str("dir-key-certification\n");
        let digest = sha1::sha1(body.as_bytes());
        body.push_str(&pem("SIGNATURE", &self.identity.sign_unprefixed(&digest)));
        body
    }
}

pub fn microdesc(identity: &Identity, exit: bool) -> String {
    let mut out = String::from("onion-key\n");
    out.push_str(&pem("RSA PUBLIC KEY", &identity.rsa.public_der));
    let _ = writeln!(out, "ntor-onion-key {}", b64(&identity.ntor_public));
    out.push_str(if exit {
        "p accept 1-65535\n"
    } else {
        "p reject 1-65535\n"
    });
    let _ = writeln!(out, "id ed25519 {}", b64(&identity.ed_id()));
    out
}

fn flags(relay: &RelayDesc) -> String {
    if relay.listing == Listing::ListedOnly {
        return String::from("Running Valid");
    }
    let mut flags = Vec::new();
    if relay.exit {
        flags.push("Exit");
    }
    flags.push("Fast");
    if relay.guard {
        flags.push("Guard");
    }
    flags.extend(["HSDir", "Running", "Stable", "V2Dir", "Valid"]);
    flags.join(" ")
}

fn router(relay: &RelayDesc) -> String {
    let [a, b, c, d] = relay.address;
    let digest = sha2_hmac::sha256(relay.microdesc.as_bytes());
    let protocols = match (relay.congestion_control, relay.relay_crypt) {
        _ if relay.legacy => RELAY_PROTOCOLS_LEGACY,
        (true, RelayCrypt::Cgo) => RELAY_PROTOCOLS,
        (true, RelayCrypt::Tor1) => RELAY_PROTOCOLS_NO_CGO,
        (false, _) => RELAY_PROTOCOLS_NO_CC,
    };
    format!(
        "r {} {} 2038-01-01 00:00:00 {a}.{b}.{c}.{d} {OR_PORT} 0\nm {}\ns {}\nv Tor 0.4.9.18\npr {protocols}\nw Bandwidth={}\n",
        relay.nickname,
        b64(&relay.rsa_id),
        b64(&digest),
        flags(relay),
        relay.bandwidth,
    )
}

fn header(plan: ConsensusPlan, authorities: &[Authority]) -> String {
    let after = plan.valid_after_s;
    let mut out = String::from(
        "network-status-version 3 microdesc\nvote-status consensus\nconsensus-method 38\n",
    );
    let _ = writeln!(out, "valid-after {}", utc(after));
    let _ = writeln!(out, "fresh-until {}", utc(after + FRESH_S));
    let _ = writeln!(out, "valid-until {}", utc(after + CONSENSUS_LIFETIME_S));
    out.push_str("voting-delay 300 300\nclient-versions 0.4.9.18\nserver-versions 0.4.9.18\n");
    out.push_str("known-flags Authority BadExit Exit Fast Guard HSDir MiddleOnly Running Stable V2Dir Valid\n");
    let required = if plan.future_protocols {
        REQUIRED_CLIENT_FUTURE
    } else {
        REQUIRED_CLIENT
    };
    let _ = writeln!(out, "recommended-client-protocols {REQUIRED_CLIENT}");
    let _ = writeln!(out, "recommended-relay-protocols {REQUIRED_CLIENT}");
    let _ = writeln!(out, "required-client-protocols {required}");
    let _ = writeln!(out, "required-relay-protocols {REQUIRED_CLIENT}");
    let params = if plan.congestion_control {
        PARAMS_CC
    } else {
        PARAMS_FIXED
    };
    match plan.desc_len_max {
        Some(len_max) => {
            let _ = writeln!(out, "params HSV3MaxDescriptorSize={len_max} {params}");
        }
        None => {
            let _ = writeln!(out, "params {params}");
        }
    }
    if let Some(srv) = plan.shared_random {
        let encode = |value: &[u8]| ct_base64::encode(value, Alphabet::Standard);
        let _ = writeln!(
            out,
            "shared-rand-previous-value {SHARED_RANDOM_REVEALS} {}",
            encode(&srv.previous)
        );
        let _ = writeln!(
            out,
            "shared-rand-current-value {SHARED_RANDOM_REVEALS} {}",
            encode(&srv.current)
        );
    }
    for authority in authorities {
        let [a, b, c, d] = authority.address;
        let _ = writeln!(
            out,
            "dir-source {} {} {a}.{b}.{c}.{d} {a}.{b}.{c}.{d} 80 443",
            authority.nickname,
            upper_hex(&authority.v3ident())
        );
        out.push_str("contact sim\n");
        let _ = writeln!(out, "vote-digest {}", upper_hex(&[0x5a; 20]));
    }
    out
}

pub fn consensus(
    plan: ConsensusPlan,
    authorities: &[Authority],
    signers: &[usize],
    relays: &[RelayDesc],
) -> String {
    let mut sorted: Vec<&RelayDesc> = relays.iter().collect();
    sorted.sort_by_key(|relay| relay.rsa_id);
    let mut out = header(plan, authorities);
    for relay in sorted {
        out.push_str(&router(relay));
    }
    let _ = writeln!(out, "directory-footer\nbandwidth-weights {WEIGHTS}");
    let mut signed = out.clone();
    signed.push_str("directory-signature ");
    let digest = sha2_hmac::sha256(signed.as_bytes());
    for &index in signers {
        let authority = &authorities[index];
        let _ = writeln!(
            out,
            "directory-signature sha256 {} {}",
            upper_hex(&authority.v3ident()),
            upper_hex(&authority.signing.rsa_id())
        );
        out.push_str(&pem(
            "SIGNATURE",
            &authority.signing.sign_unprefixed(&digest),
        ));
    }
    out
}

pub fn docs(consensus: String, certs: String, relays: &[RelayDesc]) -> Docs {
    let microdescs = relays
        .iter()
        .map(|relay| {
            (
                sha2_hmac::sha256(relay.microdesc.as_bytes()),
                relay.microdesc.clone(),
            )
        })
        .collect();
    Docs {
        consensus,
        certs,
        microdescs,
    }
}
