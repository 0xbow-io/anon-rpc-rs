use alloc::vec::Vec;

use x509_verify::der::{self, BIT_STRING, INTEGER, OID, SEQUENCE};
use x509_verify::reader::Reader as DerReader;

use crate::cell::{self, CIRC_ID_LEN, CIRC_ID_LEN_VERSIONS, CellError, Command, RawCell};
use crate::cert::{CertError, CertType, CrossCertError, ED25519_KEY_LEN, EdCert, RsaCrossCert};
use crate::link::{self, AuthChallenge, Certs, LinkError, NetAddress, Netinfo};

pub const CERT_TYPE_RSA_ID_X509: u8 = 2;
pub const CERT_TYPE_IDENTITY_V_SIGNING: u8 = 4;
pub const CERT_TYPE_SIGNING_V_TLS: u8 = 5;
pub const CERT_TYPE_RSA_ID_V_IDENTITY: u8 = 7;
pub(crate) const SKEW_MS_MIN: u64 = 2_000;
pub(crate) const HANDSHAKE_CELLS_MAX: u32 = 64;
pub(crate) const MS_PER_S: u64 = 1_000;
const TIME_CHECKED_LATER_S: u64 = 0;
const SHA256_LEN: usize = 32;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ChannelError {
    Cell(CellError),
    Link(LinkError),
    Cert(CertError),
    CrossCert(CrossCertError),
    UnexpectedCell(u8),
    TooManyCells,
    BadRsaIdentity,
    IdentityMismatch,
    TlsCertMismatch,
    CertsExpired { skew: Skew },
}

impl From<CellError> for ChannelError {
    fn from(error: CellError) -> Self {
        Self::Cell(error)
    }
}

impl From<LinkError> for ChannelError {
    fn from(error: LinkError) -> Self {
        Self::Link(error)
    }
}

impl From<CertError> for ChannelError {
    fn from(error: CertError) -> Self {
        Self::Cert(error)
    }
}

impl From<CrossCertError> for ChannelError {
    fn from(error: CrossCertError) -> Self {
        Self::CrossCert(error)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Skew {
    None,
    Slow { by_ms: u64 },
    Fast { by_ms: u64 },
}

impl Skew {
    pub(crate) fn from_handshake(ours_at_start_ms: u64, theirs_ms: u64, delay_ms: u64) -> Self {
        let theirs_min = theirs_ms.saturating_sub(delay_ms);
        let skew = if theirs_min > ours_at_start_ms {
            Self::Slow {
                by_ms: theirs_min - ours_at_start_ms,
            }
        } else if ours_at_start_ms > theirs_ms {
            Self::Fast {
                by_ms: ours_at_start_ms - theirs_ms,
            }
        } else {
            Self::None
        };
        if skew.magnitude_ms() > SKEW_MS_MIN {
            skew
        } else {
            Self::None
        }
    }

    pub(crate) fn magnitude_ms(self) -> u64 {
        match self {
            Self::None => 0,
            Self::Slow { by_ms } | Self::Fast { by_ms } => by_ms,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Target {
    pub ed_id: Option<[u8; ED25519_KEY_LEN]>,
    pub rsa_id: Option<[u8; sha1::DIGEST_LEN]>,
    pub address: NetAddress,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RelayIds {
    pub ed_id: [u8; ED25519_KEY_LEN],
    pub rsa_id: [u8; sha1::DIGEST_LEN],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Opened {
    pub version: u16,
    pub ids: RelayIds,
    pub skew: Skew,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Clock {
    pub monotonic_ms: u64,
    pub wall_ms: u64,
}

pub struct AwaitVersions {
    target: Target,
    sent: Clock,
}

pub struct AwaitCerts {
    target: Target,
    sent: Clock,
    version: u16,
}

pub struct AwaitChallenge {
    target: Target,
    sent: Clock,
    version: u16,
    certs: Vec<u8>,
}

pub struct AwaitNetinfo {
    target: Target,
    sent: Clock,
    version: u16,
    certs: Vec<u8>,
}

pub enum Handshake {
    Versions(AwaitVersions),
    Certs(AwaitCerts),
    Challenge(AwaitChallenge),
    Netinfo(AwaitNetinfo),
}

pub enum Progress {
    Pending(Handshake),
    Open(Opened),
}

impl Handshake {
    pub fn start(target: Target, now: Clock, out: &mut Vec<u8>) -> Self {
        cell::encode_var(
            0,
            Command::Versions,
            &link::versions_body(),
            CIRC_ID_LEN_VERSIONS,
            out,
        );
        Self::Versions(AwaitVersions { target, sent: now })
    }

    pub fn consume(
        self,
        input: &mut Vec<u8>,
        tls_cert_sha256: &[u8; SHA256_LEN],
        now: Clock,
        out: &mut Vec<u8>,
    ) -> Result<Progress, ChannelError> {
        let mut state = self;
        for _ in 0..HANDSHAKE_CELLS_MAX {
            let circ_id_len = match state {
                Self::Versions(_) => CIRC_ID_LEN_VERSIONS,
                _ => CIRC_ID_LEN,
            };
            let Some((raw, used)) = cell::decode(input, circ_id_len)? else {
                return Ok(Progress::Pending(state));
            };
            let step = state.step(&raw, tls_cert_sha256, now, out)?;
            input.drain(..used);
            match step {
                Progress::Pending(next) => state = next,
                Progress::Open(opened) => return Ok(Progress::Open(opened)),
            }
        }
        Err(ChannelError::TooManyCells)
    }

    fn step(
        self,
        raw: &RawCell<'_>,
        tls_cert_sha256: &[u8; SHA256_LEN],
        now: Clock,
        out: &mut Vec<u8>,
    ) -> Result<Progress, ChannelError> {
        if raw.command == Command::Vpadding && !matches!(self, Self::Versions(_)) {
            return Ok(Progress::Pending(self));
        }
        Ok(match self {
            Self::Versions(state) => Progress::Pending(Self::Certs(state.on_versions(raw)?)),
            Self::Certs(state) => Progress::Pending(Self::Challenge(state.on_certs(raw)?)),
            Self::Challenge(state) => Progress::Pending(Self::Netinfo(state.on_challenge(raw)?)),
            Self::Netinfo(state) => {
                Progress::Open(state.on_netinfo(raw, tls_cert_sha256, now, out)?)
            }
        })
    }
}

fn expect(raw: &RawCell<'_>, command: Command) -> Result<(), ChannelError> {
    if raw.command == command {
        Ok(())
    } else {
        Err(ChannelError::UnexpectedCell(raw.command as u8))
    }
}

impl AwaitVersions {
    fn on_versions(self, raw: &RawCell<'_>) -> Result<AwaitCerts, ChannelError> {
        expect(raw, Command::Versions)?;
        let version = link::negotiate(raw.body)?;
        Ok(AwaitCerts {
            target: self.target,
            sent: self.sent,
            version,
        })
    }
}

impl AwaitCerts {
    fn on_certs(self, raw: &RawCell<'_>) -> Result<AwaitChallenge, ChannelError> {
        expect(raw, Command::Certs)?;
        Certs::parse(raw.body)?;
        Ok(AwaitChallenge {
            target: self.target,
            sent: self.sent,
            version: self.version,
            certs: raw.body.to_vec(),
        })
    }
}

impl AwaitChallenge {
    fn on_challenge(self, raw: &RawCell<'_>) -> Result<AwaitNetinfo, ChannelError> {
        expect(raw, Command::AuthChallenge)?;
        AuthChallenge::parse(raw.body)?;
        Ok(AwaitNetinfo {
            target: self.target,
            sent: self.sent,
            version: self.version,
            certs: self.certs,
        })
    }
}

impl AwaitNetinfo {
    fn on_netinfo(
        self,
        raw: &RawCell<'_>,
        tls_cert_sha256: &[u8; SHA256_LEN],
        now: Clock,
        out: &mut Vec<u8>,
    ) -> Result<Opened, ChannelError> {
        expect(raw, Command::Netinfo)?;
        let netinfo = Netinfo::parse(raw.body)?;
        let skew = if netinfo.time_s == 0 {
            Skew::None
        } else {
            let delay_ms = now.monotonic_ms.saturating_sub(self.sent.monotonic_ms);
            Skew::from_handshake(
                self.sent.wall_ms,
                u64::from(netinfo.time_s) * MS_PER_S,
                delay_ms,
            )
        };
        let certs = Certs::parse(&self.certs)?;
        let ids = verify(
            &certs,
            &self.target,
            tls_cert_sha256,
            now.wall_ms / MS_PER_S,
            skew,
        )?;
        cell::encode_fixed(
            0,
            Command::Netinfo,
            &Netinfo::client_body(self.target.address),
            out,
        );
        Ok(Opened {
            version: self.version,
            ids,
            skew,
        })
    }
}

fn verify(
    certs: &Certs<'_>,
    target: &Target,
    tls_cert_sha256: &[u8; SHA256_LEN],
    now_s: u64,
    skew: Skew,
) -> Result<RelayIds, ChannelError> {
    let signing = EdCert::parse(certs.only(CERT_TYPE_IDENTITY_V_SIGNING)?)?
        .of_type(CertType::IdentityVSigning)?;
    let ed_id = signing.signer(None)?;
    signing
        .verify(&ed_id, TIME_CHECKED_LATER_S)
        .map_err(ChannelError::Cert)?;
    let rsa_der = rsa_identity_key(certs.only(CERT_TYPE_RSA_ID_X509)?)?;
    let cross = RsaCrossCert::parse(certs.only(CERT_TYPE_RSA_ID_V_IDENTITY)?)?;
    let (n, e) = rsa_numbers(rsa_der)?;
    let key = rsa_verify::PublicKey::new(n, e).map_err(|_| ChannelError::BadRsaIdentity)?;
    rsa_verify::verify_pkcs1v15_unprefixed(&key, &cross.digest(), cross.signature)
        .map_err(|_| ChannelError::CrossCert(CrossCertError::BadSignature))?;
    if cross.ed25519_key != ed_id {
        return Err(ChannelError::IdentityMismatch);
    }
    let tls =
        EdCert::parse(certs.only(CERT_TYPE_SIGNING_V_TLS)?)?.of_type(CertType::SigningVTlsCert)?;
    let signing_key = signing.certified;
    tls.signer(Some(&signing_key))?;
    if &tls.certified != tls_cert_sha256 && !sim_canary!("channel-skip-tls") {
        return Err(ChannelError::TlsCertMismatch);
    }
    tls.verify(&signing_key, TIME_CHECKED_LATER_S)
        .map_err(ChannelError::Cert)?;
    timely(
        &[signing.expires_s(), cross.expires_s(), tls.expires_s()],
        now_s,
        skew,
    )?;
    let ids = RelayIds {
        ed_id,
        rsa_id: sha1::sha1(rsa_der),
    };
    let ed_ok = target.ed_id.is_none_or(|id| id == ids.ed_id);
    let rsa_ok = target.rsa_id.is_none_or(|id| id == ids.rsa_id);
    if (ed_ok && rsa_ok) || sim_canary!("channel-skip-identity") {
        Ok(ids)
    } else {
        Err(ChannelError::IdentityMismatch)
    }
}

fn timely(expiries_s: &[u64], now_s: u64, skew: Skew) -> Result<(), ChannelError> {
    sim_canary!("channel-skip-expiry", {
        return Ok(());
    });
    let mut expired = None;
    for index in 0..expiries_s.len() {
        if let Some(&expires_s) = expiries_s.get(index)
            && now_s > expires_s
        {
            expired = Some(expires_s);
            break;
        }
    }
    let Some(lapsed_s) = expired else {
        return Ok(());
    };
    let expired_by_ms = (now_s - lapsed_s).saturating_mul(MS_PER_S);
    match skew {
        Skew::Fast { by_ms } if expired_by_ms < by_ms => Err(ChannelError::CertsExpired { skew }),
        _ => Err(ChannelError::Cert(CertError::Expired)),
    }
}

fn rsa_identity_key(der_cert: &[u8]) -> Result<&[u8], ChannelError> {
    rsa_subject_key(der_cert).ok_or(ChannelError::BadRsaIdentity)
}

const RSA_ENCRYPTION: &[u8] = &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x01];

fn rsa_subject_key(der_cert: &[u8]) -> Option<&[u8]> {
    let certificate = DerReader::new(der_cert).element(SEQUENCE).ok()?;
    let tbs = DerReader::new(certificate.contents)
        .element(SEQUENCE)
        .ok()?;
    let mut fields = DerReader::new(tbs.contents);
    fields.any().ok()?;
    fields.any().ok()?;
    fields.any().ok()?;
    fields.any().ok()?;
    fields.any().ok()?;
    fields.any().ok()?;
    let spki = fields.element(SEQUENCE).ok()?;
    let mut members = DerReader::new(spki.contents);
    let algorithm = members.element(SEQUENCE).ok()?;
    let oid = DerReader::new(algorithm.contents).element(OID).ok()?;
    if oid.contents != RSA_ENCRYPTION {
        return None;
    }
    let key = members.element(BIT_STRING).ok()?;
    der::decode_bit_string(key.contents).ok()?.octets()
}

pub(crate) fn rsa_numbers(key_der: &[u8]) -> Result<(&[u8], &[u8]), ChannelError> {
    let mut outer = DerReader::new(key_der);
    let sequence = outer
        .element(SEQUENCE)
        .map_err(|_| ChannelError::BadRsaIdentity)?;
    outer.finish().map_err(|_| ChannelError::BadRsaIdentity)?;
    let mut inner = DerReader::new(sequence.contents);
    let n = inner
        .element(INTEGER)
        .map_err(|_| ChannelError::BadRsaIdentity)?;
    let e = inner
        .element(INTEGER)
        .map_err(|_| ChannelError::BadRsaIdentity)?;
    inner.finish().map_err(|_| ChannelError::BadRsaIdentity)?;
    Ok((n.contents, e.contents))
}
