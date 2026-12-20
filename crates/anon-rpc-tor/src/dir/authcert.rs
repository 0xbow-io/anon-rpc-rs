use core::net::SocketAddrV4;

use super::args::{self, RSA_ID_LEN, fingerprint, next, no_extra, no_object, object, parse};
use super::authority::AUTHORITIES;
use super::der::{MODULUS_OCTETS_MAX, RsaPublicKey};
use super::lex::{Documents, Item, Lexer, parse_single};
use super::time;
use super::{
    DOCUMENTS_LEN_MAX, POST_VALID_TOLERANCE_S, PRE_VALID_TOLERANCE_S, ParseError, VerifyError,
};

const INTRO: &str = "dir-key-certificate-version";
const CERTIFICATION: &str = "dir-key-certification";
const KEY_LABEL: &str = "RSA PUBLIC KEY";
const SIGNATURE_LABEL: &str = "SIGNATURE";
const CROSSCERT_LABELS: [&str; 2] = [SIGNATURE_LABEL, "ID SIGNATURE"];

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AuthCert<'a> {
    pub dir_address: Option<SocketAddrV4>,
    pub fingerprint: [u8; RSA_ID_LEN],
    pub published_s: i64,
    pub expires_s: i64,
    identity_key: RsaPublicKey,
    signing_key: RsaPublicKey,
    crosscert: &'a str,
    certification: &'a str,
    signed_digest: [u8; RSA_ID_LEN],
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedAuthCert<'a> {
    cert: AuthCert<'a>,
    signing_key_digest: [u8; RSA_ID_LEN],
}

pub fn authcerts(text: &str) -> Documents<'_, AuthCert<'_>> {
    Documents::new(text, INTRO, parse_document)
}

impl<'a> AuthCert<'a> {
    pub fn parse(text: &'a str) -> Result<Self, ParseError> {
        parse_single(text, DOCUMENTS_LEN_MAX, parse_document)
    }

    pub fn identity_key_der(&self) -> &[u8] {
        self.identity_key.der()
    }

    pub fn signing_key_der(&self) -> &[u8] {
        self.signing_key.der()
    }

    pub fn signing_key_digest(&self) -> [u8; RSA_ID_LEN] {
        self.signing_key.identity()
    }

    pub fn verify(self, now_s: u64) -> Result<VerifiedAuthCert<'a>, VerifyError> {
        if !AUTHORITIES
            .iter()
            .any(|authority| authority.v3ident == self.fingerprint)
        {
            return Err(VerifyError::UntrustedAuthority);
        }
        self.verify_trusted(now_s)
    }

    pub fn verify_by(
        self,
        now_s: u64,
        authorities: &[[u8; RSA_ID_LEN]],
    ) -> Result<VerifiedAuthCert<'a>, VerifyError> {
        if !authorities.contains(&self.fingerprint) {
            return Err(VerifyError::UntrustedAuthority);
        }
        self.verify_trusted(now_s)
    }

    fn verify_trusted(self, now_s: u64) -> Result<VerifiedAuthCert<'a>, VerifyError> {
        if self.identity_key.identity() != self.fingerprint {
            return Err(VerifyError::IdentityMismatch);
        }
        if !object_verifies(&self.signing_key, &self.fingerprint, self.crosscert) {
            return Err(VerifyError::CrossCert);
        }
        if !object_verifies(&self.identity_key, &self.signed_digest, self.certification) {
            return Err(VerifyError::Signature);
        }
        let now_s = i64::try_from(now_s).unwrap_or(i64::MAX);
        if now_s < self.published_s.saturating_sub(PRE_VALID_TOLERANCE_S) {
            return Err(VerifyError::NotYetValid);
        }
        if now_s > self.expires_s.saturating_add(POST_VALID_TOLERANCE_S) {
            return Err(VerifyError::Expired);
        }
        let signing_key_digest = self.signing_key.identity();
        Ok(VerifiedAuthCert {
            cert: self,
            signing_key_digest,
        })
    }
}

impl<'a> VerifiedAuthCert<'a> {
    pub fn cert(&self) -> &AuthCert<'a> {
        &self.cert
    }

    pub fn identity(&self) -> [u8; RSA_ID_LEN] {
        self.cert.fingerprint
    }

    pub fn signing_key_digest(&self) -> [u8; RSA_ID_LEN] {
        self.signing_key_digest
    }

    pub(crate) fn signing_key_verifies(&self, digest: &[u8], signature: &[u8]) -> bool {
        self.cert.signing_key.verify(digest, signature)
    }
}

fn object_verifies(key: &RsaPublicKey, data: &[u8], object: &str) -> bool {
    let mut signature = [0; MODULUS_OCTETS_MAX];
    match args::object_bytes(object, &mut signature) {
        Some(len) => signature
            .get(..len)
            .is_some_and(|signature| key.verify(data, signature)),
        None => false,
    }
}

#[derive(Default)]
struct Fields<'a> {
    dir_address: Option<SocketAddrV4>,
    fingerprint: Option<[u8; RSA_ID_LEN]>,
    published_s: Option<i64>,
    expires_s: Option<i64>,
    identity_key: Option<RsaPublicKey>,
    signing_key: Option<RsaPublicKey>,
    crosscert: Option<&'a str>,
}

fn once<T>(slot: &mut Option<T>, value: T, keyword: &'static str) -> Result<(), ParseError> {
    if slot.is_some() {
        return Err(ParseError::RepeatedItem(keyword));
    }
    *slot = Some(value);
    Ok(())
}

fn parse_document<'a>(lexer: &mut Lexer<'a>) -> Result<AuthCert<'a>, ParseError> {
    let start = lexer.position();
    let intro = lexer.next_item()?.ok_or(ParseError::EmptyDocument)?;
    if intro.keyword != INTRO {
        return Err(ParseError::WrongDocumentType);
    }
    if next(&mut intro.args(), INTRO)? != "3" {
        return Err(ParseError::InvalidArgument(INTRO));
    }
    no_object(&intro, INTRO)?;
    let mut fields = Fields::default();
    // Bound: each pass consumes one item of the input, which is finite.
    while let Some(keyword) = lexer.peek_keyword()? {
        if keyword == INTRO || keyword == CERTIFICATION {
            break;
        }
        let item = lexer.next_item()?.ok_or(ParseError::Keyword)?;
        fields.item(&item)?;
    }
    let body = lexer.text_since(start);
    let (certification, signed_digest) = certification(lexer, body)?;
    let missing = ParseError::MissingItem;
    Ok(AuthCert {
        dir_address: fields.dir_address,
        fingerprint: fields.fingerprint.ok_or(missing("fingerprint"))?,
        published_s: fields.published_s.ok_or(missing("dir-key-published"))?,
        expires_s: fields.expires_s.ok_or(missing("dir-key-expires"))?,
        identity_key: fields.identity_key.ok_or(missing("dir-identity-key"))?,
        signing_key: fields.signing_key.ok_or(missing("dir-signing-key"))?,
        crosscert: fields.crosscert.ok_or(missing("dir-key-crosscert"))?,
        certification,
        signed_digest,
    })
}

impl<'a> Fields<'a> {
    fn item(&mut self, item: &Item<'a>) -> Result<(), ParseError> {
        let mut values = item.args();
        match item.keyword {
            "dir-address" => {
                let address = parse(&mut values, "dir-address")?;
                once(&mut self.dir_address, address, "dir-address")?;
            }
            "fingerprint" => {
                let found = fingerprint(next(&mut values, "fingerprint")?)
                    .ok_or(ParseError::InvalidArgument("fingerprint"))?;
                once(&mut self.fingerprint, found, "fingerprint")?;
            }
            "dir-key-published" => {
                let time_s = time_arg(&mut values, "dir-key-published")?;
                once(&mut self.published_s, time_s, "dir-key-published")?;
            }
            "dir-key-expires" => {
                let time_s = time_arg(&mut values, "dir-key-expires")?;
                once(&mut self.expires_s, time_s, "dir-key-expires")?;
            }
            "dir-identity-key" => {
                let key = key(item, "dir-identity-key")?;
                return once(&mut self.identity_key, key, "dir-identity-key");
            }
            "dir-signing-key" => {
                let key = key(item, "dir-signing-key")?;
                return once(&mut self.signing_key, key, "dir-signing-key");
            }
            "dir-key-crosscert" => {
                no_extra(&mut values, "dir-key-crosscert")?;
                let data = object(item, "dir-key-crosscert", &CROSSCERT_LABELS)?;
                valid_object(data, "dir-key-crosscert")?;
                return once(&mut self.crosscert, data, "dir-key-crosscert");
            }
            _ => return Ok(()),
        }
        no_object(item, "authority certificate")
    }
}

fn time_arg(values: &mut super::lex::Args<'_>, keyword: &'static str) -> Result<i64, ParseError> {
    time::parse(values.next_two_args(), b' ').map_err(|_| ParseError::InvalidArgument(keyword))
}

fn key(item: &Item<'_>, keyword: &'static str) -> Result<RsaPublicKey, ParseError> {
    no_extra(&mut item.args(), keyword)?;
    let data = object(item, keyword, &[KEY_LABEL])?;
    RsaPublicKey::from_object(data).ok_or(ParseError::ObjectData(keyword))
}

fn valid_object(data: &str, keyword: &'static str) -> Result<(), ParseError> {
    match args::object_bytes(data, &mut []) {
        Some(_) => Ok(()),
        None => Err(ParseError::ObjectData(keyword)),
    }
}

fn certification<'a>(
    lexer: &mut Lexer<'a>,
    body: &str,
) -> Result<(&'a str, [u8; RSA_ID_LEN]), ParseError> {
    let mut found = None;
    // Bound: each pass consumes one item of the input, which is finite.
    while let Some(keyword) = lexer.peek_keyword()? {
        if keyword == INTRO {
            break;
        }
        let item = lexer.next_item()?.ok_or(ParseError::Keyword)?;
        if item.keyword != CERTIFICATION {
            continue;
        }
        no_extra(&mut item.args(), CERTIFICATION)?;
        let data = object(&item, CERTIFICATION, &[SIGNATURE_LABEL])?;
        valid_object(data, CERTIFICATION)?;
        let mut hasher = sha1::Sha1::new();
        hasher.update(body.as_bytes());
        hasher.update(item.line.as_bytes());
        hasher.update(b"\n");
        once(&mut found, (data, hasher.finalize()), CERTIFICATION)?;
    }
    found.ok_or(ParseError::MissingItem(CERTIFICATION))
}
