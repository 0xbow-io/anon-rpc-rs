use core::net::SocketAddrV4;

use super::args::{self, RSA_ID_LEN, fingerprint, next, no_extra, no_object, object, parse};
use super::authority::v3idents;
use super::der::{MODULUS_OCTETS_MAX, RsaPublicKey};
use super::lex::{Documents, Item, Lexer, Netdoc, Section, parse_single, section};
use super::time;
use super::{
    DOCUMENTS_LEN_MAX, POST_VALID_TOLERANCE_S, PRE_VALID_TOLERANCE_S, ParseError, VerifyError,
};

const INTRO: &str = "dir-key-certificate-version";
const CERTIFICATION: &str = "dir-key-certification";
const KEY_LABEL: &str = "RSA PUBLIC KEY";
const SIGNATURE_LABEL: &str = "SIGNATURE";
const ID_SIGNATURE_LABEL: &str = "ID SIGNATURE";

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
    Documents::new(text)
}

impl<'a> Netdoc<'a> for AuthCert<'a> {
    fn is_intro(keyword: &str) -> bool {
        keyword == INTRO
    }

    fn parse_document(lexer: &mut Lexer<'a>) -> Result<Self, ParseError> {
        parse_document(lexer)
    }
}

fn is_trusted(authorities: &[[u8; RSA_ID_LEN]], fingerprint: &[u8; RSA_ID_LEN]) -> bool {
    let mut found = false;
    let mut index = 0;
    // Bound: at most `authorities.len()` passes.
    while !found && index < authorities.len() {
        if let Some(entry) = authorities.get(index) {
            found = *entry == *fingerprint;
        }
        index += 1;
    }
    found
}

impl<'a> AuthCert<'a> {
    pub fn parse(text: &'a str) -> Result<Self, ParseError> {
        parse_single(text, DOCUMENTS_LEN_MAX)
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
        self.verify_by(now_s, &v3idents())
    }

    pub fn verify_by(
        self,
        now_s: u64,
        authorities: &[[u8; RSA_ID_LEN]],
    ) -> Result<VerifiedAuthCert<'a>, VerifyError> {
        if !is_trusted(authorities, &self.fingerprint) {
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
        #[expect(
            clippy::manual_unwrap_or,
            reason = "Aeneas takes a match, not a combinator"
        )]
        let now_s = match i64::try_from(now_s) {
            Ok(now_s) => now_s,
            Err(_) => i64::MAX,
        };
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
        Some(len) => match signature.get(..len) {
            Some(signature) => key.verify(data, signature),
            None => false,
        },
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
    if next(&mut intro.args(), "dir-key-certificate-version")? != "3" {
        return Err(ParseError::InvalidArgument("dir-key-certificate-version"));
    }
    no_object(intro, "dir-key-certificate-version")?;
    let mut fields = Fields::default();
    section(lexer, &mut fields)?;
    let body = lexer.text_since(start);
    let mut found = Certification { body, found: None };
    section(lexer, &mut found)?;
    let Some((certification, signed_digest)) = found.found else {
        return Err(ParseError::MissingItem("dir-key-certification"));
    };
    Ok(AuthCert {
        dir_address: fields.dir_address,
        fingerprint: required(fields.fingerprint, "fingerprint")?,
        published_s: required(fields.published_s, "dir-key-published")?,
        expires_s: required(fields.expires_s, "dir-key-expires")?,
        identity_key: required(fields.identity_key, "dir-identity-key")?,
        signing_key: required(fields.signing_key, "dir-signing-key")?,
        crosscert: required(fields.crosscert, "dir-key-crosscert")?,
        certification,
        signed_digest,
    })
}

fn required<T>(slot: Option<T>, keyword: &'static str) -> Result<T, ParseError> {
    match slot {
        Some(value) => Ok(value),
        None => Err(ParseError::MissingItem(keyword)),
    }
}

impl<'a> Section<'a> for Fields<'a> {
    fn stops_at(&self, keyword: &str) -> bool {
        keyword == INTRO || keyword == CERTIFICATION
    }

    fn item(&mut self, item: Item<'a>) -> Result<(), ParseError> {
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
                let data = object(
                    item,
                    "dir-key-crosscert",
                    SIGNATURE_LABEL,
                    ID_SIGNATURE_LABEL,
                )?;
                valid_object(data, "dir-key-crosscert")?;
                return once(&mut self.crosscert, data, "dir-key-crosscert");
            }
            _ => return Ok(()),
        }
        no_object(item, "authority certificate")
    }
}

fn time_arg(values: &mut super::lex::Args<'_>, keyword: &'static str) -> Result<i64, ParseError> {
    match time::parse(values.next_two_args(), b' ') {
        Ok(time_s) => Ok(time_s),
        Err(_) => Err(ParseError::InvalidArgument(keyword)),
    }
}

fn key(item: Item<'_>, keyword: &'static str) -> Result<RsaPublicKey, ParseError> {
    no_extra(&mut item.args(), keyword)?;
    let data = object(item, keyword, KEY_LABEL, KEY_LABEL)?;
    RsaPublicKey::from_object(data).ok_or(ParseError::ObjectData(keyword))
}

fn valid_object(data: &str, keyword: &'static str) -> Result<(), ParseError> {
    match args::object_len(data) {
        Some(_) => Ok(()),
        None => Err(ParseError::ObjectData(keyword)),
    }
}

struct Certification<'a, 'b> {
    body: &'b str,
    found: Option<(&'a str, [u8; RSA_ID_LEN])>,
}

impl<'a> Section<'a> for Certification<'a, '_> {
    fn stops_at(&self, keyword: &str) -> bool {
        keyword == INTRO
    }

    fn item(&mut self, item: Item<'a>) -> Result<(), ParseError> {
        if item.keyword != CERTIFICATION {
            return Ok(());
        }
        no_extra(&mut item.args(), "dir-key-certification")?;
        let data = object(
            item,
            "dir-key-certification",
            SIGNATURE_LABEL,
            SIGNATURE_LABEL,
        )?;
        valid_object(data, "dir-key-certification")?;
        let mut hasher = sha1::Sha1::new();
        hasher.update(self.body.as_bytes());
        hasher.update(item.line.as_bytes());
        hasher.update(b"\n");
        once(
            &mut self.found,
            (data, hasher.finalize()),
            "dir-key-certification",
        )
    }
}
