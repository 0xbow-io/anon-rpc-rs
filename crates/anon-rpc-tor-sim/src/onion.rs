use std::fmt::Write as _;

use aes_gcm::ctr::Aes256Ctr;
use anon_rpc_tor::crypt::{Body, SendmeTag};
use anon_rpc_tor::onion::address::OnionAddress;
use anon_rpc_tor::onion::crypt::MATERIAL_LEN;
use anon_rpc_tor::onion::keys::{self, KEY_LEN, TimePeriod};
use anon_rpc_tor::rng::Drbg;
use ct_base64::Alphabet;
use curve25519::scalar::{self, Scalar};
use curve25519::{EdwardsPoint, FieldElement};
use ed25519::SigningKey;
use keccak_kmac::{Sha3_256, Shake256};
use sha2_hmac::Sha512;
use x25519::{x25519, x25519_base};

pub const PERIOD_MINUTES: u32 = 1_440;
pub const ROTATION_OFFSET_S: u64 = 12 * 3_600;
pub const SRV_ROUND_S: u64 = 24 * 3_600;
pub const N_REPLICAS: u64 = 2;
pub const SPREAD_STORE: usize = 4;
pub const INTRO_POINTS: usize = 3;
pub const COOKIE_LEN: usize = 20;
pub const HANDSHAKE_INFO_LEN: usize = 2 * KEY_LEN;
const DESC_LIFETIME_MINUTES: u16 = 180;
const CERT_LIFETIME_S: u64 = 3 * 24 * 3_600;
const SECONDS_PER_HOUR: u64 = 3_600;
const SUPERENCRYPTED_PAD: usize = 10_000;
const SUPERENCRYPTED_PAD_LARGE: usize = 60_000;
const CERT_TYPE_BLINDED_ID_V_SIGNING: u8 = 8;
const CERT_TYPE_HS_IP_V_SIGNING: u8 = 9;
const CERT_TYPE_HS_IP_CC_SIGNING: u8 = 11;
const KEY_TYPE_ED25519: u8 = 1;
const EXT_SIGNED_WITH_ED25519_KEY: u8 = 4;
const SIGNATURE_PREFIX: &[u8] = b"Tor onion service descriptor sig v3";
const SUPERENCRYPTED_CONSTANT: &[u8] = b"hsdir-superencrypted-data";
const ENCRYPTED_CONSTANT: &[u8] = b"hsdir-encrypted-data";
const BLINDED_PREFIX: &[u8] = b"Derive temporary signing key hash input";
const NODE_INDEX: &[u8] = b"node-idx";
const STORE_INDEX: &[u8] = b"store-at-idx";
const PROTOID: &[u8] = b"tor-hs-ntor-curve25519-sha3-256-1";
const T_HSENC: &[u8] = b"tor-hs-ntor-curve25519-sha3-256-1:hs_key_extract";
const T_HSVERIFY: &[u8] = b"tor-hs-ntor-curve25519-sha3-256-1:hs_verify";
const T_HSMAC: &[u8] = b"tor-hs-ntor-curve25519-sha3-256-1:hs_mac";
const M_HSEXPAND: &[u8] = b"tor-hs-ntor-curve25519-sha3-256-1:hs_key_expand";
const SERVER: &[u8] = b"Server";
const INTRODUCE1_HEADER_LEN: usize = 56;
const AUTH_KEY_AT: usize = 23;
const MAC_LEN: usize = 32;
const SALT_LEN: usize = 16;
const PEM_LINE_LEN: usize = 64;
const DIGEST_START: usize = 5;
const DIGEST_END: usize = 9;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Behavior {
    Honest,
    Missing,
    BadSignature,
    IntroRefused,
    RendezvousSilent,
    Large,
}

pub struct RelayKeys {
    pub ed_id: [u8; 32],
    pub rsa_id: [u8; 20],
    pub address: [u8; 4],
    pub port: u16,
    pub ntor: [u8; 32],
}

pub struct Consensus {
    pub valid_after_s: u64,
    pub srv_current: [u8; 32],
    pub srv_previous: [u8; 32],
}

pub struct IntroKeys {
    pub relay: usize,
    pub auth: SigningKey,
    enc_secret: [u8; 32],
    pub enc_public: [u8; 32],
}

pub struct Service {
    pub name: String,
    pub blinded: [u8; KEY_LEN],
    pub subcredential: [u8; KEY_LEN],
    pub intros: Vec<IntroKeys>,
    pub hsdirs: Vec<usize>,
    pub descriptor: String,
    pub behavior: Behavior,
}

pub struct Introduction {
    pub cookie: [u8; COOKIE_LEN],
    pub rend_ed: Option<[u8; 32]>,
    pub reply: [u8; HANDSHAKE_INFO_LEN],
    pub material: [u8; MATERIAL_LEN],
}

struct Expanded {
    scalar: Scalar,
    prefix: [u8; 32],
    public: [u8; 32],
}

impl Expanded {
    fn from_seed(seed: &[u8; 32]) -> Self {
        let mut hash = Sha512::new();
        hash.update(seed);
        let wide: [u8; 64] = hash.finalize();
        let mut clamped: [u8; 32] = wide[..32].try_into().expect("half of a SHA-512");
        clamp(&mut clamped);
        Self {
            scalar: scalar::from_bytes_reduced(&clamped),
            prefix: wide[32..].try_into().expect("half of a SHA-512"),
            public: EdwardsPoint::mul_base(&clamped).compress(),
        }
    }

    fn blind(&self, factor: &[u8; 32]) -> Self {
        let mut clamped = *factor;
        clamp(&mut clamped);
        let scalar = scalar::from_bytes_reduced(&clamped).mul(&self.scalar);
        let mut hash = Sha512::new();
        hash.update(BLINDED_PREFIX);
        hash.update(&self.prefix);
        let wide: [u8; 64] = hash.finalize();
        Self {
            scalar,
            prefix: wide[..32].try_into().expect("half of a SHA-512"),
            public: EdwardsPoint::mul_base(&scalar::to_bytes(&scalar)).compress(),
        }
    }

    fn sign(&self, message: &[u8]) -> [u8; 64] {
        let r = scalar::from_wide_bytes(&sha512(&[&self.prefix, message]));
        let big_r = EdwardsPoint::mul_base(&scalar::to_bytes(&r)).compress();
        let k = scalar::from_wide_bytes(&sha512(&[&big_r, &self.public, message]));
        let s = r.add(&k.mul(&self.scalar));
        let mut out = [0u8; 64];
        out[..32].copy_from_slice(&big_r);
        out[32..].copy_from_slice(&scalar::to_bytes(&s));
        out
    }
}

fn clamp(bytes: &mut [u8; 32]) {
    bytes[0] &= 0b1111_1000;
    bytes[31] &= 0b0111_1111;
    bytes[31] |= 0b0100_0000;
}

fn sha512(parts: &[&[u8]]) -> [u8; 64] {
    let mut hash = Sha512::new();
    for part in parts {
        hash.update(part);
    }
    hash.finalize()
}

fn sha3(parts: &[&[u8]]) -> [u8; 32] {
    let mut hash = Sha3_256::new();
    for part in parts {
        hash.update(part);
    }
    hash.finalize()
}

fn mac(key: &[u8], message: &[u8]) -> [u8; MAC_LEN] {
    let len = u64::try_from(key.len()).expect("a short key");
    sha3(&[&len.to_be_bytes(), key, message])
}

fn edwards_y(u: &[u8; 32]) -> [u8; 32] {
    let u = FieldElement::from_bytes(u);
    let denominator = u.add(&FieldElement::ONE);
    u.sub(&FieldElement::ONE)
        .mul(&denominator.invert())
        .to_bytes()
}

pub fn period_num(valid_after_s: u64) -> u64 {
    (valid_after_s - ROTATION_OFFSET_S) / (u64::from(PERIOD_MINUTES) * 60)
}

pub fn shared_random(consensus: &Consensus) -> [u8; 32] {
    let round_start_s = consensus.valid_after_s - consensus.valid_after_s % SRV_ROUND_S;
    let period_start_s =
        period_num(consensus.valid_after_s) * u64::from(PERIOD_MINUTES) * 60 + ROTATION_OFFSET_S;
    if period_start_s >= round_start_s {
        consensus.srv_current
    } else {
        consensus.srv_previous
    }
}

pub fn responsible_hsdirs(
    blinded: &[u8; 32],
    hsdirs: &[(usize, [u8; 32])],
    consensus: &Consensus,
    spread: usize,
) -> Vec<usize> {
    let srv = shared_random(consensus);
    let period = period_num(consensus.valid_after_s).to_be_bytes();
    let length = u64::from(PERIOD_MINUTES).to_be_bytes();
    let mut ring: Vec<([u8; 32], usize)> = hsdirs
        .iter()
        .map(|(relay, ed)| (sha3(&[NODE_INDEX, ed, &srv, &period, &length]), *relay))
        .collect();
    ring.sort_unstable();
    let mut chosen: Vec<usize> = Vec::new();
    for replica in 1..=N_REPLICAS {
        let target = sha3(&[
            STORE_INDEX,
            blinded,
            &replica.to_be_bytes(),
            &length,
            &period,
        ]);
        let start = ring.partition_point(|(index, _)| *index < target);
        let mut added = 0;
        for offset in 0..ring.len() {
            let relay = ring[(start + offset) % ring.len()].1;
            if added == spread {
                break;
            }
            if !chosen.contains(&relay) {
                chosen.push(relay);
                added += 1;
            }
        }
    }
    chosen
}

fn cert(
    cert_type: u8,
    certified: &[u8; 32],
    signer: &[u8; 32],
    sign: &dyn Fn(&[u8]) -> [u8; 64],
    expires_s: u64,
) -> Vec<u8> {
    let hours = u32::try_from(expires_s / SECONDS_PER_HOUR).expect("hours fit");
    let mut out = vec![1, cert_type];
    out.extend_from_slice(&hours.to_be_bytes());
    out.push(KEY_TYPE_ED25519);
    out.extend_from_slice(certified);
    out.push(1);
    out.extend_from_slice(&32u16.to_be_bytes());
    out.extend_from_slice(&[EXT_SIGNED_WITH_ED25519_KEY, 0]);
    out.extend_from_slice(signer);
    let signature = sign(&out);
    out.extend_from_slice(&signature);
    out
}

fn pem(label: &str, bytes: &[u8]) -> String {
    let body = ct_base64::encode(bytes, Alphabet::Standard);
    let mut out = format!("-----BEGIN {label}-----\n");
    for line in body.as_bytes().chunks(PEM_LINE_LEN) {
        out.push_str(std::str::from_utf8(line).expect("Base64 is ASCII"));
        out.push('\n');
    }
    let _ = writeln!(out, "-----END {label}-----");
    out
}

fn b64(bytes: &[u8]) -> String {
    ct_base64::encode(bytes, Alphabet::StandardUnpadded)
}

fn link_specifiers(relay: &RelayKeys) -> Vec<u8> {
    let mut out = vec![3, 0, 6];
    out.extend_from_slice(&relay.address);
    out.extend_from_slice(&relay.port.to_be_bytes());
    out.extend_from_slice(&[2, 20]);
    out.extend_from_slice(&relay.rsa_id);
    out.extend_from_slice(&[3, 32]);
    out.extend_from_slice(&relay.ed_id);
    out
}

struct Layer<'a> {
    blinded: &'a [u8; 32],
    subcredential: &'a [u8; 32],
    revision: u64,
}

impl Layer<'_> {
    fn encrypt(&self, plaintext: &[u8], constant: &[u8], rng: &mut Drbg) -> Vec<u8> {
        let salt = rng.array::<SALT_LEN>();
        let mut kdf = Shake256::new();
        kdf.update(self.blinded);
        kdf.update(self.subcredential);
        kdf.update(&self.revision.to_be_bytes());
        kdf.update(&salt);
        kdf.update(constant);
        let mut stream = kdf.finalize();
        let mut key = [0u8; 32];
        let mut iv = [0u8; 16];
        let mut mac_key = [0u8; 32];
        stream.squeeze(&mut key);
        stream.squeeze(&mut iv);
        stream.squeeze(&mut mac_key);
        let mut ciphertext = plaintext.to_vec();
        Aes256Ctr::new(&key, &iv).apply(&mut ciphertext);
        let tag = sha3(&[
            &32u64.to_be_bytes(),
            &mac_key,
            &16u64.to_be_bytes(),
            &salt,
            &ciphertext,
        ]);
        let mut out = salt.to_vec();
        out.extend_from_slice(&ciphertext);
        out.extend_from_slice(&tag);
        out
    }
}

pub struct ServicePlan<'a> {
    pub relays: &'a [RelayKeys],
    pub intro_relays: &'a [usize],
    pub hsdirs: &'a [(usize, [u8; 32])],
    pub consensus: Consensus,
    pub now_s: u64,
    pub behavior: Behavior,
}

impl Service {
    pub fn new(plan: &ServicePlan<'_>, rng: &mut Drbg) -> Self {
        let identity = Expanded::from_seed(&rng.array());
        let period = TimePeriod::at(
            plan.consensus.valid_after_s,
            PERIOD_MINUTES,
            ROTATION_OFFSET_S,
        )
        .expect("the simulated consensus names a time period");
        assert_eq!(
            period.interval_num,
            period_num(plan.consensus.valid_after_s)
        );
        let blinded = identity.blind(&keys::blinding_factor(&identity.public, &period));
        let library = keys::blind(&identity.public, &period).expect("a valid identity");
        assert_eq!(blinded.public, library.key);
        let subcredential = keys::subcredential(&identity.public, &blinded.public);
        let intros = plan
            .intro_relays
            .iter()
            .map(|&relay| {
                let enc_secret = rng.array::<32>();
                IntroKeys {
                    relay,
                    auth: SigningKey::from_seed(&rng.array()),
                    enc_public: x25519_base(&enc_secret),
                    enc_secret,
                }
            })
            .collect();
        let mut service = Self {
            name: OnionAddress {
                identity: identity.public,
            }
            .to_name(),
            blinded: blinded.public,
            subcredential,
            intros,
            hsdirs: responsible_hsdirs(&blinded.public, plan.hsdirs, &plan.consensus, SPREAD_STORE),
            descriptor: String::new(),
            behavior: plan.behavior,
        };
        service.descriptor = service.encode(plan, &blinded, rng);
        service
    }

    fn inner(&self, plan: &ServicePlan<'_>, signing: &SigningKey) -> String {
        let expires_s = plan.now_s + CERT_LIFETIME_S;
        let sign = |message: &[u8]| signing.sign(message).expect("signing succeeds");
        let mut out = String::from("create2-formats 2\nflow-control 1-2 31\n");
        for intro in &self.intros {
            let relay = &plan.relays[intro.relay];
            let _ = writeln!(
                out,
                "introduction-point {}",
                ct_base64::encode(&link_specifiers(relay), Alphabet::Standard)
            );
            let _ = writeln!(
                out,
                "onion-key ntor {}",
                b64(&relay_ntor(plan, intro.relay))
            );
            out.push_str("auth-key\n");
            let auth = cert(
                CERT_TYPE_HS_IP_V_SIGNING,
                intro.auth.public_key(),
                signing.public_key(),
                &sign,
                expires_s,
            );
            out.push_str(&pem("ED25519 CERT", &auth));
            let _ = writeln!(out, "enc-key ntor {}", b64(&intro.enc_public));
            out.push_str("enc-key-cert\n");
            let cross = cert(
                CERT_TYPE_HS_IP_CC_SIGNING,
                &edwards_y(&intro.enc_public),
                signing.public_key(),
                &sign,
                expires_s,
            );
            out.push_str(&pem("ED25519 CERT", &cross));
        }
        out
    }

    fn middle(inner: &[u8], layer: &Layer<'_>, pad: usize, rng: &mut Drbg) -> Vec<u8> {
        let mut out = String::from("desc-auth-type x25519\n");
        let _ = writeln!(out, "desc-auth-ephemeral-key {}", b64(&rng.array::<32>()));
        for _ in 0..16 {
            let _ = writeln!(
                out,
                "auth-client {} {} {}",
                b64(&rng.array::<8>()),
                b64(&rng.array::<16>()),
                b64(&rng.array::<16>())
            );
        }
        out.push_str("encrypted\n");
        out.push_str(&pem(
            "MESSAGE",
            &layer.encrypt(inner, ENCRYPTED_CONSTANT, rng),
        ));
        let mut bytes = out.into_bytes();
        bytes.resize(bytes.len().next_multiple_of(pad), 0);
        bytes
    }

    fn encode(&self, plan: &ServicePlan<'_>, blinded: &Expanded, rng: &mut Drbg) -> String {
        let signing = SigningKey::from_seed(&rng.array());
        let revision = plan.now_s;
        let layer = Layer {
            blinded: &self.blinded,
            subcredential: &self.subcredential,
            revision,
        };
        let inner = self.inner(plan, &signing);
        let pad = if self.behavior == Behavior::Large {
            SUPERENCRYPTED_PAD_LARGE
        } else {
            SUPERENCRYPTED_PAD
        };
        let middle = Self::middle(inner.as_bytes(), &layer, pad, rng);
        let sign = |message: &[u8]| blinded.sign(message);
        let signing_cert = cert(
            CERT_TYPE_BLINDED_ID_V_SIGNING,
            signing.public_key(),
            &blinded.public,
            &sign,
            plan.now_s + CERT_LIFETIME_S,
        );
        let mut out = String::from("hs-descriptor 3\n");
        let _ = writeln!(out, "descriptor-lifetime {DESC_LIFETIME_MINUTES}");
        out.push_str("descriptor-signing-key-cert\n");
        out.push_str(&pem("ED25519 CERT", &signing_cert));
        let _ = writeln!(out, "revision-counter {revision}");
        out.push_str("superencrypted\n");
        out.push_str(&pem(
            "MESSAGE",
            &layer.encrypt(&middle, SUPERENCRYPTED_CONSTANT, rng),
        ));
        let mut signed = SIGNATURE_PREFIX.to_vec();
        signed.extend_from_slice(out.as_bytes());
        let mut signature = signing.sign(&signed).expect("signing succeeds");
        if self.behavior == Behavior::BadSignature {
            signature[7] ^= 0x10;
        }
        let _ = writeln!(out, "signature {}", b64(&signature));
        out
    }

    pub fn serves(&self, relay: usize, path: &str) -> Option<&str> {
        let wanted = format!(
            "/tor/hs/3/{}",
            ct_base64::encode(&self.blinded, Alphabet::Standard)
        );
        let unpadded = format!("/tor/hs/3/{}", b64(&self.blinded));
        let named = path == wanted || path == unpadded;
        (named && self.behavior != Behavior::Missing && self.hsdirs.contains(&relay))
            .then_some(self.descriptor.as_str())
    }

    pub fn intro_secret(&self, intro: usize) -> [u8; 32] {
        self.intros[intro].enc_secret
    }

    pub fn intro_at(&self, relay: usize, auth_key: &[u8]) -> Option<usize> {
        self.intros.iter().position(|intro| {
            intro.relay == relay && intro.auth.public_key().as_slice() == auth_key
        })
    }

    pub fn introduce(&self, intro: usize, body: &[u8], rng: &mut Drbg) -> Option<Introduction> {
        let keys = &self.intros[intro];
        let header = body.get(..INTRODUCE1_HEADER_LEN)?;
        if header.get(AUTH_KEY_AT..AUTH_KEY_AT + KEY_LEN)? != keys.auth.public_key() {
            return None;
        }
        let rest = &body[INTRODUCE1_HEADER_LEN..];
        let client: [u8; 32] = rest.get(..KEY_LEN)?.try_into().ok()?;
        let (encrypted, claimed) = rest.split_at(rest.len().checked_sub(MAC_LEN)?);
        let shared_b = x25519(&keys.enc_secret, &client);
        let mut kdf = Shake256::new();
        for part in [
            &shared_b[..],
            keys.auth.public_key(),
            &client,
            &keys.enc_public,
            PROTOID,
            T_HSENC,
            M_HSEXPAND,
            &self.subcredential,
        ] {
            kdf.update(part);
        }
        let mut stream = kdf.finalize();
        let mut enc_key = [0u8; 32];
        let mut mac_key = [0u8; 32];
        stream.squeeze(&mut enc_key);
        stream.squeeze(&mut mac_key);
        let mut covered = header.to_vec();
        covered.extend_from_slice(encrypted);
        if mac(&mac_key, &covered) != claimed {
            return None;
        }
        let mut plaintext = encrypted[KEY_LEN..].to_vec();
        Aes256Ctr::new(&enc_key, &[0; 16]).apply(&mut plaintext);
        let cookie: [u8; COOKIE_LEN] = plaintext.get(..COOKIE_LEN)?.try_into().ok()?;
        let rend_ed = rend_ed_of(plaintext.get(COOKIE_LEN..)?);
        let (reply, material) = Self::rendezvous(keys, &client, rng);
        Some(Introduction {
            cookie,
            rend_ed,
            reply,
            material,
        })
    }

    fn rendezvous(
        keys: &IntroKeys,
        client: &[u8; 32],
        rng: &mut Drbg,
    ) -> ([u8; HANDSHAKE_INFO_LEN], [u8; MATERIAL_LEN]) {
        let y = rng.array::<32>();
        let server = x25519_base(&y);
        let shared_y = x25519(&y, client);
        let shared_b = x25519(&keys.enc_secret, client);
        let auth = keys.auth.public_key();
        let mut secret = Vec::new();
        for part in [
            &shared_y[..],
            &shared_b,
            auth,
            &keys.enc_public,
            client,
            &server,
            PROTOID,
        ] {
            secret.extend_from_slice(part);
        }
        let key_seed = mac(&secret, T_HSENC);
        let verify = mac(&secret, T_HSVERIFY);
        let mut auth_input = Vec::new();
        for part in [
            &verify[..],
            auth,
            &keys.enc_public,
            &server,
            client,
            PROTOID,
            SERVER,
        ] {
            auth_input.extend_from_slice(part);
        }
        let auth_mac = mac(&auth_input, T_HSMAC);
        let mut kdf = Shake256::new();
        kdf.update(&key_seed);
        kdf.update(M_HSEXPAND);
        let mut material = [0u8; MATERIAL_LEN];
        kdf.finalize().squeeze(&mut material);
        let mut reply = [0u8; HANDSHAKE_INFO_LEN];
        reply[..KEY_LEN].copy_from_slice(&server);
        reply[KEY_LEN..].copy_from_slice(&auth_mac);
        (reply, material)
    }
}

fn relay_ntor(plan: &ServicePlan<'_>, relay: usize) -> [u8; 32] {
    plan.relays[relay].ntor
}

fn rend_ed_of(rest: &[u8]) -> Option<[u8; 32]> {
    let (&extensions, mut at) = rest.split_first()?;
    for _ in 0..extensions {
        let len = usize::from(*at.get(1)?);
        at = at.get(2 + len..)?;
    }
    let at = at.get(1 + 2 + KEY_LEN..)?;
    let (&count, mut specs) = at.split_first()?;
    let mut found = None;
    for _ in 0..count {
        let (kind, len) = (*specs.first()?, usize::from(*specs.get(1)?));
        let body = specs.get(2..2 + len)?;
        if kind == 3 {
            found = Some(body.try_into().ok()?);
        }
        specs = specs.get(2 + len..)?;
    }
    found
}

pub struct ServiceLayer {
    forward_cipher: Aes256Ctr,
    forward_digest: Sha3_256,
    backward_cipher: Aes256Ctr,
    backward_digest: Sha3_256,
}

impl ServiceLayer {
    pub fn new(material: &[u8; MATERIAL_LEN]) -> Self {
        let (df, rest) = material.split_at(32);
        let (db, rest) = rest.split_at(32);
        let (kf, rest) = rest.split_at(32);
        let kb = &rest[..32];
        let mut forward_digest = Sha3_256::new();
        forward_digest.update(df);
        let mut backward_digest = Sha3_256::new();
        backward_digest.update(db);
        Self {
            forward_cipher: Aes256Ctr::new(kf.try_into().expect("32 bytes"), &[0; 16]),
            forward_digest,
            backward_cipher: Aes256Ctr::new(kb.try_into().expect("32 bytes"), &[0; 16]),
            backward_digest,
        }
    }

    pub fn decrypt_forward(&mut self, body: &mut Body) -> Option<SendmeTag> {
        self.forward_cipher.apply(body);
        if body[1..3] != [0, 0] {
            return None;
        }
        let mut trial = self.forward_digest.clone();
        trial.update(&body[..DIGEST_START]);
        trial.update(&[0; DIGEST_END - DIGEST_START]);
        trial.update(&body[DIGEST_END..]);
        let digest = trial.clone().finalize();
        if body[DIGEST_START..DIGEST_END] != digest[..DIGEST_END - DIGEST_START] {
            return None;
        }
        self.forward_digest = trial;
        Some(SendmeTag::Digest(
            digest[..20].try_into().expect("20 bytes"),
        ))
    }

    pub fn originate(&mut self, body: &mut Body) -> SendmeTag {
        body[1..3].fill(0);
        body[DIGEST_START..DIGEST_END].fill(0);
        self.backward_digest.update(body);
        let digest = self.backward_digest.clone().finalize();
        body[DIGEST_START..DIGEST_END].copy_from_slice(&digest[..DIGEST_END - DIGEST_START]);
        self.backward_cipher.apply(body);
        SendmeTag::Digest(digest[..20].try_into().expect("20 bytes"))
    }
}
