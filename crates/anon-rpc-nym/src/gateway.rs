use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use core::fmt::Write as _;

use aes_gcm_siv::Aes256GcmSiv;
use ct_wipe::Wipe;
use json::RawSpan;

use crate::crypt::{self, KEY_LEN};
use crate::packet::{ACK_CONTENT_LEN, DELIVERED_LEN, FORWARD_LEN_MAX};
use crate::rng::Drbg;

pub const VERSION: u8 = 5;
const TEXT_LEN_MAX: usize = 4096;
const SALT_LEN: usize = 16;
const NONCE_LEN: usize = 12;
const TAG_LEN: usize = 16;
const SIGNATURE_LEN: usize = 64;
const MATERIAL_LEN: usize = KEY_LEN + SIGNATURE_LEN + TAG_LEN + NONCE_LEN;
const FRAME_HEAD_LEN: usize = 2 + NONCE_LEN;
pub const FRAME_LEN_MAX: usize = FRAME_HEAD_LEN + FORWARD_LEN_MAX + TAG_LEN;
pub const PACKET_AT: usize = FRAME_HEAD_LEN;
const KIND_FORWARD_V2: u8 = 2;
const KIND_PUSHED: u8 = 1;
const ENCRYPTED: u8 = 1;
const NO_CREDENTIALS: &str = "OnlyCoconutCredentials";

pub const CLAIM_BANDWIDTH: &str = r#"{"type":"claimFreeTestnetBandwidth"}"#;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GatewayError {
    Malformed,
    Unexpected,
    Version(u8),
    Identity,
    Refused,
    CredentialsRequired,
    OutOfBandwidth,
    Sealed,
    Internal,
}

#[derive(Debug, PartialEq, Eq)]
enum Text {
    Handshake { version: u8, data: Vec<u8> },
    HandshakeError,
    Register { status: bool },
    Bandwidth(i64),
    Send(i64),
    Error { credentials: bool },
    TypedError,
    Other,
}

fn member<T: json::Decode>(message: &json::RawMembers<'_>, key: &str) -> Result<T, GatewayError> {
    let value = message.get(key).ok_or(GatewayError::Malformed)?;
    value.decode().map_err(|_| GatewayError::Malformed)
}

fn parse(text: &str) -> Result<Text, GatewayError> {
    if text.len() > TEXT_LEN_MAX {
        return Err(GatewayError::Malformed);
    }
    let span = RawSpan::read(text).map_err(|_| GatewayError::Malformed)?;
    let members = span.members().map_err(|_| GatewayError::Malformed)?;
    let message = members.ok_or(GatewayError::Malformed)?;
    let kind: String = member(&message, "type")?;
    Ok(match kind.as_str() {
        "handshakePayload" => Text::Handshake {
            version: member(&message, "protocol_version")?,
            data: member(&message, "data")?,
        },
        "handshakeError" => Text::HandshakeError,
        "register" => Text::Register {
            status: member(&message, "status")?,
        },
        "bandwidth" => Text::Bandwidth(member(&message, "available_total")?),
        "send" => Text::Send(member(&message, "remaining_bandwidth")?),
        "error" => Text::Error {
            credentials: member::<String>(&message, "message")?.contains(NO_CREDENTIALS),
        },
        "typedError" => Text::TypedError,
        _ => Text::Other,
    })
}

fn refusal(text: &Text) -> GatewayError {
    match text {
        Text::HandshakeError | Text::Error { credentials: false } => GatewayError::Refused,
        Text::Error { credentials: true } => GatewayError::CredentialsRequired,
        Text::TypedError => GatewayError::OutOfBandwidth,
        _ => GatewayError::Unexpected,
    }
}

fn payload(kind: &str, data: &[u8]) -> String {
    let mut text = format!(r#"{{"type":"{kind}","protocol_version":{VERSION},"data":["#);
    for (index, byte) in data.iter().enumerate() {
        let comma = if index == 0 { "" } else { "," };
        let written = write!(text, "{comma}{byte}");
        assert!(written.is_ok(), "a string accepts every write");
    }
    text.push_str("]}");
    text
}

pub struct Identity {
    key: ed25519::SigningKey,
    pub public: [u8; KEY_LEN],
}

impl Identity {
    pub fn new(rng: &mut Drbg) -> Self {
        let mut seed = rng.array::<KEY_LEN>();
        let key = ed25519::SigningKey::from_seed(&seed);
        seed.wipe();
        let public = *key.public_key();
        Self { key, public }
    }
}

pub struct Offered {
    gateway: [u8; KEY_LEN],
    private: [u8; KEY_LEN],
    ephemeral: [u8; KEY_LEN],
    salt: [u8; SALT_LEN],
}

impl Drop for Offered {
    fn drop(&mut self) {
        self.private.wipe();
    }
}

struct SessionKey(Aes256GcmSiv);

impl SessionKey {
    fn derive(private: &[u8; KEY_LEN], public: &[u8; KEY_LEN], salt: &[u8; SALT_LEN]) -> Self {
        #[cfg(feature = "sim")]
        assert!(ecc_field::dit::holds());
        let mut shared = x25519::x25519(private, public);
        let mut key = crypt::blake3_hkdf(salt, &shared);
        let cipher = Aes256GcmSiv::new(&key);
        shared.wipe();
        key.wipe();
        Self(cipher)
    }
}

impl Offered {
    pub fn new(gateway: [u8; KEY_LEN], identity: &Identity, rng: &mut Drbg) -> (Self, String) {
        let private = rng.array::<KEY_LEN>();
        let offered = Self {
            gateway,
            private,
            ephemeral: x25519::x25519_base(&private),
            salt: rng.array(),
        };
        let mut data = identity.public.to_vec();
        data.extend_from_slice(&offered.ephemeral);
        data.extend_from_slice(&offered.salt);
        let text = payload("registerHandshakeInitRequest", &data);
        (offered, text)
    }

    pub fn read(
        self,
        text: &str,
        identity: &Identity,
        rng: &mut Drbg,
    ) -> Result<(Session, String), GatewayError> {
        let data = match parse(text)? {
            Text::Handshake { version, data } if version == VERSION => data,
            Text::Handshake { version, .. } => return Err(GatewayError::Version(version)),
            other => return Err(refusal(&other)),
        };
        let data: &[u8; MATERIAL_LEN] = data
            .as_slice()
            .try_into()
            .map_err(|_| GatewayError::Malformed)?;
        let (remote, sealed) = data
            .split_first_chunk::<KEY_LEN>()
            .ok_or(GatewayError::Malformed)?;
        let key = SessionKey::derive(&self.private, remote, &self.salt);
        self.check(&key, remote, sealed)?;
        let mut signed = [0u8; 2 * KEY_LEN];
        join(&mut signed, &self.ephemeral, remote);
        let nonce = rng.array::<NONCE_LEN>();
        let signature = identity.key.sign(&signed);
        let signature = signature.map_err(|_| GatewayError::Internal)?;
        let sealed = key.0.seal(&nonce, &[], &signature);
        let mut material = sealed.map_err(|_| GatewayError::Internal)?;
        material.extend_from_slice(&nonce);
        let session = Session {
            key,
            bandwidth: 0,
            owed: Owed::Proof,
        };
        Ok((session, payload("handshakePayload", &material)))
    }

    fn check(
        &self,
        key: &SessionKey,
        remote: &[u8; KEY_LEN],
        sealed: &[u8],
    ) -> Result<(), GatewayError> {
        let (sealed, nonce) = sealed
            .split_last_chunk::<NONCE_LEN>()
            .ok_or(GatewayError::Malformed)?;
        let opened = key.0.open(nonce, &[], sealed);
        let signature = opened.map_err(|_| GatewayError::Identity)?;
        let signature: &[u8; SIGNATURE_LEN] = signature
            .as_slice()
            .try_into()
            .map_err(|_| GatewayError::Malformed)?;
        let mut signed = [0u8; 2 * KEY_LEN];
        join(&mut signed, remote, &self.ephemeral);
        let proved = ed25519::verify_strict(&self.gateway, &signed, signature);
        if proved.is_ok() || sim_canary!("gateway-skip-signature") {
            Ok(())
        } else {
            Err(GatewayError::Identity)
        }
    }
}

fn join(out: &mut [u8; 2 * KEY_LEN], first: &[u8; KEY_LEN], second: &[u8; KEY_LEN]) {
    let (head, tail) = out.split_at_mut(KEY_LEN);
    head.copy_from_slice(first);
    tail.copy_from_slice(second);
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Owed {
    Proof,
    Registration,
    Bandwidth,
    Nothing,
}

pub struct Session {
    key: SessionKey,
    bandwidth: i64,
    owed: Owed,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Pushed<'a> {
    Ack(&'a [u8; ACK_CONTENT_LEN]),
    Message(&'a [u8; DELIVERED_LEN]),
}

impl Session {
    pub fn bandwidth(&self) -> i64 {
        self.bandwidth
    }

    pub fn is_settled(&self) -> bool {
        self.owed == Owed::Nothing
    }

    pub fn on_text(&mut self, text: &str) -> Result<(), GatewayError> {
        let text = parse(text)?;
        self.owed = match (self.owed, text) {
            (Owed::Proof, Text::Handshake { version, data }) if version == VERSION => {
                if data != [1] {
                    return Err(GatewayError::Refused);
                }
                Owed::Registration
            }
            (Owed::Registration, Text::Register { status: true }) => Owed::Bandwidth,
            (Owed::Registration, Text::Register { status: false }) => {
                return Err(GatewayError::Refused);
            }
            (Owed::Bandwidth, Text::Bandwidth(total)) if total <= 0 => {
                return Err(GatewayError::CredentialsRequired);
            }
            (Owed::Bandwidth | Owed::Nothing, Text::Bandwidth(left))
            | (Owed::Nothing, Text::Send(left)) => {
                self.bandwidth = left;
                Owed::Nothing
            }
            (_, Text::Error { credentials: true }) => {
                return Err(GatewayError::CredentialsRequired);
            }
            (_, Text::TypedError) => return Err(GatewayError::OutOfBandwidth),
            (Owed::Nothing, Text::Other | Text::Error { .. }) => Owed::Nothing,
            (_, other) => return Err(refusal(&other)),
        };
        Ok(())
    }

    pub fn seal<'a>(
        &self,
        rng: &mut Drbg,
        frame: &'a mut [u8; FRAME_LEN_MAX],
        packet_len: usize,
    ) -> Result<&'a [u8], GatewayError> {
        #[cfg(feature = "sim")]
        assert!(ecc_field::dit::holds());
        assert!(packet_len <= FORWARD_LEN_MAX);
        let nonce = rng.array::<NONCE_LEN>();
        let (head, rest) = frame.split_at_mut(FRAME_HEAD_LEN);
        let mut writer = crate::wire::Writer::new(head);
        writer.put(&[KIND_FORWARD_V2, ENCRYPTED]);
        writer.put(&nonce);
        let (packet, tail) = rest.split_at_mut(packet_len);
        let tag = self.key.0.seal_in_place_detached(&nonce, &[], packet);
        let tag = tag.map_err(|_| GatewayError::Internal)?;
        let (slot, _) = tail.split_at_mut(TAG_LEN);
        slot.copy_from_slice(&tag);
        let (sealed, _) = frame.split_at(FRAME_HEAD_LEN + packet_len + TAG_LEN);
        Ok(sealed)
    }

    pub fn open<'a>(&self, frame: &'a mut [u8]) -> Result<Pushed<'a>, GatewayError> {
        #[cfg(feature = "sim")]
        assert!(ecc_field::dit::holds());
        let (head, rest) = frame
            .split_first_chunk_mut::<FRAME_HEAD_LEN>()
            .ok_or(GatewayError::Malformed)?;
        let [KIND_PUSHED, ENCRYPTED, nonce @ ..] = head else {
            return Err(GatewayError::Unexpected);
        };
        let (packet, tag) = rest
            .split_last_chunk_mut::<TAG_LEN>()
            .ok_or(GatewayError::Malformed)?;
        self.key
            .0
            .open_in_place_detached(nonce, &[], packet, tag)
            .map_err(|_| GatewayError::Sealed)?;
        let packet: &[u8] = packet;
        if let Ok(ack) = packet.try_into() {
            return Ok(Pushed::Ack(ack));
        }
        packet
            .try_into()
            .map(Pushed::Message)
            .map_err(|_| GatewayError::Malformed)
    }
}
