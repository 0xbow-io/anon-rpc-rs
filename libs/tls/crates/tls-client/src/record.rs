use crate::error::{AlertDescription, Bound, Error, Reason};
use crate::provider::{Provider, RecordKey};
use crate::schedule::TrafficKeys;
use crate::suite::{CipherSuite, IV_LEN, TAG_LEN};

pub const MAX_PLAINTEXT: usize = 1 << 14;
pub const MAX_CIPHERTEXT: usize = (1 << 14) + 256;
pub const HEADER_LEN: usize = 5;
pub const MAX_RECORD: usize = HEADER_LEN + MAX_CIPHERTEXT;
pub const MAX_SEQUENCE: u64 = u64::MAX;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ContentType {
    ChangeCipherSpec,
    Alert,
    Handshake,
    ApplicationData,
}

impl ContentType {
    pub const fn code(self) -> u8 {
        match self {
            Self::ChangeCipherSpec => 20,
            Self::Alert => 21,
            Self::Handshake => 22,
            Self::ApplicationData => 23,
        }
    }

    pub const fn from_code(c: u8) -> Option<Self> {
        match c {
            20 => Some(Self::ChangeCipherSpec),
            21 => Some(Self::Alert),
            22 => Some(Self::Handshake),
            23 => Some(Self::ApplicationData),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Header {
    pub content_type: u8,
    pub version: u16,
    pub len: u16,
}

impl Header {
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `header_read_spec` proves every index in range"
    )]
    pub fn read(b: &[u8]) -> Self {
        Self {
            content_type: b[0],
            version: u16::from_be_bytes([b[1], b[2]]),
            len: u16::from_be_bytes([b[3], b[4]]),
        }
    }

    pub fn bytes(&self) -> [u8; HEADER_LEN] {
        let v = self.version.to_be_bytes();
        let l = self.len.to_be_bytes();
        [self.content_type, v[0], v[1], l[0], l[1]]
    }
}

fn overflow() -> Error {
    Error::Local(AlertDescription::RecordOverflow, Reason::RecordOverflow)
}

fn unexpected_record() -> Error {
    Error::Local(
        AlertDescription::UnexpectedMessage,
        Reason::UnexpectedRecord,
    )
}

pub fn check_plaintext_record(h: &Header) -> Result<ContentType, Error> {
    if usize::from(h.len) > MAX_PLAINTEXT {
        return Err(overflow());
    }
    match ContentType::from_code(h.content_type) {
        Some(t) => Ok(t),
        None => Err(unexpected_record()),
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `parse_inner_plaintext_spec` proves every index in range"
)]
pub fn parse_inner_plaintext(inner: &[u8]) -> Result<(ContentType, usize), Error> {
    let mut i = inner.len();
    // Bound: each pass shortens `i`, which starts at the record's length.
    while i > 0 && inner[i - 1] == 0 {
        i -= 1;
    }
    if i == 0 {
        return Err(Error::Local(
            AlertDescription::UnexpectedMessage,
            Reason::NoContentType,
        ));
    }
    let len = i - 1;
    if len > MAX_PLAINTEXT {
        return Err(overflow());
    }
    let Some(t) = ContentType::from_code(inner[len]) else {
        return Err(unexpected_record());
    };
    if matches!(t, ContentType::Handshake | ContentType::Alert) && len == 0 {
        return Err(Error::Local(
            AlertDescription::UnexpectedMessage,
            Reason::EmptyRecord,
        ));
    }
    Ok((t, len))
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `nonce_spec` proves every index in range"
)]
pub fn nonce(iv: &[u8; IV_LEN], seq: u64) -> [u8; IV_LEN] {
    let mut n = *iv;
    let s = seq.to_be_bytes();
    let mut i = 0;
    // Bound: one pass per octet of the 64-bit sequence number.
    while i < 8 {
        n[IV_LEN - 8 + i] ^= s[i];
        i += 1;
    }
    n
}

pub struct Protection<K: RecordKey> {
    key: K,
    iv: [u8; IV_LEN],
    seq: u64,
    exhausted: bool,
}

impl<K: RecordKey> Drop for Protection<K> {
    fn drop(&mut self) {
        ct_wipe::Wipe::wipe(&mut self.iv);
    }
}

impl<K: RecordKey> Protection<K> {
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `protection_spec` proves every index in range"
    )]
    pub fn new<P: Provider<RecordKey = K>>(
        p: &P,
        cipher_suite: CipherSuite,
        keys: &TrafficKeys,
    ) -> Result<Self, Error> {
        let key = p
            .record_key(cipher_suite.aead(), &keys.key[..keys.key_len])
            .map_err(|_| Error::Provider)?;
        Ok(Self {
            key,
            iv: keys.iv,
            seq: 0,
            exhausted: false,
        })
    }

    #[must_use]
    pub fn at_sequence(mut self, seq: u64) -> Self {
        self.seq = seq;
        self
    }

    pub fn sequence(&self) -> u64 {
        self.seq
    }

    fn next_nonce(&mut self) -> Option<[u8; IV_LEN]> {
        if self.exhausted {
            return None;
        }
        let n = nonce(&self.iv, self.seq);
        if self.seq == MAX_SEQUENCE {
            self.exhausted = true;
        } else {
            self.seq += 1;
        }
        Some(n)
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `seal_spec` proves every index in range"
    )]
    pub fn seal(
        &mut self,
        content_type: ContentType,
        buf: &mut [u8],
        content_len: usize,
        padding: usize,
    ) -> Result<usize, Error> {
        let inner_len = content_len + 1 + padding;
        if inner_len > MAX_PLAINTEXT + 1 {
            return Err(overflow());
        }
        let total = HEADER_LEN + inner_len + TAG_LEN;
        assert!(buf.len() >= total, "the caller sized the record");
        buf[HEADER_LEN + content_len] = content_type.code();
        buf[HEADER_LEN + content_len + 1..HEADER_LEN + inner_len].fill(0);
        let Ok(len) = u16::try_from(inner_len + TAG_LEN) else {
            return Err(overflow());
        };
        let header = Header {
            content_type: ContentType::ApplicationData.code(),
            version: crate::messages::TLS12,
            len,
        };
        let aad = header.bytes();
        buf[..HEADER_LEN].copy_from_slice(&aad);
        let Some(n) = self.next_nonce() else {
            return Err(Error::Bound(
                AlertDescription::InternalError,
                Bound::Sequence,
            ));
        };
        let mut tag = [0u8; TAG_LEN];
        self.key
            .seal(
                &n,
                &aad,
                &mut buf[HEADER_LEN..HEADER_LEN + inner_len],
                &mut tag,
            )
            .map_err(|_| Error::Provider)?;
        buf[HEADER_LEN + inner_len..total].copy_from_slice(&tag);
        Ok(total)
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `open_spec` proves every index in range"
    )]
    pub fn open(&mut self, rec: &mut [u8]) -> Result<(ContentType, usize), Error> {
        let h = Header::read(rec);
        let len = usize::from(h.len);
        assert!(
            rec.len() == HEADER_LEN + len,
            "the caller framed one record"
        );
        if len > MAX_CIPHERTEXT {
            return Err(overflow());
        }
        if h.content_type != ContentType::ApplicationData.code() {
            return Err(unexpected_record());
        }
        let mac = Error::Local(AlertDescription::BadRecordMac, Reason::RecordMac);
        if len < TAG_LEN {
            return Err(mac);
        }
        let Some(n) = self.next_nonce() else {
            return Err(Error::Bound(
                AlertDescription::BadRecordMac,
                Bound::Sequence,
            ));
        };
        let (aad, rest) = rec.split_at_mut(HEADER_LEN);
        self.key.open(&n, aad, rest).map_err(|_| mac)?;
        parse_inner_plaintext(&rest[..len - TAG_LEN])
    }
}
