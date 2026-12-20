use ct_wipe::Wipe;

use super::{CipherSuite12, EXPLICIT_NONCE_LEN, GCM_SALT_LEN};
use crate::error::{AlertDescription, Bound, Error, Reason};
use crate::messages::TLS12;
use crate::provider::{Provider, RecordKey};
use crate::record::{ContentType, HEADER_LEN, Header, MAX_CIPHERTEXT, MAX_PLAINTEXT, MAX_SEQUENCE};
use crate::suite::{IV_LEN, TAG_LEN};

pub const AAD_LEN: usize = 13;

pub struct Protection12<K: RecordKey> {
    key: K,
    iv: [u8; IV_LEN],
    explicit: bool,
    seq: u64,
    exhausted: bool,
}

impl<K: RecordKey> Drop for Protection12<K> {
    fn drop(&mut self) {
        self.iv.wipe();
    }
}

fn overflow() -> Error {
    Error::Local(AlertDescription::RecordOverflow, Reason::RecordOverflow)
}

fn mac() -> Error {
    Error::Local(AlertDescription::BadRecordMac, Reason::RecordMac)
}

pub fn additional_data(seq: u64, t: u8, version: u16, len: usize) -> [u8; AAD_LEN] {
    assert!(len <= MAX_PLAINTEXT, "one fragment");
    let mut aad = [0u8; AAD_LEN];
    let (s, rest) = aad.split_at_mut(8);
    s.copy_from_slice(&seq.to_be_bytes());
    let header = Header {
        content_type: t,
        version,
        len: u16::try_from(len).unwrap_or(u16::MAX),
    };
    rest.copy_from_slice(&header.bytes());
    aad
}

impl<K: RecordKey> Protection12<K> {
    pub fn new<P: Provider<RecordKey = K>>(
        p: &P,
        suite: CipherSuite12,
        key: &[u8],
        fixed_iv: &[u8],
        explicit_nonce_base: &[u8],
    ) -> Result<Self, Error> {
        assert!(
            key.len() == suite.aead().key_len(),
            "the suite's key length"
        );
        assert!(
            fixed_iv.len() == suite.fixed_iv_len(),
            "the suite's IV length"
        );
        assert!(
            explicit_nonce_base.is_empty()
                || explicit_nonce_base.len() == suite.explicit_nonce_len(),
            "the suite's explicit nonce length"
        );
        let key = p
            .record_key(suite.aead(), key)
            .map_err(|_| Error::Provider)?;
        let mut iv = [0u8; IV_LEN];
        let (fixed, tail) = iv.split_at_mut(fixed_iv.len());
        fixed.copy_from_slice(fixed_iv);
        tail.iter_mut()
            .zip(explicit_nonce_base)
            .for_each(|(d, s)| *d = *s);
        Ok(Self {
            key,
            iv,
            explicit: suite.explicit_nonce_len() == EXPLICIT_NONCE_LEN,
            seq: 0,
            exhausted: false,
        })
    }

    pub fn explicit_len(&self) -> usize {
        if self.explicit { EXPLICIT_NONCE_LEN } else { 0 }
    }

    pub fn overhead(&self) -> usize {
        self.explicit_len() + TAG_LEN
    }

    fn next_sequence(&mut self) -> Option<u64> {
        if self.exhausted {
            return None;
        }
        let s = self.seq;
        if s == MAX_SEQUENCE {
            self.exhausted = true;
        } else {
            self.seq += 1;
        }
        Some(s)
    }

    fn sealing_nonce(&self, seq: u64) -> [u8; IV_LEN] {
        let mut n = self.iv;
        let (_, tail) = n.split_at_mut(IV_LEN - EXPLICIT_NONCE_LEN);
        tail.iter_mut()
            .zip(seq.to_be_bytes())
            .for_each(|(d, s)| *d ^= s);
        n
    }

    fn opening_nonce(&self, seq: u64, explicit: &[u8]) -> [u8; IV_LEN] {
        if !self.explicit {
            return self.sealing_nonce(seq);
        }
        let mut n = self.iv;
        let (_, tail) = n.split_at_mut(IV_LEN - EXPLICIT_NONCE_LEN);
        tail.iter_mut().zip(explicit).for_each(|(d, s)| *d = *s);
        n
    }

    pub fn seal(
        &mut self,
        t: ContentType,
        buf: &mut [u8],
        content_len: usize,
    ) -> Result<usize, Error> {
        if content_len > MAX_PLAINTEXT {
            return Err(overflow());
        }
        let ex = self.explicit_len();
        let total = HEADER_LEN + ex + content_len + TAG_LEN;
        assert!(buf.len() >= total, "the caller sized the record");
        let Some(seq) = self.next_sequence() else {
            return Err(Error::Bound(
                AlertDescription::InternalError,
                Bound::Sequence,
            ));
        };
        let nonce = self.sealing_nonce(seq);
        let (_, explicit) = nonce.split_at(IV_LEN - EXPLICIT_NONCE_LEN);
        let aad = additional_data(seq, t.code(), TLS12, content_len);
        let len = u16::try_from(total - HEADER_LEN).map_err(|_| overflow())?;
        let header = Header {
            content_type: t.code(),
            version: TLS12,
            len,
        };
        let (head, body) = buf.split_at_mut(HEADER_LEN);
        head.copy_from_slice(&header.bytes());
        let (nonce_out, rest) = body.split_at_mut(ex);
        nonce_out.copy_from_slice(explicit.get(..ex).unwrap_or_default());
        let (content, tail) = rest.split_at_mut(content_len);
        let mut tag = [0u8; TAG_LEN];
        self.key
            .seal(&nonce, &aad, content, &mut tag)
            .map_err(|_| Error::Provider)?;
        tail.get_mut(..TAG_LEN)
            .ok_or(Error::Provider)?
            .copy_from_slice(&tag);
        Ok(total)
    }

    pub fn open(&mut self, rec: &mut [u8]) -> Result<(ContentType, usize, usize), Error> {
        let h = Header::read(rec);
        let len = usize::from(h.len);
        assert!(
            rec.len() == HEADER_LEN + len,
            "the caller framed one record"
        );
        if len > MAX_CIPHERTEXT {
            return Err(overflow());
        }
        let Some(t) = ContentType::from_code(h.content_type) else {
            return Err(Error::Local(
                AlertDescription::UnexpectedMessage,
                Reason::UnexpectedRecord,
            ));
        };
        let ex = self.explicit_len();
        if len < ex + TAG_LEN {
            return Err(mac());
        }
        let plain_len = len - ex - TAG_LEN;
        if plain_len > MAX_PLAINTEXT {
            return Err(overflow());
        }
        let Some(seq) = self.next_sequence() else {
            return Err(Error::Bound(
                AlertDescription::BadRecordMac,
                Bound::Sequence,
            ));
        };
        let body = rec.get_mut(HEADER_LEN..).ok_or_else(mac)?;
        let (explicit, sealed) = body.split_at_mut(ex);
        let nonce = self.opening_nonce(seq, explicit);
        let aad = additional_data(seq, h.content_type, h.version, plain_len);
        self.key.open(&nonce, &aad, sealed).map_err(|_| mac())?;
        Ok((t, HEADER_LEN + ex, plain_len))
    }
}

const _: () = assert!(GCM_SALT_LEN + EXPLICIT_NONCE_LEN == IV_LEN);
