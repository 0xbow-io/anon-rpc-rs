use alloc::string::String;
use alloc::vec::Vec;

pub const PAYLOAD_VERSION: u8 = 1;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DecodeError {
    Empty,
    Version,
    Short,
    Tag,
    Bool,
    Utf8,
    Length,
    Trailing,
}

pub struct Writer<'a> {
    out: &'a mut Vec<u8>,
}

impl<'a> Writer<'a> {
    pub fn versioned(out: &'a mut Vec<u8>) -> Writer<'a> {
        put_u8(out, PAYLOAD_VERSION);
        Writer { out }
    }

    pub fn raw(out: &'a mut Vec<u8>) -> Writer<'a> {
        Writer { out }
    }

    pub fn u8(&mut self, value: u8) -> &mut Self {
        put_u8(self.out, value);
        self
    }

    pub fn bool(&mut self, value: bool) -> &mut Self {
        put_bool(self.out, value);
        self
    }

    pub fn u16(&mut self, value: u16) -> &mut Self {
        put_u16(self.out, value);
        self
    }

    pub fn u32(&mut self, value: u32) -> &mut Self {
        put_u32(self.out, value);
        self
    }

    pub fn u64(&mut self, value: u64) -> &mut Self {
        put_u64(self.out, value);
        self
    }

    pub fn len(&mut self, len: usize) -> &mut Self {
        put_len(self.out, len);
        self
    }

    pub fn bytes(&mut self, bytes: &[u8]) -> &mut Self {
        put_bytes(self.out, bytes);
        self
    }

    pub fn raw_bytes(&mut self, bytes: &[u8]) -> &mut Self {
        self.out.extend_from_slice(bytes);
        self
    }

    pub fn out(&mut self) -> &mut Vec<u8> {
        self.out
    }
}

pub(crate) fn put_u8(out: &mut Vec<u8>, value: u8) {
    out.push(value);
}

pub(crate) fn put_bool(out: &mut Vec<u8>, value: bool) {
    out.push(u8::from(value));
}

pub(crate) fn put_u16(out: &mut Vec<u8>, value: u16) {
    out.extend_from_slice(&value.to_le_bytes());
}

pub(crate) fn put_u32(out: &mut Vec<u8>, value: u32) {
    out.extend_from_slice(&value.to_le_bytes());
}

pub(crate) fn put_u64(out: &mut Vec<u8>, value: u64) {
    out.extend_from_slice(&value.to_le_bytes());
}

pub(crate) fn put_len(out: &mut Vec<u8>, len: usize) {
    put_u64(out, len as u64);
}

pub(crate) fn put_bytes(out: &mut Vec<u8>, bytes: &[u8]) {
    put_len(out, bytes.len());
    out.extend_from_slice(bytes);
}

pub(crate) fn all_zero(bytes: &[u8]) -> bool {
    let mut seen = 0u8;
    let mut at = 0;
    // Bound: one turn for each byte of `bytes`.
    while at < bytes.len() {
        if let Some(byte) = bytes.get(at) {
            seen |= *byte;
        }
        at += 1;
    }
    seen == 0
}

pub struct Reader<'a> {
    rest: &'a [u8],
}

impl<'a> Reader<'a> {
    pub fn versioned(bytes: &'a [u8]) -> Result<Reader<'a>, DecodeError> {
        match bytes.split_first() {
            None => Err(DecodeError::Empty),
            Some((&PAYLOAD_VERSION, rest)) => Ok(Reader { rest }),
            Some(_) => Err(DecodeError::Version),
        }
    }

    pub fn raw(bytes: &'a [u8]) -> Reader<'a> {
        Reader { rest: bytes }
    }

    pub fn take(&mut self, len: usize) -> Result<&'a [u8], DecodeError> {
        if len > self.rest.len() {
            return Err(DecodeError::Short);
        }
        let (head, rest) = self.rest.split_at(len);
        self.rest = rest;
        Ok(head)
    }

    pub fn array<const N: usize>(&mut self) -> Result<[u8; N], DecodeError> {
        let mut out = [0u8; N];
        out.copy_from_slice(self.take(N)?);
        Ok(out)
    }

    pub fn u8(&mut self) -> Result<u8, DecodeError> {
        Ok(self.array::<1>()?[0])
    }

    pub fn bool(&mut self) -> Result<bool, DecodeError> {
        match self.u8()? {
            0 => Ok(false),
            1 => Ok(true),
            _ => Err(DecodeError::Bool),
        }
    }

    pub fn option(&mut self) -> Result<bool, DecodeError> {
        match self.u8()? {
            0 => Ok(false),
            1 => Ok(true),
            _ => Err(DecodeError::Tag),
        }
    }

    pub fn u16(&mut self) -> Result<u16, DecodeError> {
        Ok(u16::from_le_bytes(self.array()?))
    }

    pub fn u32(&mut self) -> Result<u32, DecodeError> {
        Ok(u32::from_le_bytes(self.array()?))
    }

    pub fn u64(&mut self) -> Result<u64, DecodeError> {
        Ok(u64::from_le_bytes(self.array()?))
    }

    pub fn length(&mut self) -> Result<usize, DecodeError> {
        let len = self.u64()?;
        let len = usize::try_from(len).map_err(|_| DecodeError::Length)?;
        if len > self.rest.len() {
            return Err(DecodeError::Short);
        }
        Ok(len)
    }

    pub fn bytes(&mut self) -> Result<&'a [u8], DecodeError> {
        let len = self.length()?;
        self.take(len)
    }

    pub fn string(&mut self) -> Result<String, DecodeError> {
        let bytes = self.bytes()?;
        let text = core::str::from_utf8(bytes).map_err(|_| DecodeError::Utf8)?;
        Ok(String::from(text))
    }

    pub fn variant(&mut self, count: u32) -> Result<u32, DecodeError> {
        let tag = self.u32()?;
        if tag >= count {
            return Err(DecodeError::Tag);
        }
        Ok(tag)
    }

    pub fn rest(&self) -> &'a [u8] {
        self.rest
    }

    pub fn finish(&self) -> Result<(), DecodeError> {
        if self.rest.is_empty() {
            Ok(())
        } else {
            Err(DecodeError::Trailing)
        }
    }

    pub fn finish_zero_padded(&self) -> Result<(), DecodeError> {
        if all_zero(self.rest) {
            Ok(())
        } else {
            Err(DecodeError::Trailing)
        }
    }
}
