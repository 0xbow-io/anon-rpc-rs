use crate::error::Error;

#[derive(Clone, Copy, Debug)]
pub struct Reader<'a> {
    input: &'a [u8],
    pos: usize,
}

impl<'a> Reader<'a> {
    pub const fn new(input: &'a [u8]) -> Self {
        Self { input, pos: 0 }
    }

    pub fn is_empty(&self) -> bool {
        self.pos == self.input.len()
    }

    pub fn position(&self) -> usize {
        self.pos
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `take_spec` proves every index in range"
    )]
    pub fn take(&mut self, n: usize) -> Result<&'a [u8], Error> {
        let rest = self.input.len() - self.pos;
        if n > rest {
            return Err(Error::decode());
        }
        let out = &self.input[self.pos..self.pos + n];
        self.pos += n;
        Ok(out)
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `uint_spec` proves every index in range"
    )]
    pub fn uint(&mut self, width: usize) -> Result<u32, Error> {
        assert!((1..=4).contains(&width), "a TLS number is 1 to 4 octets");
        let b = self.take(width)?;
        let mut v: u32 = 0;
        let mut i = 0;
        // Bound: one pass per octet of the number, at most four.
        while i < width {
            v = (v << 8) | u32::from(b[i]);
            i += 1;
        }
        Ok(v)
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `u8_spec` proves every index in range"
    )]
    pub fn u8(&mut self) -> Result<u8, Error> {
        Ok(self.take(1)?[0])
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `u16_spec` proves every index in range"
    )]
    pub fn u16(&mut self) -> Result<u16, Error> {
        let b = self.take(2)?;
        Ok(u16::from_be_bytes([b[0], b[1]]))
    }

    pub fn vector(&mut self, width: usize, min: usize, max: usize) -> Result<&'a [u8], Error> {
        let len = self.uint(width)? as usize;
        if len < min || len > max {
            return Err(Error::decode());
        }
        self.take(len)
    }

    pub fn finish(&self) -> Result<(), Error> {
        if self.is_empty() {
            Ok(())
        } else {
            Err(Error::Local(
                crate::AlertDescription::DecodeError,
                crate::Reason::TrailingBytes,
            ))
        }
    }
}

#[derive(Debug)]
pub struct Writer<'a> {
    out: &'a mut [u8],
    len: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Overflow;

impl<'a> Writer<'a> {
    pub fn new(out: &'a mut [u8]) -> Self {
        Self { out, len: 0 }
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `bytes_spec` proves every index in range"
    )]
    pub fn bytes(&mut self, b: &[u8]) -> Result<(), Overflow> {
        if b.len() > self.out.len() - self.len {
            return Err(Overflow);
        }
        self.out[self.len..self.len + b.len()].copy_from_slice(b);
        self.len += b.len();
        Ok(())
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `w_uint_spec` proves every index in range"
    )]
    pub fn uint(&mut self, width: usize, v: usize) -> Result<(), Overflow> {
        assert!((1..=4).contains(&width), "a TLS number is 1 to 4 octets");
        if width < 4 && v >> (8 * width) != 0 {
            return Err(Overflow);
        }
        let be = u32::try_from(v).map_err(|_| Overflow)?.to_be_bytes();
        self.bytes(&be[4 - width..])
    }

    pub fn u8(&mut self, v: u8) -> Result<(), Overflow> {
        self.bytes(&[v])
    }

    pub fn u16(&mut self, v: u16) -> Result<(), Overflow> {
        self.bytes(&v.to_be_bytes())
    }

    pub fn start_vector(&mut self, width: usize) -> Result<usize, Overflow> {
        let at = self.len;
        self.uint(width, 0)?;
        Ok(at)
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `end_spec` proves every index in range"
    )]
    pub fn end_vector(&mut self, at: usize, width: usize) -> Result<(), Overflow> {
        let len = self.len - at - width;
        if width < 4 && len >> (8 * width) != 0 {
            return Err(Overflow);
        }
        let be = u32::try_from(len).map_err(|_| Overflow)?.to_be_bytes();
        self.out[at..at + width].copy_from_slice(&be[4 - width..]);
        Ok(())
    }

    pub fn vector(&mut self, width: usize, b: &[u8]) -> Result<(), Overflow> {
        self.uint(width, b.len())?;
        self.bytes(b)
    }
}

pub(crate) fn copy_prefix<T: Copy>(to: &mut [T], from: &[T]) -> usize {
    let n = if from.len() < to.len() {
        from.len()
    } else {
        to.len()
    };
    let (to, _) = to.split_at_mut(n);
    let (from, _) = from.split_at(n);
    to.copy_from_slice(from);
    n
}
