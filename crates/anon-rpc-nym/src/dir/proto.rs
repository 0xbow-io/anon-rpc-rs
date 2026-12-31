#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Malformed;

pub type Result<T> = core::result::Result<T, Malformed>;

pub const VARINT_BYTES_MAX: usize = 10;

pub const FIELD_NUMBER_MAX: u32 = (1 << 29) - 1;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Value<'a> {
    Varint(u64),
    Fixed64(u64),
    Bytes(&'a [u8]),
    Fixed32(u32),
}

impl<'a> Value<'a> {
    pub fn varint(self) -> Result<u64> {
        match self {
            Self::Varint(value) => Ok(value),
            _ => Err(Malformed),
        }
    }

    pub fn bytes(self) -> Result<&'a [u8]> {
        match self {
            Self::Bytes(bytes) => Ok(bytes),
            _ => Err(Malformed),
        }
    }

    pub fn string(self) -> Result<&'a str> {
        core::str::from_utf8(self.bytes()?).map_err(|_| Malformed)
    }

    pub fn uint32(self) -> Result<u32> {
        #[expect(
            clippy::cast_possible_truncation,
            reason = "prost reads uint32 as the low 32 bits"
        )]
        self.varint().map(|value| value as u32)
    }

    pub fn int32(self) -> Result<i32> {
        #[expect(
            clippy::cast_possible_truncation,
            reason = "prost reads int32 as the low 32 bits"
        )]
        self.varint().map(|value| (value as u32).cast_signed())
    }

    pub fn bool(self) -> Result<bool> {
        self.varint().map(|value| value != 0)
    }
}

pub struct Reader<'a> {
    rest: &'a [u8],
}

impl<'a> Reader<'a> {
    pub fn new(bytes: &'a [u8]) -> Self {
        Self { rest: bytes }
    }

    fn varint(&mut self) -> Result<u64> {
        let mut value = 0u64;
        for index in 0..VARINT_BYTES_MAX {
            let (&byte, tail) = self.rest.split_first().ok_or(Malformed)?;
            self.rest = tail;
            if index == VARINT_BYTES_MAX - 1 && byte > 1 {
                return Err(Malformed);
            }
            value |= u64::from(byte & 0x7f) << (7 * index);
            if byte & 0x80 == 0 {
                return Ok(value);
            }
        }
        Err(Malformed)
    }

    fn take(&mut self, len: usize) -> Result<&'a [u8]> {
        if len > self.rest.len() {
            return Err(Malformed);
        }
        let (head, tail) = self.rest.split_at(len);
        self.rest = tail;
        Ok(head)
    }

    pub fn field(&mut self) -> Option<Result<(u32, Value<'a>)>> {
        if self.rest.is_empty() {
            return None;
        }
        Some(self.read_field())
    }

    fn read_field(&mut self) -> Result<(u32, Value<'a>)> {
        let key = self.varint()?;
        let number = u32::try_from(key >> 3).map_err(|_| Malformed)?;
        if number == 0 || number > FIELD_NUMBER_MAX {
            return Err(Malformed);
        }
        let value = match key & 7 {
            0 => Value::Varint(self.varint()?),
            1 => Value::Fixed64(u64::from_le_bytes(
                self.take(8)?.try_into().map_err(|_| Malformed)?,
            )),
            2 => {
                let len = usize::try_from(self.varint()?).map_err(|_| Malformed)?;
                Value::Bytes(self.take(len)?)
            }
            5 => Value::Fixed32(u32::from_le_bytes(
                self.take(4)?.try_into().map_err(|_| Malformed)?,
            )),
            _ => return Err(Malformed),
        };
        Ok((number, value))
    }
}

pub fn for_each_field<'a>(
    bytes: &'a [u8],
    fields_max: usize,
    mut each: impl FnMut(u32, Value<'a>) -> Result<()>,
) -> Result<()> {
    let mut reader = Reader::new(bytes);
    let mut count = 0;
    // Bound: `fields_max`, and each field consumes at least one byte.
    while let Some(field) = reader.field() {
        count += 1;
        if count > fields_max {
            return Err(Malformed);
        }
        let (number, value) = field?;
        each(number, value)?;
    }
    Ok(())
}
