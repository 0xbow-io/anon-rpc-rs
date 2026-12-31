use alloc::vec::Vec;

pub const JSON_DEPTH_MAX: usize = 32;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Malformed;

pub type Result<T> = core::result::Result<T, Malformed>;

#[derive(Clone, Copy, Debug)]
pub struct Str<'a> {
    raw: &'a [u8],
    escaped: bool,
}

impl<'a> Str<'a> {
    pub fn plain(self) -> Result<&'a [u8]> {
        if self.escaped {
            Err(Malformed)
        } else {
            Ok(self.raw)
        }
    }

    pub fn eq_plain(self, name: &[u8]) -> bool {
        !self.escaped && self.raw == name
    }

    pub fn unescape_into(self, out: &mut Vec<u8>) -> Result<()> {
        out.clear();
        if !self.escaped {
            out.extend_from_slice(self.raw);
            return Ok(());
        }
        let mut rest = self.raw;
        // Bound: each turn consumes at least one byte of `raw`.
        while let Some((&byte, tail)) = rest.split_first() {
            if byte != b'\\' {
                out.push(byte);
                rest = tail;
                continue;
            }
            let (&code, tail) = tail.split_first().ok_or(Malformed)?;
            rest = tail;
            let simple = match code {
                b'"' => b'"',
                b'\\' => b'\\',
                b'/' => b'/',
                b'b' => 0x08,
                b'f' => 0x0c,
                b'n' => b'\n',
                b'r' => b'\r',
                b't' => b'\t',
                b'u' => {
                    rest = unicode_escape(rest, out)?;
                    continue;
                }
                _ => return Err(Malformed),
            };
            out.push(simple);
        }
        Ok(())
    }
}

fn hex4(text: &[u8]) -> Result<u32> {
    let digits = text.get(..4).ok_or(Malformed)?;
    let mut value = 0u32;
    for &digit in digits {
        let nibble = match digit {
            b'0'..=b'9' => digit - b'0',
            b'a'..=b'f' => digit - b'a' + 10,
            b'A'..=b'F' => digit - b'A' + 10,
            _ => return Err(Malformed),
        };
        value = (value << 4) | u32::from(nibble);
    }
    Ok(value)
}

fn unicode_escape<'a>(rest: &'a [u8], out: &mut Vec<u8>) -> Result<&'a [u8]> {
    let high = hex4(rest)?;
    let mut rest = rest.get(4..).ok_or(Malformed)?;
    let scalar = if (0xd800..0xdc00).contains(&high) {
        let tail = rest.strip_prefix(b"\\u").ok_or(Malformed)?;
        let low = hex4(tail)?;
        if !(0xdc00..0xe000).contains(&low) {
            return Err(Malformed);
        }
        rest = tail.get(4..).ok_or(Malformed)?;
        0x10000 + ((high - 0xd800) << 10) + (low - 0xdc00)
    } else if (0xdc00..0xe000).contains(&high) {
        return Err(Malformed);
    } else {
        high
    };
    let ch = char::from_u32(scalar).ok_or(Malformed)?;
    let mut buf = [0u8; 4];
    out.extend_from_slice(ch.encode_utf8(&mut buf).as_bytes());
    Ok(rest)
}

pub struct Cursor<'a> {
    src: &'a [u8],
    pos: usize,
}

impl<'a> Cursor<'a> {
    pub fn new(src: &'a [u8]) -> Self {
        Self { src, pos: 0 }
    }

    fn peek(&self) -> Option<u8> {
        self.src.get(self.pos).copied()
    }

    fn ws(&mut self) {
        // Bound: each turn advances `pos` within `src`.
        while let Some(b' ' | b'\n' | b'\r' | b'\t') = self.peek() {
            self.pos += 1;
        }
    }

    fn next_byte(&mut self) -> Option<u8> {
        self.ws();
        let byte = self.peek()?;
        self.pos += 1;
        Some(byte)
    }

    fn eat(&mut self, want: u8) -> Result<()> {
        if self.next_byte() == Some(want) {
            Ok(())
        } else {
            Err(Malformed)
        }
    }

    fn try_eat(&mut self, want: u8) -> bool {
        self.ws();
        if self.peek() == Some(want) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    pub fn end(mut self) -> Result<()> {
        self.ws();
        if self.pos == self.src.len() {
            Ok(())
        } else {
            Err(Malformed)
        }
    }

    pub fn string(&mut self) -> Result<Str<'a>> {
        self.eat(b'"')?;
        let start = self.pos;
        let mut escaped = false;
        // Bound: each turn advances `pos` within `src`.
        loop {
            let byte = self.peek().ok_or(Malformed)?;
            self.pos += 1;
            match byte {
                b'"' => break,
                b'\\' => {
                    escaped = true;
                    self.peek().ok_or(Malformed)?;
                    self.pos += 1;
                }
                0..=0x1f => return Err(Malformed),
                _ => {}
            }
        }
        let raw = self.src.get(start..self.pos - 1).ok_or(Malformed)?;
        if !escaped && core::str::from_utf8(raw).is_err() {
            return Err(Malformed);
        }
        Ok(Str { raw, escaped })
    }

    pub fn u64(&mut self) -> Result<u64> {
        self.ws();
        let digits = self.number_text()?;
        digits_u64(digits)
    }

    pub fn null_or<T>(&mut self, read: impl FnOnce(&mut Self) -> Result<T>) -> Result<Option<T>> {
        self.ws();
        if self
            .src
            .get(self.pos..)
            .is_some_and(|rest| rest.starts_with(b"null"))
        {
            self.pos += 4;
            return Ok(None);
        }
        read(self).map(Some)
    }

    pub fn bool(&mut self) -> Result<bool> {
        self.ws();
        let rest = self.src.get(self.pos..).ok_or(Malformed)?;
        if rest.starts_with(b"true") {
            self.pos += 4;
            Ok(true)
        } else if rest.starts_with(b"false") {
            self.pos += 5;
            Ok(false)
        } else {
            Err(Malformed)
        }
    }

    fn number_text(&mut self) -> Result<&'a [u8]> {
        let start = self.pos;
        if self.peek() == Some(b'-') {
            self.pos += 1;
        }
        self.digit_run(true)?;
        if self.peek() == Some(b'.') {
            self.pos += 1;
            self.digit_run(false)?;
        }
        if let Some(b'e' | b'E') = self.peek() {
            self.pos += 1;
            if let Some(b'+' | b'-') = self.peek() {
                self.pos += 1;
            }
            self.digit_run(false)?;
        }
        self.src.get(start..self.pos).ok_or(Malformed)
    }

    fn digit_run(&mut self, integer: bool) -> Result<()> {
        let start = self.pos;
        // Bound: each turn advances `pos` within `src`.
        while let Some(b'0'..=b'9') = self.peek() {
            self.pos += 1;
        }
        let run = self.src.get(start..self.pos).ok_or(Malformed)?;
        let leading_zero = integer && run.len() > 1 && run.first() == Some(&b'0');
        if run.is_empty() || leading_zero {
            Err(Malformed)
        } else {
            Ok(())
        }
    }

    pub fn members(
        &mut self,
        members_max: usize,
        mut each: impl FnMut(Str<'a>, &mut Self) -> Result<()>,
    ) -> Result<usize> {
        self.eat(b'{')?;
        if self.try_eat(b'}') {
            return Ok(0);
        }
        let mut count = 0;
        // Bound: `members_max`.
        loop {
            count += 1;
            if count > members_max {
                return Err(Malformed);
            }
            let key = self.string()?;
            self.eat(b':')?;
            each(key, self)?;
            match self.next_byte() {
                Some(b',') => {}
                Some(b'}') => return Ok(count),
                _ => return Err(Malformed),
            }
        }
    }

    pub fn elements(
        &mut self,
        elements_max: usize,
        mut each: impl FnMut(&mut Self) -> Result<()>,
    ) -> Result<usize> {
        self.eat(b'[')?;
        if self.try_eat(b']') {
            return Ok(0);
        }
        let mut count = 0;
        // Bound: `elements_max`.
        loop {
            count += 1;
            if count > elements_max {
                return Err(Malformed);
            }
            each(self)?;
            match self.next_byte() {
                Some(b',') => {}
                Some(b']') => return Ok(count),
                _ => return Err(Malformed),
            }
        }
    }

    pub fn skip(&mut self) -> Result<()> {
        let mut open = [0u8; JSON_DEPTH_MAX];
        let mut depth = 0usize;
        // Bound: every turn reads at least one byte of `src`.
        loop {
            self.scalar_or_open(&mut open, &mut depth)?;
            // Bound: every turn closes one of at most `JSON_DEPTH_MAX` open containers.
            loop {
                if depth == 0 {
                    return Ok(());
                }
                let closer = *open.get(depth - 1).ok_or(Malformed)?;
                match self.next_byte() {
                    Some(b',') => {
                        if closer == b'}' {
                            self.string()?;
                            self.eat(b':')?;
                        }
                        break;
                    }
                    Some(byte) if byte == closer => depth -= 1,
                    _ => return Err(Malformed),
                }
            }
        }
    }

    fn scalar_or_open(&mut self, open: &mut [u8; JSON_DEPTH_MAX], depth: &mut usize) -> Result<()> {
        // Bound: every turn opens one of at most `JSON_DEPTH_MAX` containers.
        loop {
            self.ws();
            let closer = match self.peek().ok_or(Malformed)? {
                b'{' => b'}',
                b'[' => b']',
                b'"' => return self.string().map(drop),
                b't' | b'f' => return self.bool().map(drop),
                b'n' => return self.null_or(|_| Err::<(), _>(Malformed)).map(drop),
                _ => return self.number_text().map(drop),
            };
            self.pos += 1;
            *open.get_mut(*depth).ok_or(Malformed)? = closer;
            *depth += 1;
            if self.try_eat(closer) {
                *depth -= 1;
                return Ok(());
            }
            if closer == b'}' {
                self.string()?;
                self.eat(b':')?;
            }
        }
    }
}

pub fn digits_u64(digits: &[u8]) -> Result<u64> {
    if digits.is_empty() || digits.len() > 20 || (digits.len() > 1 && digits.first() == Some(&b'0'))
    {
        return Err(Malformed);
    }
    let mut value = 0u64;
    for &digit in digits {
        if !digit.is_ascii_digit() {
            return Err(Malformed);
        }
        value = value
            .checked_mul(10)
            .and_then(|v| v.checked_add(u64::from(digit - b'0')))
            .ok_or(Malformed)?;
    }
    Ok(value)
}

pub fn quoted_u64(cursor: &mut Cursor<'_>) -> Result<u64> {
    digits_u64(cursor.string()?.plain()?)
}
