const HEADER: usize = 9;
pub const OUT_MAX: usize = 1_100;
const TAG_MAX: usize = 65;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OkmLen {
    Short,
    AtBound,
    PastBound,
}

#[derive(Clone, Copy, Debug)]
pub struct Input<'a> {
    pub split: usize,
    pub out_len: usize,
    pub tag_len: usize,
    pub chunk: usize,
    pub salt: Option<&'a [u8]>,
    pub okm_len: OkmLen,
    pub key: &'a [u8],
    pub info: &'a [u8],
    pub message: &'a [u8],
}

impl<'a> Input<'a> {
    pub fn read(data: &'a [u8]) -> Self {
        let mut header = [0u8; HEADER];
        let (head, rest) = data.split_at(data.len().min(HEADER));
        header[..head.len()].copy_from_slice(head);
        let take = |rest: &mut &'a [u8], len: u8| {
            let (taken, left) = rest.split_at(usize::from(len).min(rest.len()));
            *rest = left;
            taken
        };
        let mut rest = rest;
        let key = take(&mut rest, header[3]);
        let salt = take(&mut rest, header[4]);
        let info = take(&mut rest, header[5]);
        let message = rest;
        let flags = header[8];
        Self {
            split: usize::from(header[0]) * message.len() / 255,
            out_len: usize::from(u16::from_le_bytes([header[1], header[2]])) % OUT_MAX,
            tag_len: usize::from(header[6]) % (TAG_MAX + 1),
            chunk: 1 + usize::from(header[7]) % 255,
            salt: (flags & 1 == 0).then_some(salt),
            okm_len: match (flags >> 1) & 3 {
                2 => OkmLen::AtBound,
                3 => OkmLen::PastBound,
                _ => OkmLen::Short,
            },
            key,
            info,
            message,
        }
    }

    pub fn iterations(&self) -> u32 {
        u32::try_from(self.tag_len % 4).expect("below 4")
    }

    pub fn scrypt_cost(&self) -> (u32, usize, usize) {
        let log_n = 1 + u32::try_from(self.chunk % 4).expect("below 4");
        (log_n, 1 + self.tag_len % 3, 1 + self.split % 2)
    }

    pub fn okm_len(&self, hash_len: usize) -> usize {
        let bound = 255 * hash_len;
        match self.okm_len {
            OkmLen::Short => self.out_len,
            OkmLen::AtBound => bound,
            OkmLen::PastBound => bound + 1 + self.out_len % 64,
        }
    }
}
