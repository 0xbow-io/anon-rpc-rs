const HEADER: usize = 8;
pub const OUT_MAX: usize = 600;
const KEY_MAX: usize = 200;
const CUSTOM_MAX: usize = 64;
const NAME_MAX: usize = 32;

#[derive(Clone, Copy, Debug)]
pub struct Input<'a> {
    pub split: usize,
    pub out_len: usize,
    pub rounds: usize,
    pub chunk: usize,
    pub key: &'a [u8],
    pub customization: &'a [u8],
    pub name: &'a [u8],
    pub message: &'a [u8],
}

impl<'a> Input<'a> {
    pub fn read(data: &'a [u8]) -> Self {
        let mut header = [0u8; HEADER];
        let (head, rest) = data.split_at(data.len().min(HEADER));
        header[..head.len()].copy_from_slice(head);
        let take = |rest: &mut &'a [u8], len: usize| {
            let (taken, left) = rest.split_at(len.min(rest.len()));
            *rest = left;
            taken
        };
        let mut rest = rest;
        let key = take(&mut rest, usize::from(header[3]) % (KEY_MAX + 1));
        let customization = take(&mut rest, usize::from(header[4]) % (CUSTOM_MAX + 1));
        let name = take(&mut rest, usize::from(header[5]) % (NAME_MAX + 1));
        let message = rest;
        Self {
            split: usize::from(header[0]) * message.len() / 255,
            out_len: usize::from(u16::from_le_bytes([header[1], header[2]])) % OUT_MAX,
            rounds: 1 + usize::from(header[6]) % 24,
            chunk: 1 + usize::from(header[7]) % 255,
            key,
            customization,
            name,
            message,
        }
    }
}
