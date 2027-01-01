pub const HEADER_BYTES: usize = 64;
pub const MESSAGE_BYTES_MAX: usize = 72 * 1024;
pub const XOF_BYTES_MAX: usize = 4096;
pub const XOF_OFFSET_MAX: u64 = 1 << 62;

#[derive(Clone, Debug)]
pub struct Input {
    pub key: [u8; 32],
    pub mac_key: Vec<u8>,
    pub context: String,
    pub info: Vec<u8>,
    pub salt: Option<Vec<u8>>,
    pub splits: [usize; 3],
    pub xof_offset: u64,
    pub xof_len: usize,
    pub okm_len: usize,
    pub out_len: usize,
    pub b2_key: Vec<u8>,
    pub message: Vec<u8>,
}

struct Reader<'a>(&'a [u8]);

impl Reader<'_> {
    fn take(&mut self, len: usize) -> Vec<u8> {
        let len = len.min(self.0.len());
        let (head, tail) = self.0.split_at(len);
        self.0 = tail;
        head.to_vec()
    }
}

fn expand(seed: &[u8], len: usize) -> Vec<u8> {
    let mut state = seed.iter().fold(0x9e37_79b9_7f4a_7c15u64, |s, b| {
        (s ^ u64::from(*b)).wrapping_mul(0x0000_0100_0000_01b3)
    });
    (0..len)
        .map(|_| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state.to_le_bytes()[3]
        })
        .collect()
}

impl Input {
    pub fn read(data: &[u8]) -> Self {
        let mut header = [0u8; HEADER_BYTES];
        let used = data.len().min(HEADER_BYTES);
        header[..used].copy_from_slice(&data[..used]);
        let mut rest = Reader(&data[used..]);
        let u16_at = |i: usize| usize::from(u16::from_le_bytes([header[i], header[i + 1]]));
        let mut key = [0u8; 32];
        key.copy_from_slice(&header[..32]);
        let mac_key = rest.take(usize::from(header[32]));
        let context = rest
            .take(usize::from(header[33] % 80))
            .iter()
            .map(|b| char::from(b' ' + b % 95))
            .collect();
        let info = rest.take(usize::from(header[34] % 64));
        let salt = (header[35] & 1 == 1).then(|| rest.take(usize::from(header[35] >> 1)));
        let offset_bits = u32::from(header[36] % 63);
        let xof_offset = (u64::from_le_bytes(header[40..48].try_into().unwrap_or_default())
            >> (63 - offset_bits))
            % XOF_OFFSET_MAX;
        let tail = rest.take(usize::MAX);
        let message = if header[52] & 0x80 == 0x80 {
            expand(
                &tail,
                u16_at(53) % (MESSAGE_BYTES_MAX + 1) + usize::from(header[55]) * 256,
            )
        } else {
            tail
        };
        let message = message
            .into_iter()
            .take(MESSAGE_BYTES_MAX)
            .collect::<Vec<_>>();
        let split = |i: usize| u16_at(i) * (1 + usize::from(header[56]) % 32) % (message.len() + 1);
        let mut splits = [split(37), split(57), split(59)];
        splits.sort_unstable();
        Self {
            key,
            mac_key,
            context,
            info,
            salt,
            splits,
            xof_offset,
            xof_len: u16_at(48) % (XOF_BYTES_MAX + 1),
            okm_len: u16_at(61) % (255 * 32 + 1),
            out_len: 1 + usize::from(header[50]) % 64,
            b2_key: key
                .iter()
                .chain(key.iter())
                .copied()
                .take(usize::from(header[51]) % 65)
                .collect(),
            message,
        }
    }

    pub fn pieces(&self) -> [&[u8]; 4] {
        let [a, b, c] = self.splits;
        let m = &self.message;
        [&m[..a], &m[a..b], &m[b..c], &m[c..]]
    }
}
