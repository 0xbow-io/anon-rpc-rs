pub(crate) mod bitsliced;
#[cfg(any(
    feature = "kat",
    not(all(
        any(target_arch = "aarch64", target_arch = "x86_64"),
        target_feature = "aes"
    ))
))]
pub(crate) mod inverse;

#[cfg(target_arch = "aarch64")]
pub(crate) mod armv8;
#[cfg(target_arch = "x86_64")]
pub(crate) mod x86;

use ct_wipe::Wipe;

use bitsliced::Slices;

pub(crate) type Block = [u8; 16];

pub(crate) const MAX_ROUND_KEYS: usize = 15;
const MAX_WORDS: usize = 4 * MAX_ROUND_KEYS;

pub(crate) const RCON: [u8; 10] = [0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80, 0x1b, 0x36];

pub(crate) fn parameters(key_len: usize) -> (usize, usize) {
    assert!(
        key_len == 16 || key_len == 24 || key_len == 32,
        "an AES key has 16, 24 or 32 octets"
    );
    match key_len {
        16 => (4, 10),
        24 => (6, 12),
        _ => (8, 14),
    }
}

pub(crate) fn sub_word(word: [u8; 4]) -> [u8; 4] {
    let mut blocks = [[0u8; 16]; 4];
    blocks[0][0] = word[0];
    blocks[0][1] = word[1];
    blocks[0][2] = word[2];
    blocks[0][3] = word[3];
    let mut q = bitsliced::pack(&blocks);
    bitsliced::sub_bytes(&mut q);
    let mut out = bitsliced::unpack(&q);
    let result = [out[0][0], out[0][1], out[0][2], out[0][3]];
    q.wipe();
    out.wipe();
    blocks.wipe();
    result
}

#[expect(
    clippy::indexing_slicing,
    reason = "`AesKey.key_expansion_spec` proves every index in bounds"
)]
pub(crate) fn key_expansion(key: &[u8]) -> [[u8; 4]; MAX_WORDS] {
    let (nk, nr) = parameters(key.len());
    let total = 4 * (nr + 1);
    let mut w = [[0u8; 4]; MAX_WORDS];
    let mut i = 0;
    // Bound: `nk` is 4, 6 or 8 key words.
    while i < nk {
        w[i] = [key[4 * i], key[4 * i + 1], key[4 * i + 2], key[4 * i + 3]];
        i += 1;
    }
    // Bound: one word per iteration, `total - nk` iterations.
    while i < total {
        let mut temp = w[i - 1];
        if i % nk == 0 {
            temp = sub_word([temp[1], temp[2], temp[3], temp[0]]);
            temp[0] ^= RCON[i / nk - 1];
        } else if nk > 6 && i % nk == 4 {
            temp = sub_word(temp);
        }
        let prev = w[i - nk];
        w[i] = [
            prev[0] ^ temp[0],
            prev[1] ^ temp[1],
            prev[2] ^ temp[2],
            prev[3] ^ temp[3],
        ];
        temp.wipe();
        i += 1;
    }
    w
}

#[expect(
    clippy::indexing_slicing,
    reason = "`AesKey.round_keys_spec` proves every index in bounds"
)]
pub(crate) fn round_keys(w: &[[u8; 4]; MAX_WORDS]) -> [Block; MAX_ROUND_KEYS] {
    let mut keys = [[0u8; 16]; MAX_ROUND_KEYS];
    let mut i = 0;
    // Bound: `MAX_ROUND_KEYS` round keys.
    while i < MAX_ROUND_KEYS {
        let mut c = 0;
        // Bound: four columns.
        while c < 4 {
            keys[i][4 * c] = w[4 * i + c][0];
            keys[i][4 * c + 1] = w[4 * i + c][1];
            keys[i][4 * c + 2] = w[4 * i + c][2];
            keys[i][4 * c + 3] = w[4 * i + c][3];
            c += 1;
        }
        i += 1;
    }
    keys
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Backend {
    Portable,
    #[cfg(target_arch = "aarch64")]
    Armv8,
    #[cfg(target_arch = "x86_64")]
    AesNi,
}

impl Backend {
    pub(crate) fn detect() -> Self {
        #[cfg(target_arch = "aarch64")]
        if armv8::available() {
            return Self::Armv8;
        }
        #[cfg(target_arch = "x86_64")]
        if x86::available() {
            return Self::AesNi;
        }
        Self::Portable
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "`AesKey.sliced_schedule_spec` proves every index in bounds"
)]
pub(crate) fn sliced_schedule(key: &[u8], rounds: usize) -> [Slices; MAX_ROUND_KEYS] {
    let mut w = key_expansion(key);
    let mut keys = round_keys(&w);
    w.wipe();
    let mut sliced = [[0u64; 8]; MAX_ROUND_KEYS];
    let mut i = 0;
    // Bound: `rounds + 1` round keys, at most `MAX_ROUND_KEYS`.
    while i <= rounds {
        sliced[i] = bitsliced::pack(&[keys[i], keys[i], keys[i], keys[i]]);
        i += 1;
    }
    keys.wipe();
    sliced
}

pub(crate) struct Aes {
    rounds: usize,
    schedule: Schedule,
}

#[cfg_attr(
    any(target_arch = "aarch64", target_arch = "x86_64"),
    expect(
        clippy::large_enum_variant,
        reason = "a box needs `alloc`, which the in-place AEADs don't"
    )
)]
enum Schedule {
    Portable([Slices; MAX_ROUND_KEYS]),
    #[cfg(target_arch = "aarch64")]
    Armv8([Block; MAX_ROUND_KEYS]),
    #[cfg(target_arch = "x86_64")]
    AesNi([Block; MAX_ROUND_KEYS]),
}

impl Aes {
    #[inline]
    pub(crate) fn new(key: &[u8], backend: Backend) -> Self {
        let (_, rounds) = parameters(key.len());
        let schedule = match backend {
            Backend::Portable => Schedule::Portable(sliced_schedule(key, rounds)),
            #[cfg(target_arch = "aarch64")]
            Backend::Armv8 => Schedule::Armv8(armv8::expand(key)),
            #[cfg(target_arch = "x86_64")]
            Backend::AesNi => {
                let mut w = key_expansion(key);
                let keys = round_keys(&w);
                w.wipe();
                Schedule::AesNi(keys)
            }
        };
        Self { rounds, schedule }
    }

    pub(crate) fn backend(&self) -> Backend {
        match self.schedule {
            Schedule::Portable(_) => Backend::Portable,
            #[cfg(target_arch = "aarch64")]
            Schedule::Armv8(_) => Backend::Armv8,
            #[cfg(target_arch = "x86_64")]
            Schedule::AesNi(_) => Backend::AesNi,
        }
    }

    pub(crate) fn encrypt4(&self, blocks: &mut [Block; 4]) {
        match &self.schedule {
            Schedule::Portable(sliced) => {
                let mut q = bitsliced::pack(blocks);
                bitsliced::encrypt(sliced, self.rounds, &mut q);
                let mut out = bitsliced::unpack(&q);
                *blocks = out;
                out.wipe();
                q.wipe();
            }
            #[cfg(target_arch = "aarch64")]
            Schedule::Armv8(keys) => armv8::encrypt4(keys, self.rounds, blocks),
            #[cfg(target_arch = "x86_64")]
            Schedule::AesNi(keys) => x86::encrypt4(keys, self.rounds, blocks),
        }
    }

    #[cfg_attr(
        not(target_arch = "aarch64"),
        expect(
            unused_variables,
            reason = "only the ARMv8 backend has a pass of its own"
        )
    )]
    pub(crate) fn gctr(&self, j0: &Block, buffer: &mut [u8]) -> Option<Block> {
        match &self.schedule {
            #[cfg(target_arch = "aarch64")]
            Schedule::Armv8(keys) => Some(armv8::gctr(keys, self.rounds, j0, buffer)),
            _ => None,
        }
    }

    #[cfg(target_arch = "aarch64")]
    #[inline(never)]
    pub(crate) fn gcm(
        &self,
        powers: &[u128; crate::ghash::pmull::AGGREGATE],
        j0: &Block,
        aad: &[u8],
        buffer: &mut [u8],
        lengths: &Block,
        open: bool,
    ) -> Option<Block> {
        match &self.schedule {
            Schedule::Armv8(keys) => Some(armv8::gcm(
                keys,
                self.rounds,
                powers,
                j0,
                aad,
                buffer,
                lengths,
                open,
            )),
            Schedule::Portable(_) => None,
        }
    }

    pub(crate) fn encrypt1(&self, block: &mut Block) {
        #[cfg(target_arch = "aarch64")]
        if let Schedule::Armv8(keys) = &self.schedule {
            let mut no_text: [u8; 0] = [];
            *block = armv8::gctr(keys, self.rounds, block, &mut no_text);
            return;
        }
        let mut blocks = [*block, [0; 16], [0; 16], [0; 16]];
        self.encrypt4(&mut blocks);
        *block = blocks[0];
        blocks.wipe();
    }

    #[cfg(feature = "kat")]
    #[expect(
        clippy::indexing_slicing,
        reason = "`i` is below the length of both arrays"
    )]
    pub(crate) fn round_keys(&self) -> [Block; MAX_ROUND_KEYS] {
        match &self.schedule {
            Schedule::Portable(sliced) => {
                let mut keys = [[0u8; 16]; MAX_ROUND_KEYS];
                let mut i = 0;
                // Bound: `MAX_ROUND_KEYS` round keys.
                while i < MAX_ROUND_KEYS {
                    keys[i] = bitsliced::unpack(&sliced[i])[0];
                    i += 1;
                }
                keys
            }
            #[cfg(target_arch = "aarch64")]
            Schedule::Armv8(keys) => *keys,
            #[cfg(target_arch = "x86_64")]
            Schedule::AesNi(keys) => *keys,
        }
    }

    #[cfg(feature = "kat")]
    pub(crate) fn rounds(&self) -> usize {
        self.rounds
    }
}

impl Drop for Aes {
    fn drop(&mut self) {
        match &mut self.schedule {
            Schedule::Portable(sliced) => sliced.wipe(),
            #[cfg(target_arch = "aarch64")]
            Schedule::Armv8(keys) => keys.wipe(),
            #[cfg(target_arch = "x86_64")]
            Schedule::AesNi(keys) => keys.wipe(),
        }
    }
}
