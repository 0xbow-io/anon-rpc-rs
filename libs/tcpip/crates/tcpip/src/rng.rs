use ct_wipe::Wipe;
pub const SEED_BYTES: usize = 32;
const BLOCK_WORDS: usize = 16;
const DOUBLE_ROUNDS: usize = 10;
const CONSTANTS: [u32; 4] = [0x6170_7865, 0x3320_646e, 0x7962_2d32, 0x6b20_6574];

pub struct Rng {
    key: [u32; 8],
    counter: u64,
    block: [u32; BLOCK_WORDS],
    used: usize,
}

impl core::fmt::Debug for Rng {
    fn fmt(&self, formatter: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        formatter.write_str("Rng")
    }
}

fn quarter(state: &mut [u32; BLOCK_WORDS], a: usize, b: usize, c: usize, d: usize) {
    let word = |index: usize| state.get(index).copied().unwrap_or(0);
    let (mut va, mut vb, mut vc, mut vd) = (word(a), word(b), word(c), word(d));
    va = va.wrapping_add(vb);
    vd = (vd ^ va).rotate_left(16);
    vc = vc.wrapping_add(vd);
    vb = (vb ^ vc).rotate_left(12);
    va = va.wrapping_add(vb);
    vd = (vd ^ va).rotate_left(8);
    vc = vc.wrapping_add(vd);
    vb = (vb ^ vc).rotate_left(7);
    for (index, value) in [(a, va), (b, vb), (c, vc), (d, vd)] {
        if let Some(slot) = state.get_mut(index) {
            *slot = value;
        }
    }
}

pub fn block(key: &[u32; 8], counter: u32, nonce: [u32; 3]) -> [u32; BLOCK_WORDS] {
    let [k0, k1, k2, k3, k4, k5, k6, k7] = *key;
    let [c0, c1, c2, c3] = CONSTANTS;
    let [n0, n1, n2] = nonce;
    let initial = [
        c0, c1, c2, c3, k0, k1, k2, k3, k4, k5, k6, k7, counter, n0, n1, n2,
    ];
    let mut state = initial;
    for _ in 0..DOUBLE_ROUNDS {
        quarter(&mut state, 0, 4, 8, 12);
        quarter(&mut state, 1, 5, 9, 13);
        quarter(&mut state, 2, 6, 10, 14);
        quarter(&mut state, 3, 7, 11, 15);
        quarter(&mut state, 0, 5, 10, 15);
        quarter(&mut state, 1, 6, 11, 12);
        quarter(&mut state, 2, 7, 8, 13);
        quarter(&mut state, 3, 4, 9, 14);
    }
    for (word, start) in state.iter_mut().zip(initial) {
        *word = word.wrapping_add(start);
    }
    state
}

impl Rng {
    pub fn new(seed: &[u8; SEED_BYTES]) -> Rng {
        let mut key = [0u32; 8];
        for (word, bytes) in key.iter_mut().zip(seed.as_chunks::<4>().0) {
            *word = u32::from_le_bytes(*bytes);
        }
        Rng {
            key,
            counter: 0,
            block: [0; BLOCK_WORDS],
            used: BLOCK_WORDS,
        }
    }

    pub fn next_u32(&mut self) -> u32 {
        if self.used >= BLOCK_WORDS {
            let low = u32::try_from(self.counter & 0xffff_ffff).unwrap_or(0);
            let high = u32::try_from(self.counter >> 32).unwrap_or(0);
            self.block = block(&self.key, low, [high, 0, 0]);
            self.counter = self.counter.wrapping_add(1);
            self.used = 0;
        }
        let word = self.block.get(self.used).copied().unwrap_or(0);
        if let Some(slot) = self.block.get_mut(self.used) {
            *slot = 0;
        }
        self.used += 1;
        word
    }

    pub fn next_u16(&mut self) -> u16 {
        u16::try_from(self.next_u32() >> 16).unwrap_or(0)
    }
}

impl Drop for Rng {
    fn drop(&mut self) {
        self.key.wipe();
        self.block.wipe();
    }
}
