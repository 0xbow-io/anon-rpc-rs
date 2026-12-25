mod soft;

#[cfg(target_arch = "x86_64")]
mod clmul;
#[cfg(target_arch = "aarch64")]
pub(crate) mod pmull;

use ct_wipe::Wipe;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Backend {
    Portable,
    #[cfg(target_arch = "aarch64")]
    Pmull,
    #[cfg(target_arch = "x86_64")]
    Clmul,
}

impl Backend {
    pub(crate) fn detect() -> Self {
        #[cfg(target_arch = "aarch64")]
        if pmull::available() {
            return Self::Pmull;
        }
        #[cfg(target_arch = "x86_64")]
        if clmul::available() {
            return Self::Clmul;
        }
        Self::Portable
    }
}

pub(crate) struct Key(Form);

impl Key {
    #[cfg(target_arch = "aarch64")]
    pub(crate) fn powers(&self) -> Option<&[u128; pmull::AGGREGATE]> {
        match &self.0 {
            Form::Pmull(powers) => Some(powers),
            Form::Portable(_) => None,
        }
    }
}

enum Form {
    Portable(soft::Key),
    #[cfg(target_arch = "aarch64")]
    Pmull([u128; pmull::AGGREGATE]),
    #[cfg(target_arch = "x86_64")]
    Clmul(u128),
}

impl Key {
    pub(crate) fn new(h: &[u8; 16], backend: Backend) -> Self {
        let h = u128::from_be_bytes(*h);
        Self(match backend {
            Backend::Portable => Form::Portable(soft::Key::new(h)),
            #[cfg(target_arch = "aarch64")]
            Backend::Pmull => Form::Pmull(pmull::powers(h)),
            #[cfg(target_arch = "x86_64")]
            Backend::Clmul => Form::Clmul(h),
        })
    }

    #[inline]
    fn mul(&self, x: u128) -> u128 {
        match &self.0 {
            Form::Portable(key) => {
                let (high, low) = soft::clmul(x, key);
                reduce(high, low)
            }
            #[cfg(target_arch = "aarch64")]
            Form::Pmull(powers) => {
                let (high, low) = pmull::clmul(x, powers[0]);
                reduce(high, low)
            }
            #[cfg(target_arch = "x86_64")]
            Form::Clmul(h) => {
                let (high, low) = clmul::clmul(x, *h);
                reduce(high, low)
            }
        }
    }

    pub(crate) fn hash(&self, aad: &[u8], ciphertext: &[u8], lengths: &[u8; 16]) -> [u8; 16] {
        #[cfg(target_arch = "aarch64")]
        if let Form::Pmull(powers) = &self.0 {
            return pmull::hash(powers, aad, ciphertext, lengths).to_be_bytes();
        }
        let mut hash = Ghash::new(self);
        hash.padded(aad);
        hash.padded(ciphertext);
        hash.block(lengths);
        hash.finish()
    }
}

impl Drop for Key {
    fn drop(&mut self) {
        match &mut self.0 {
            Form::Portable(_) => {}
            #[cfg(target_arch = "aarch64")]
            Form::Pmull(powers) => powers.wipe(),
            #[cfg(target_arch = "x86_64")]
            Form::Clmul(h) => h.wipe(),
        }
    }
}

#[inline]
pub(crate) fn reduce(high: u128, low: u128) -> u128 {
    let top = (high << 1) | (low >> 127);
    let low = low << 1;
    let folded = low ^ (low >> 1) ^ (low >> 2) ^ (low >> 7);
    let spill = (low << 127) ^ (low << 126) ^ (low << 121);
    top ^ folded ^ spill ^ (spill >> 1) ^ (spill >> 2) ^ (spill >> 7)
}

pub(crate) struct Ghash<'k> {
    key: &'k Key,
    y: u128,
}

impl<'k> Ghash<'k> {
    pub(crate) fn new(key: &'k Key) -> Self {
        Self { key, y: 0 }
    }

    #[inline]
    pub(crate) fn block(&mut self, block: &[u8; 16]) {
        self.y = self.key.mul(self.y ^ u128::from_be_bytes(*block));
    }

    #[inline]
    pub(crate) fn reversed_block(&mut self, block: &[u8; 16]) {
        self.y = self.key.mul(self.y ^ u128::from_le_bytes(*block));
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "`GhashHash.padded_spec` proves every index in bounds"
    )]
    pub(crate) fn padded(&mut self, data: &[u8]) {
        let len = data.len();
        let mut offset = 0;
        // Bound: one block per iteration, `ceil(len / 16)` iterations.
        while len - offset >= 16 {
            let mut block = [0u8; 16];
            block.copy_from_slice(&data[offset..offset + 16]);
            self.block(&block);
            offset += 16;
        }
        if offset < len {
            let mut block = [0u8; 16];
            let mut i = 0;
            // Bound: one octet per iteration, fewer than 16 since the loop above leaves less
            // than a block.
            while offset + i < len {
                block[i] = data[offset + i];
                i += 1;
            }
            self.block(&block);
        }
    }

    pub(crate) fn finish(self) -> [u8; 16] {
        self.y.to_be_bytes()
    }
}

impl Drop for Ghash<'_> {
    fn drop(&mut self) {
        self.y.wipe();
    }
}
