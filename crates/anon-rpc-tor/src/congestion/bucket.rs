pub(crate) const US_PER_S: u64 = 1_000_000;
pub(crate) const REFILL_GAP_MAX_US: u64 = (u32::MAX / 4) as u64 * US_PER_S;
pub(crate) const WAKE_BYTES_MAX: u64 = 200;
pub(crate) const TOKEN_WAIT_MIN_US: u64 = 1;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NeverEnoughTokens {
    ExceedsMax,
    ZeroRate,
    TimeNotRepresentable,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Admission {
    Bytes(u64),
    RetryAtUs(u64),
    Blocked,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TokenBucket {
    rate_bytes_per_s: u64,
    max_bytes: u64,
    bytes: u64,
    added_at_us: u64,
}

fn tokens_to_us(tokens: u64, rate_bytes_per_s: u64) -> Option<u64> {
    if rate_bytes_per_s == 0 {
        return None;
    }
    Some(tokens.saturating_mul(US_PER_S).div_ceil(rate_bytes_per_s))
}

fn us_to_tokens(elapsed_us: u64, rate_bytes_per_s: u64) -> u64 {
    rate_bytes_per_s.saturating_mul(elapsed_us) / US_PER_S
}

impl TokenBucket {
    pub fn new(rate_bytes_per_s: u64, max_bytes: u64, now_us: u64) -> Self {
        Self {
            rate_bytes_per_s,
            max_bytes,
            bytes: max_bytes,
            added_at_us: now_us,
        }
    }

    pub(crate) fn unlimited(now_us: u64) -> Self {
        Self::new(u64::MAX, u64::MAX, now_us)
    }

    pub fn bytes(&self) -> u64 {
        self.bytes
    }

    pub fn max_bytes(&self) -> u64 {
        self.max_bytes
    }

    pub fn rate_bytes_per_s(&self) -> u64 {
        self.rate_bytes_per_s
    }

    pub fn drain(&mut self, bytes: u64) -> bool {
        let Some(left) = self.bytes.checked_sub(bytes) else {
            return false;
        };
        self.bytes = left;
        true
    }

    pub fn refill(&mut self, now_us: u64) {
        let elapsed_us = now_us.saturating_sub(self.added_at_us);
        if elapsed_us > REFILL_GAP_MAX_US {
            self.added_at_us = now_us;
            return;
        }
        let added = us_to_tokens(elapsed_us, self.rate_bytes_per_s);
        self.bytes = self.max_bytes.min(self.bytes.saturating_add(added));
        let advanced_us = tokens_to_us(added, self.rate_bytes_per_s).unwrap_or(0);
        self.added_at_us = self.added_at_us.saturating_add(advanced_us);
        assert!(self.added_at_us <= now_us);
    }

    pub fn adjust(&mut self, now_us: u64, rate_bytes_per_s: u64, max_bytes: u64) {
        self.refill(now_us);
        self.added_at_us = self.added_at_us.max(now_us);
        self.rate_bytes_per_s = rate_bytes_per_s;
        self.max_bytes = max_bytes;
        self.bytes = self.bytes.min(max_bytes);
    }

    pub fn tokens_available_at_us(&self, tokens: u64) -> Result<u64, NeverEnoughTokens> {
        let needed = tokens.saturating_sub(self.bytes);
        if needed == 0 {
            return Ok(self.added_at_us);
        }
        if self.rate_bytes_per_s == 0 {
            return Err(NeverEnoughTokens::ZeroRate);
        }
        if tokens > self.max_bytes {
            return Err(NeverEnoughTokens::ExceedsMax);
        }
        let wait_us = tokens_to_us(needed, self.rate_bytes_per_s)
            .ok_or(NeverEnoughTokens::ZeroRate)?
            .max(TOKEN_WAIT_MIN_US);
        self.added_at_us
            .checked_add(wait_us)
            .ok_or(NeverEnoughTokens::TimeNotRepresentable)
    }

    pub fn admit(&mut self, now_us: u64, wanted_bytes: u64) -> Admission {
        if wanted_bytes == 0 {
            return Admission::Bytes(0);
        }
        self.refill(now_us);
        if self.bytes > 0 {
            let granted = wanted_bytes.min(self.bytes);
            self.bytes -= granted;
            return Admission::Bytes(granted);
        }
        if self.max_bytes == 0 {
            return Admission::Blocked;
        }
        let wake_bytes = wanted_bytes.min(WAKE_BYTES_MAX).min(self.max_bytes);
        assert!(wake_bytes <= self.max_bytes);
        self.tokens_available_at_us(wake_bytes)
            .map_or(Admission::Blocked, Admission::RetryAtUs)
    }
}
