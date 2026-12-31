use super::error::DirError;

pub const CLOCK_SKEW_MAX_S: u64 = 300;

pub const REFRESH_DELAY_S: u64 = 120;

pub const REFRESH_RETRY_S: u64 = 300;

pub const EPOCH_LENGTH_MAX_S: u64 = 7 * 24 * 3600;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EpochClock {
    pub epoch_id: u32,
    pub epoch_start_s: u64,
    pub epoch_length_s: u64,
    pub rotation_validity_epochs: u32,
    pub rotation_initial_epoch: u32,
}

impl EpochClock {
    pub fn rotation_at(&self, epoch_id: u32) -> u32 {
        epoch_id.saturating_sub(self.rotation_initial_epoch) / self.rotation_validity_epochs.max(1)
    }

    pub fn rotation(&self) -> u32 {
        self.rotation_at(self.epoch_id)
    }

    pub fn rotation_first_epoch(&self, rotation: u32) -> u32 {
        self.rotation_initial_epoch
            .saturating_add(rotation.saturating_mul(self.rotation_validity_epochs))
    }

    pub fn epoch_end_s(&self) -> u64 {
        self.epoch_start_s.saturating_add(self.epoch_length_s)
    }

    pub fn epoch_at(&self, now_s: u64) -> u32 {
        let elapsed = now_s.saturating_sub(self.epoch_start_s) / self.epoch_length_s.max(1);
        self.epoch_id
            .saturating_add(u32::try_from(elapsed).unwrap_or(u32::MAX))
    }

    pub fn refresh_due_s(&self) -> u64 {
        self.epoch_end_s().saturating_add(REFRESH_DELAY_S)
    }

    pub fn valid_until_s(&self) -> u64 {
        self.epoch_end_s().saturating_add(self.epoch_length_s)
    }

    pub fn check_clock(&self, now_s: u64) -> Result<(), DirError> {
        if now_s.saturating_add(CLOCK_SKEW_MAX_S) < self.epoch_start_s {
            if dir_canary!("dir-skew-reads-expired") {
                return Err(DirError::Expired);
            }
            return Err(DirError::ClockBehind);
        }
        if now_s >= self.valid_until_s() {
            return Err(DirError::Expired);
        }
        Ok(())
    }

    pub fn next_check_s(&self, now_s: u64) -> u64 {
        let due = self.refresh_due_s();
        if now_s < due {
            due
        } else {
            now_s
                .saturating_add(REFRESH_RETRY_S)
                .min(self.valid_until_s())
        }
    }
}

fn digits(text: &[u8], at: usize, len: usize) -> Option<u64> {
    let run = text.get(at..at + len)?;
    let mut value = 0u64;
    for &digit in run {
        if !digit.is_ascii_digit() {
            return None;
        }
        value = value * 10 + u64::from(digit - b'0');
    }
    Some(value)
}

fn days_from_civil(year: u64, month: u64, day: u64) -> Option<u64> {
    let year = i64::try_from(year).ok()? - i64::from(month <= 2);
    let era = year.div_euclid(400);
    let year_of_era = year - era * 400;
    let month = i64::try_from(month).ok()?;
    let shifted = if month > 2 { month - 3 } else { month + 9 };
    let day_of_year = (153 * shifted + 2) / 5 + i64::try_from(day).ok()? - 1;
    let day_of_era = year_of_era * 365 + year_of_era / 4 - year_of_era / 100 + day_of_year;
    u64::try_from(era * 146_097 + day_of_era - 719_468).ok()
}

fn days_in_month(year: u64, month: u64) -> u64 {
    let leap = (year.is_multiple_of(4) && !year.is_multiple_of(100)) || year.is_multiple_of(400);
    match month {
        2 if leap => 29,
        2 => 28,
        4 | 6 | 9 | 11 => 30,
        _ => 31,
    }
}

pub fn rfc3339_utc_s(text: &[u8]) -> Option<u64> {
    let separators = [(4, b'-'), (7, b'-'), (10, b'T'), (13, b':'), (16, b':')];
    if separators
        .iter()
        .any(|&(at, want)| text.get(at) != Some(&want))
    {
        return None;
    }
    let (year, month, day) = (
        digits(text, 0, 4)?,
        digits(text, 5, 2)?,
        digits(text, 8, 2)?,
    );
    let (hour, minute, second) = (
        digits(text, 11, 2)?,
        digits(text, 14, 2)?,
        digits(text, 17, 2)?,
    );
    let mut rest = text.get(19..)?;
    if let Some(fraction) = rest.strip_prefix(b".") {
        let run = fraction.iter().take_while(|b| b.is_ascii_digit()).count();
        if run == 0 || run > 9 {
            return None;
        }
        rest = fraction.get(run..)?;
    }
    let valid = rest == b"Z"
        && (1..=12).contains(&month)
        && (1..=days_in_month(year, month)).contains(&day)
        && hour < 24
        && minute < 60
        && second < 60;
    if !valid {
        return None;
    }
    let days = days_from_civil(year, month, day)?;
    Some(days * 86_400 + hour * 3600 + minute * 60 + second)
}
