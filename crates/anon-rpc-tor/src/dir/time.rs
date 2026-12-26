use super::args::byte_at;

const YEAR_ABS_MAX: i64 = 9999;
const SIGNED_YEAR_DIGITS_MAX: usize = 6;
const UNSIGNED_YEAR_DIGITS: usize = 4;
const SECONDS_PER_DAY: i64 = 86_400;
const DAYS_PER_ERA: i64 = 146_097;
const YEARS_PER_ERA: i64 = 400;
const DAYS_FROM_ERA_START_TO_EPOCH: i64 = 719_468;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct InvalidTime;

pub(crate) fn parse(text: &str, separator: u8) -> Result<i64, InvalidTime> {
    let bytes = text.as_bytes();
    let Some((year, at)) = year(bytes) else {
        return Err(InvalidTime);
    };
    let month = field(bytes, at, b'-');
    let day = field(bytes, at + 3, b'-');
    let hour = field(bytes, at + 6, separator);
    let minute = field(bytes, at + 9, b':');
    let second = field(bytes, at + 12, b':');
    let (Some(month), Some(day), Some(hour), Some(minute), Some(second)) =
        (month, day, hour, minute, second)
    else {
        return Err(InvalidTime);
    };
    if bytes.len() != at + 15 || !matches!(month, 1..=12) || hour > 23 || minute > 59 || second > 59
    {
        return Err(InvalidTime);
    }
    if day == 0 || day > days_in_month(year, month) {
        return Err(InvalidTime);
    }
    let days = days_from_civil(year, month, day);
    Ok(days * SECONDS_PER_DAY + hour * 3600 + minute * 60 + second)
}

fn digit(bytes: &[u8], index: usize) -> Option<i64> {
    match byte_at(bytes, index) {
        Some(byte @ b'0'..=b'9') => Some(i64::from(byte - b'0')),
        _ => None,
    }
}

fn year(bytes: &[u8]) -> Option<(i64, usize)> {
    let (negative, digits_max, start) = match byte_at(bytes, 0) {
        Some(b'+') => (false, SIGNED_YEAR_DIGITS_MAX, 1),
        Some(b'-') => (true, SIGNED_YEAR_DIGITS_MAX, 1),
        _ => (false, UNSIGNED_YEAR_DIGITS, 0),
    };
    let mut count = 0;
    let mut magnitude: i64 = 0;
    let mut more = true;
    // Bound: at most SIGNED_YEAR_DIGITS_MAX passes.
    while more && count < digits_max {
        match digit(bytes, start + count) {
            Some(value) => {
                magnitude = magnitude * 10 + value;
                count += 1;
            }
            None => more = false,
        }
    }
    if count < UNSIGNED_YEAR_DIGITS || magnitude > YEAR_ABS_MAX {
        return None;
    }
    Some((if negative { -magnitude } else { magnitude }, start + count))
}

fn field(bytes: &[u8], at: usize, separator: u8) -> Option<i64> {
    if byte_at(bytes, at) != Some(separator) {
        return None;
    }
    match (digit(bytes, at + 1), digit(bytes, at + 2)) {
        (Some(tens), Some(ones)) => Some(tens * 10 + ones),
        _ => None,
    }
}

fn is_leap(year: i64) -> bool {
    year % 4 == 0 && (year % 100 != 0 || year % 400 == 0)
}

fn days_in_month(year: i64, month: i64) -> i64 {
    match month {
        2 if is_leap(year) => 29,
        2 => 28,
        4 | 6 | 9 | 11 => 30,
        _ => 31,
    }
}

fn days_from_civil(year: i64, month: i64, day: i64) -> i64 {
    let year = if month <= 2 { year - 1 } else { year };
    let era = year.div_euclid(YEARS_PER_ERA);
    let year_of_era = year.rem_euclid(YEARS_PER_ERA);
    let month_from_march = (month + 9) % 12;
    let day_of_year = (153 * month_from_march + 2) / 5 + day - 1;
    let day_of_era = year_of_era * 365 + year_of_era / 4 - year_of_era / 100 + day_of_year;
    era * DAYS_PER_ERA + day_of_era - DAYS_FROM_ERA_START_TO_EPOCH
}
