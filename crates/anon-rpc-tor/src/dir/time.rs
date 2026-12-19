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
    let (year, rest) = year(bytes).ok_or(InvalidTime)?;
    let (month, rest) = rest
        .strip_prefix(b"-")
        .and_then(two_digits)
        .ok_or(InvalidTime)?;
    let (day, rest) = rest
        .strip_prefix(b"-")
        .and_then(two_digits)
        .ok_or(InvalidTime)?;
    let (hour, rest) = rest
        .strip_prefix(&[separator])
        .and_then(two_digits)
        .ok_or(InvalidTime)?;
    let (minute, rest) = rest
        .strip_prefix(b":")
        .and_then(two_digits)
        .ok_or(InvalidTime)?;
    let (second, rest) = rest
        .strip_prefix(b":")
        .and_then(two_digits)
        .ok_or(InvalidTime)?;
    if !rest.is_empty() || !(1..=12).contains(&month) || hour > 23 || minute > 59 || second > 59 {
        return Err(InvalidTime);
    }
    if day == 0 || day > days_in_month(year, month) {
        return Err(InvalidTime);
    }
    let days = days_from_civil(year, month, day);
    Ok(days * SECONDS_PER_DAY + hour * 3600 + minute * 60 + second)
}

fn year(bytes: &[u8]) -> Option<(i64, &[u8])> {
    let (negative, digits_max, rest) = match bytes.first() {
        Some(b'+') => (false, SIGNED_YEAR_DIGITS_MAX, bytes.get(1..)?),
        Some(b'-') => (true, SIGNED_YEAR_DIGITS_MAX, bytes.get(1..)?),
        _ => (false, UNSIGNED_YEAR_DIGITS, bytes),
    };
    let count = rest
        .iter()
        .take(digits_max)
        .take_while(|byte| byte.is_ascii_digit())
        .count();
    if count < UNSIGNED_YEAR_DIGITS {
        return None;
    }
    let (digits, rest) = rest.split_at_checked(count)?;
    let magnitude = digits
        .iter()
        .fold(0_i64, |value, digit| value * 10 + i64::from(digit - b'0'));
    if magnitude > YEAR_ABS_MAX {
        return None;
    }
    Some((if negative { -magnitude } else { magnitude }, rest))
}

fn two_digits(bytes: &[u8]) -> Option<(i64, &[u8])> {
    match bytes {
        [tens @ b'0'..=b'9', ones @ b'0'..=b'9', rest @ ..] => {
            Some((i64::from(tens - b'0') * 10 + i64::from(ones - b'0'), rest))
        }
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
