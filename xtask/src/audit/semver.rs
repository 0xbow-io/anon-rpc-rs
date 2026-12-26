use std::{cmp::Ordering, fmt};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Version {
    pub major: u64,
    pub minor: u64,
    pub patch: u64,
    pub pre: String,
    pub build: String,
}

impl Version {
    pub const fn new(major: u64, minor: u64, patch: u64) -> Self {
        Self {
            major,
            minor,
            patch,
            pre: String::new(),
            build: String::new(),
        }
    }

    pub fn parse(text: &str) -> Option<Self> {
        let (major, rest) = number(text)?;
        let (minor, rest) = number(rest.strip_prefix('.')?)?;
        let (patch, rest) = number(rest.strip_prefix('.')?)?;
        let (pre, rest) = match rest.strip_prefix('-') {
            Some(rest) => identifiers(rest, Part::Pre)?,
            None => ("", rest),
        };
        let (build, rest) = match rest.strip_prefix('+') {
            Some(rest) => identifiers(rest, Part::Build)?,
            None => ("", rest),
        };
        rest.is_empty().then(|| Self {
            major,
            minor,
            patch,
            pre: pre.to_owned(),
            build: build.to_owned(),
        })
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Part {
    Pre,
    Build,
}

fn number(text: &str) -> Option<(u64, &str)> {
    let digits_len = text.bytes().take_while(u8::is_ascii_digit).count();
    let (digits, rest) = text.split_at(digits_len);
    if digits.is_empty() || (digits.len() > 1 && digits.starts_with('0')) {
        return None;
    }
    Some((digits.parse().ok()?, rest))
}

fn numeric(identifier: &str) -> bool {
    identifier.bytes().all(|byte| byte.is_ascii_digit())
}

fn identifiers(text: &str, part: Part) -> Option<(&str, &str)> {
    let span_len = text
        .bytes()
        .take_while(|byte| byte.is_ascii_alphanumeric() || matches!(byte, b'-' | b'.'))
        .count();
    let (span, rest) = text.split_at(span_len);
    let valid = span.split('.').all(|identifier| {
        let leading_zero = part == Part::Pre
            && identifier.len() > 1
            && numeric(identifier)
            && identifier.starts_with('0');
        !identifier.is_empty() && !leading_zero
    });
    valid.then_some((span, rest))
}

fn precedence(left: &str, right: &str) -> Ordering {
    let mut rights = right.split('.');
    for left in left.split('.') {
        let Some(right) = rights.next() else {
            return Ordering::Greater;
        };
        let ordering = match (numeric(left), numeric(right)) {
            (true, true) => {
                let (left_value, right_value) =
                    (left.trim_start_matches('0'), right.trim_start_matches('0'));
                left_value
                    .len()
                    .cmp(&right_value.len())
                    .then_with(|| left_value.cmp(right_value))
                    .then_with(|| left.len().cmp(&right.len()))
            }
            (true, false) => Ordering::Less,
            (false, true) => Ordering::Greater,
            (false, false) => left.cmp(right),
        };
        if ordering != Ordering::Equal {
            return ordering;
        }
    }
    if rights.next().is_none() {
        Ordering::Equal
    } else {
        Ordering::Less
    }
}

fn pre_precedence(left: &str, right: &str) -> Ordering {
    match (left.is_empty(), right.is_empty()) {
        (true, true) => Ordering::Equal,
        (true, false) => Ordering::Greater,
        (false, true) => Ordering::Less,
        (false, false) => precedence(left, right),
    }
}

impl Ord for Version {
    fn cmp(&self, other: &Self) -> Ordering {
        (self.major, self.minor, self.patch)
            .cmp(&(other.major, other.minor, other.patch))
            .then_with(|| pre_precedence(&self.pre, &other.pre))
            .then_with(|| precedence(&self.build, &other.build))
    }
}

impl PartialOrd for Version {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for Version {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}.{}.{}", self.major, self.minor, self.patch)?;
        if !self.pre.is_empty() {
            write!(f, "-{}", self.pre)?;
        }
        if !self.build.is_empty() {
            write!(f, "+{}", self.build)?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use json::Value;

    use super::Version;

    fn vectors() -> Value {
        json::from_str(include_str!("../../vectors/semver.json")).unwrap()
    }

    fn texts<'a>(vectors: &'a Value, key: &str) -> impl Iterator<Item = &'a str> {
        vectors[key]
            .as_array()
            .unwrap()
            .iter()
            .map(|text| text.as_str().unwrap())
    }

    #[test]
    fn parses() {
        let vectors = vectors();
        for text in texts(&vectors, "valid") {
            let version = Version::parse(text).unwrap_or_else(|| panic!("refused {text}"));
            assert_eq!(version.to_string(), text);
        }
        for text in texts(&vectors, "invalid") {
            assert_eq!(Version::parse(text), None, "{text}");
        }
    }

    #[test]
    fn orders() {
        let vectors = vectors();
        for chain in vectors["ordered"].as_array().unwrap() {
            let versions: Vec<Version> = chain
                .as_array()
                .unwrap()
                .iter()
                .map(|text| Version::parse(text.as_str().unwrap()).unwrap())
                .collect();
            for (i, left) in versions.iter().enumerate() {
                for (j, right) in versions.iter().enumerate() {
                    assert_eq!(left.cmp(right), i.cmp(&j), "{left} against {right}");
                    assert_eq!(left == right, i == j, "{left} against {right}");
                }
            }
        }
    }
}
