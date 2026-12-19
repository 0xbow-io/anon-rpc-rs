pub fn hex(s: &str) -> Vec<u8> {
    if s == "-" {
        return Vec::new();
    }
    ct_hex::decode(s.as_bytes(), ct_hex::Alphabet::Either).expect("hex digits")
}

pub fn records(data: &str) -> impl Iterator<Item = Vec<&str>> {
    data.lines()
        .filter(|l| !l.starts_with('#') && !l.trim().is_empty())
        .map(|l| l.split(' ').collect())
}

pub fn arr<const N: usize>(v: &[u8]) -> Option<&[u8; N]> {
    v.try_into().ok()
}
