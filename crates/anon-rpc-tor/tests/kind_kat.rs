use anon_rpc_tor::kind::{Kind, of_end_reason};

const VECTORS: &str = include_str!("vectors/kinds.txt");

fn records(tag: &str) -> Vec<Vec<&'static str>> {
    VECTORS
        .lines()
        .filter(|line| !line.starts_with('#') && !line.is_empty())
        .map(|line| line.split(' ').collect::<Vec<_>>())
        .filter(|fields| fields[0] == tag)
        .map(|fields| fields[1..].to_vec())
        .collect()
}

#[test]
fn kinds_carry_artis_names() {
    let names = records("kind");
    assert_eq!(names.len(), Kind::ALL.len(), "one vector per kind");
    for (&kind, fields) in Kind::ALL.iter().zip(&names) {
        assert_eq!(kind.name(), fields[0]);
    }
}

#[test]
fn end_reasons_map_as_arti_maps_them() {
    let reasons = records("end-reason");
    assert_eq!(
        reasons.len(),
        usize::from(u8::MAX) + 1,
        "one vector per reason"
    );
    for fields in reasons {
        let reason: u8 = fields[0].parse().unwrap();
        assert_eq!(of_end_reason(reason).name(), fields[1], "reason {reason}");
    }
}
