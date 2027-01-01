use crate::connection::Connection;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Canary {
    MaskSkipsLastByte,
    SplitHeaderSkipsByte,
    ContinuationDropsFirstByte,
    PingUnanswered,
    CloseNotEchoed,
    MaskedServerFrameAccepted,
    TextUnchecked,
    OversizeAccepted,
}

pub const CANARIES: &[(&str, Canary)] = &[
    ("mask-skips-last-byte", Canary::MaskSkipsLastByte),
    ("split-header-skips-byte", Canary::SplitHeaderSkipsByte),
    (
        "continuation-drops-first-byte",
        Canary::ContinuationDropsFirstByte,
    ),
    ("ping-unanswered", Canary::PingUnanswered),
    ("close-not-echoed", Canary::CloseNotEchoed),
    (
        "masked-server-frame-accepted",
        Canary::MaskedServerFrameAccepted,
    ),
    ("text-unchecked", Canary::TextUnchecked),
    ("oversize-accepted", Canary::OversizeAccepted),
];

pub fn arm(connection: &mut Connection, name: &str) -> bool {
    match CANARIES.iter().find(|(known, _)| *known == name) {
        Some((_, canary)) => {
            connection.armed = Some(*canary);
            true
        }
        None => false,
    }
}
