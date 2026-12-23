use alloc::format;
use alloc::string::String;

use super::transport::civil;
use crate::channel::Skew;
use crate::kind::Kind;

pub(crate) const SKEW_NOTEWORTHY_MS: u64 = 15 * 60 * 1_000;
const PERMILLE: u64 = 1_000;
const CONN_SHARE_PERMILLE: u64 = 150;
const DIR_SHARE_PERMILLE: u64 = 850;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ConnStatus {
    Unknown,
    Handshaking,
    Working,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum DirStatus {
    Idle,
    Waiting {
        kind: Kind,
        detail: &'static str,
    },
    Consensus,
    Certs {
        have: u16,
        want: u16,
    },
    Microdescs {
        have: u32,
        want: u32,
    },
    Usable {
        fresh_until_s: u64,
        valid_until_s: u64,
    },
}

fn conn_permille(status: ConnStatus) -> u64 {
    match status {
        ConnStatus::Unknown => 0,
        ConnStatus::Handshaking => 500,
        ConnStatus::Working => PERMILLE,
    }
}

fn ratio_permille(have: u64, want: u64) -> u64 {
    (have.min(want) * PERMILLE).checked_div(want).unwrap_or(0)
}

fn dir_permille(status: DirStatus) -> u64 {
    match status {
        DirStatus::Idle | DirStatus::Waiting { .. } | DirStatus::Consensus => 0,
        DirStatus::Certs { have, want } => {
            250 + ratio_permille(u64::from(have), u64::from(want)) / 10
        }
        DirStatus::Microdescs { have, want } => {
            350 + ratio_permille(u64::from(have), u64::from(want)) * 65 / 100
        }
        DirStatus::Usable { .. } => PERMILLE,
    }
}

fn utc(unix_s: u64) -> String {
    let time = civil(unix_s);
    format!(
        "{:04}-{:02}-{:02} {:02}:{:02}:{:02} UTC",
        time.year, time.month, time.day, time.hour, time.minute, time.second
    )
}

fn conn_text(status: ConnStatus) -> &'static str {
    match status {
        ConnStatus::Unknown => "connecting to the internet",
        ConnStatus::Handshaking => "handshaking with Tor relays",
        ConnStatus::Working => "connecting successfully",
    }
}

fn dir_text(status: DirStatus) -> String {
    match status {
        DirStatus::Idle => String::from("not downloading"),
        DirStatus::Waiting { kind, detail } => {
            format!("waiting to retry the directory: {detail} ({})", kind.name())
        }
        DirStatus::Consensus => String::from("directory is fetching a consensus"),
        DirStatus::Certs { have, want } => {
            format!("directory is fetching authority certificates ({have}/{want})")
        }
        DirStatus::Microdescs { have, want } => {
            format!("directory is fetching microdescriptors ({have}/{want})")
        }
        DirStatus::Usable {
            fresh_until_s,
            valid_until_s,
        } => format!(
            "directory is usable, fresh until {}, and valid until {}",
            utc(fresh_until_s),
            utc(valid_until_s)
        ),
    }
}

fn skew_text(skew: Skew) -> Option<String> {
    match skew {
        Skew::Slow { by_ms } if by_ms > SKEW_NOTEWORTHY_MS => {
            Some(format!(". Clock is slow by around {}s", by_ms / 1_000))
        }
        Skew::Fast { by_ms } if by_ms > SKEW_NOTEWORTHY_MS => {
            Some(format!(". Clock is fast by around {}s", by_ms / 1_000))
        }
        _ => None,
    }
}

pub(crate) fn percent(conn: ConnStatus, dir: DirStatus) -> u64 {
    let weighted =
        conn_permille(conn) * CONN_SHARE_PERMILLE + dir_permille(dir) * DIR_SHARE_PERMILLE;
    (weighted + PERMILLE * 5) / (PERMILLE * 10)
}

pub(crate) fn text(
    conn: ConnStatus,
    dir: DirStatus,
    next: Option<DirStatus>,
    skew: Skew,
) -> String {
    let mut out = format!(
        "{}%: {}; {}",
        percent(conn, dir),
        conn_text(conn),
        dir_text(dir)
    );
    if let Some(next) = next {
        out.push_str("; next ");
        out.push_str(&dir_text(next));
    }
    if let Some(skew) = skew_text(skew) {
        out.push_str(&skew);
    }
    out
}
