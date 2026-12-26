use std::fmt::Write as _;

use json::{Value, json};

use super::{Audit, Fix, highest, osv::RELEASED_LOCKFILES};

const LINES: usize = 6;

const SEVERITIES: [&str; 5] = ["critical", "high", "moderate", "low", "unrated"];

pub fn state(audit: &Audit) -> Value {
    let findings: Vec<Value> = audit
        .findings
        .iter()
        .filter(|f| f.needs_action())
        .map(|f| {
            let (to, note) = match &f.fix {
                Fix::Refresh { to: Some(to), .. } | Fix::Upgrade { to } => (Some(to.clone()), None),
                Fix::Refresh { to: None, .. } => (None, Some("a refresh drops it".to_owned())),
                Fix::Blocked { to, blockers } => (
                    Some(to.clone()),
                    Some(match blockers.first() {
                        Some(blocker) => format!(
                            "held back by {}",
                            blocker.split_whitespace().next().unwrap_or(blocker)
                        ),
                        None => "a refresh doesn't reach it".to_owned(),
                    }),
                ),
                Fix::None => (None, Some("no fix yet".to_owned())),
            };
            let note = match (note, f.lapsed.is_empty()) {
                (note, true) => note,
                (Some(note), false) => Some(format!("{note}, acceptance lapsed")),
                (None, false) => Some("acceptance lapsed".to_owned()),
            };
            json!({
                "id": f.id,
                "url": f.url(),
                "package": f.package,
                "version": f.version,
                "lockfile": f.lockfile,
                "severity": f.severity.as_deref().unwrap_or("unrated"),
                "to": to,
                "note": note,
            })
        })
        .collect();
    let stale: Vec<Value> = audit
        .stale
        .iter()
        .map(|s| json!({"id": s.id, "package": s.package}))
        .collect();
    let dev_only = dev_only(&findings);
    json!({"severity": highest(audit), "dev_only": dev_only, "findings": findings, "stale": stale})
}

fn dev_only(findings: &[Value]) -> bool {
    findings.iter().all(|f| {
        f["lockfile"]
            .as_str()
            .is_some_and(|lockfile| !RELEASED_LOCKFILES.contains(&lockfile))
    })
}

pub fn message(event: &str, issue: &str, current: &Value) -> Result<Value, String> {
    let parts: Vec<&str> = issue.trim_end_matches('/').rsplit('/').collect();
    let [number, "issues", repository, ..] = parts[..] else {
        return Err(format!("not an issue URL: {issue}"));
    };
    let reference = format!("{repository}#{number}");
    let link = format!("*<{issue}|{reference}>*");

    let findings = list(current, "findings");
    let stale = list(current, "stale");
    let actions = current["actions"].as_str();
    let severity = overall(current);
    let count = findings.len() + stale.len();
    let summary = match (count, actions) {
        (0, Some(_)) => "a pinned action has findings".to_owned(),
        (0, None) => "no advisory needs action".to_owned(),
        (1, _) => "1 advisory needs action".to_owned(),
        (n, _) => format!("{n} advisories need action"),
    };

    let (headline, fallback) = match event {
        "opened" | "changed" => {
            let level = severity.map(|s| format!(" · {s}")).unwrap_or_default();
            let changed = if event == "changed" {
                "findings changed · "
            } else {
                ""
            };
            let scope = if dev_only(&findings) {
                "dev/test only · "
            } else {
                ""
            };
            (
                format!("{link} · {scope}{changed}{summary}{level}"),
                format!("{reference}: {scope}{changed}{summary}{level}"),
            )
        }
        "closed" => (
            format!("{link} · clear, no advisory needs action"),
            format!("{reference}: clear, no advisory needs action"),
        ),
        _ => return Err(format!("unknown event {event}")),
    };
    let lines = lines(&findings, &stale, actions, issue);
    let color = color(event, severity);
    let body = std::iter::once(headline).chain(lines).collect::<Vec<_>>();
    Ok(json!({
        "attachments": [{
            "color": color,
            "fallback": fallback,
            "text": body.join("\n"),
            "mrkdwn_in": ["text"],
        }],
        "unfurl_links": false,
        "unfurl_media": false,
    }))
}

fn list(state: &Value, field: &str) -> Vec<Value> {
    state[field].as_array().cloned().unwrap_or_default()
}

fn overall(state: &Value) -> Option<&str> {
    [state["severity"].as_str(), state["actions"].as_str()]
        .into_iter()
        .flatten()
        .filter(|level| SEVERITIES.contains(level))
        .min_by_key(|level| rank(Some(level)))
}

fn rank(level: Option<&str>) -> usize {
    SEVERITIES
        .iter()
        .position(|s| Some(*s) == level)
        .unwrap_or(SEVERITIES.len())
}

fn text(value: &Value) -> String {
    escape(value.as_str().unwrap_or_default())
}

fn escape(text: &str) -> String {
    text.replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;")
}

fn lines(findings: &[Value], stale: &[Value], actions: Option<&str>, issue: &str) -> Vec<String> {
    let mut ordered: Vec<&Value> = findings.iter().collect();
    ordered.sort_by_key(|f| rank(f["severity"].as_str()));
    let mut lines: Vec<String> = ordered.into_iter().map(finding_line).collect();
    lines.extend(stale.iter().map(|s| {
        format!(
            "{} · {} · stale acceptance",
            text(&s["id"]),
            text(&s["package"])
        )
    }));
    if let Some(level) = actions {
        lines.push(format!("Pinned actions · {level}"));
    }
    if lines.len() > LINES {
        let more = lines.len() - (LINES - 1);
        lines.truncate(LINES - 1);
        lines.push(format!("<{issue}|+{more} more in the issue>"));
    }
    lines
}

fn color(event: &str, severity: Option<&str>) -> &'static str {
    match (event, severity) {
        ("closed", _) => "#2DA44E",
        (_, Some("critical")) => "#B60205",
        (_, Some("high")) => "#D93F0B",
        (_, Some("moderate")) => "#FBCA04",
        (_, Some("low")) => "#C2E0C6",
        _ => "#8C959F",
    }
}

fn finding_line(finding: &Value) -> String {
    let mut out = format!(
        "<{}|{}> · {} {}",
        text(&finding["url"]),
        text(&finding["id"]),
        text(&finding["package"]),
        text(&finding["version"])
    );
    if let Some(to) = finding["to"].as_str() {
        let _ = write!(out, " → {}", escape(to));
    }
    let _ = write!(out, " · {}", text(&finding["severity"]));
    if let Some(note) = finding["note"].as_str() {
        let _ = write!(out, " · {}", escape(note));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::message;
    use crate::audit::vectors::{cases, text, texts};

    #[test]
    fn messages() {
        for case in cases("message") {
            let name = case["name"].as_str().unwrap();
            let payload = message(
                case["event"].as_str().unwrap(),
                case["issue"].as_str().unwrap(),
                &case["current"],
            );
            if let Some(error) = case["error"].as_str() {
                assert_eq!(payload.err().as_deref(), Some(error), "{name}");
                continue;
            }
            let attachment = &payload.unwrap()["attachments"][0];
            assert_eq!(attachment["color"], case["color"], "{name}");
            assert_eq!(attachment["fallback"], case["fallback"], "{name}");
            let lines: Vec<String> = text(&attachment["text"])
                .lines()
                .map(str::to_owned)
                .collect();
            assert_eq!(lines, texts(&case["lines"]), "{name}");
        }
    }
}
