//! The Slack message for a change to the tracking issue. The issue keeps the
//! audit's state, so each message can mark what is new since the last one
//! and what was resolved.

use std::collections::BTreeSet;

use serde_json::{Value, json};

use super::{Audit, Fix, highest};

/// Advisory lines past this many collapse into a link to the issue.
const LINES: usize = 6;

const SEVERITIES: [&str; 5] = ["critical", "high", "moderate", "low", "unrated"];

/// What needs action, as the tracking issue keeps it. The workflow adds
/// `actions`: the most severe finding against the pinned actions, if any.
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
                "id": f.ids[0],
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
    json!({"severity": highest(audit), "findings": findings, "stale": stale})
}

/// The incoming-webhook payload for `event` (opened, changed or closed) on
/// the issue at `issue`, given the state now and the state the issue held.
pub fn message(
    event: &str,
    issue: &str,
    current: &Value,
    previous: Option<&Value>,
) -> Result<Value, String> {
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
            let mut level = severity.map(|s| format!(" · {s}")).unwrap_or_default();
            let was = previous.and_then(overall);
            if event == "changed"
                && let Some(was) = was.filter(|was| Some(*was) != severity)
            {
                level.push_str(&format!(" (was {was})"));
            }
            let changed = if event == "changed" {
                "findings changed · "
            } else {
                ""
            };
            (
                format!("{link} · {changed}{summary}{level}"),
                format!("{reference}: {changed}{summary}{level}"),
            )
        }
        "closed" => (
            format!("{link} · clear, no advisory needs action"),
            format!("{reference}: clear, no advisory needs action"),
        ),
        _ => return Err(format!("unknown event {event}")),
    };

    let before: BTreeSet<String> = previous
        .map(|p| list(p, "findings").iter().map(key).collect())
        .unwrap_or_default();
    let after: BTreeSet<String> = findings.iter().map(key).collect();
    let fresh = |f: &Value| previous.is_some() && !before.contains(&key(f));

    let mut ordered: Vec<&Value> = findings.iter().collect();
    ordered.sort_by_key(|f| (!fresh(f), rank(f["severity"].as_str())));
    let mut lines: Vec<String> = ordered
        .into_iter()
        .map(|f| {
            let mut line = format!(
                "<{}|{}> · {} {}",
                text(&f["url"]),
                text(&f["id"]),
                text(&f["package"]),
                text(&f["version"])
            );
            if let Some(to) = f["to"].as_str() {
                line.push_str(&format!(" → {}", escape(to)));
            }
            line.push_str(&format!(" · {}", text(&f["severity"])));
            if let Some(note) = f["note"].as_str() {
                line.push_str(&format!(" · {}", escape(note)));
            }
            if fresh(f) {
                line.push_str(" · *new*");
            }
            line
        })
        .collect();
    lines.extend(stale.iter().map(|s| {
        format!(
            "{} · {} · stale acceptance",
            text(&s["id"]),
            text(&s["package"])
        )
    }));
    let had_actions = previous.and_then(|p| p["actions"].as_str()).is_some();
    if let Some(level) = actions {
        let new = if previous.is_some() && !had_actions {
            " · *new*"
        } else {
            ""
        };
        lines.push(format!("Pinned actions · {level}{new}"));
    }
    for f in previous.map(|p| list(p, "findings")).unwrap_or_default() {
        if !after.contains(&key(&f)) {
            lines.push(format!(
                "~{} · {} {}~ · resolved",
                text(&f["id"]),
                text(&f["package"]),
                text(&f["version"])
            ));
        }
    }
    if had_actions && actions.is_none() {
        lines.push("~Pinned actions~ · resolved".to_owned());
    }
    if lines.len() > LINES {
        let more = lines.len() - (LINES - 1);
        lines.truncate(LINES - 1);
        lines.push(format!("<{issue}|+{more} more in the issue>"));
    }

    let color = match (event, severity) {
        ("closed", _) => "#2DA44E",
        (_, Some("critical")) => "#B60205",
        (_, Some("high")) => "#D93F0B",
        (_, Some("moderate")) => "#FBCA04",
        (_, Some("low")) => "#C2E0C6",
        _ => "#8C959F",
    };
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

/// The most severe of the advisories and the pinned actions. The previous
/// state comes from the issue body, so anything but a known level is
/// ignored.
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

/// One advisory against one locked package.
fn key(finding: &Value) -> String {
    ["lockfile", "package", "version", "id"]
        .map(|field| finding[field].as_str().unwrap_or_default())
        .join(" ")
}

fn text(value: &Value) -> String {
    escape(value.as_str().unwrap_or_default())
}

/// `text` with the characters Slack's markup reserves escaped.
fn escape(text: &str) -> String {
    text.replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;")
}

#[cfg(test)]
mod tests {
    use serde_json::{Value, json};

    use super::message;

    const ISSUE: &str = "https://github.com/0xbow-io/anon-rpc-rs/issues/23";

    fn finding(id: &str, package: &str, severity: &str, to: Option<&str>) -> Value {
        json!({
            "id": id,
            "url": format!("https://rustsec.org/advisories/{id}.html"),
            "package": package,
            "version": "1.0.0",
            "lockfile": "Cargo.lock",
            "severity": severity,
            "to": to,
            "note": if to.is_none() { Some("no fix yet") } else { None },
        })
    }

    fn body(payload: &Value) -> Vec<&str> {
        payload["attachments"][0]["text"]
            .as_str()
            .unwrap()
            .lines()
            .collect()
    }

    #[test]
    fn lists_an_opened_issue() {
        let current = json!({
            "severity": "high",
            "findings": [
                finding("RUSTSEC-2026-0002", "url", "moderate", None),
                finding("RUSTSEC-2026-0001", "tokio", "high", Some("1.0.3")),
            ],
            "stale": [],
            "actions": null,
        });
        let payload = message("opened", ISSUE, &current, None).unwrap();
        assert_eq!(payload["attachments"][0]["color"], "#D93F0B");
        assert_eq!(
            payload["attachments"][0]["fallback"],
            "anon-rpc-rs#23: 2 advisories need action · high"
        );
        assert_eq!(
            body(&payload),
            [
                "*<https://github.com/0xbow-io/anon-rpc-rs/issues/23|anon-rpc-rs#23>* · 2 advisories need action · high",
                "<https://rustsec.org/advisories/RUSTSEC-2026-0001.html|RUSTSEC-2026-0001> · tokio 1.0.0 → 1.0.3 · high",
                "<https://rustsec.org/advisories/RUSTSEC-2026-0002.html|RUSTSEC-2026-0002> · url 1.0.0 · moderate · no fix yet",
            ]
        );
    }

    #[test]
    fn marks_what_changed() {
        let previous = json!({
            "severity": "high",
            "findings": [
                finding("RUSTSEC-2026-0001", "tokio", "high", Some("1.0.3")),
                finding("RUSTSEC-2026-0002", "url", "moderate", None),
            ],
            "stale": [],
            "actions": null,
        });
        let current = json!({
            "severity": "critical",
            "findings": [
                finding("RUSTSEC-2026-0001", "tokio", "high", Some("1.0.3")),
                finding("RUSTSEC-2026-0003", "ring", "critical", Some("1.0.1")),
            ],
            "stale": [],
            "actions": "low",
        });
        let payload = message("changed", ISSUE, &current, Some(&previous)).unwrap();
        assert_eq!(payload["attachments"][0]["color"], "#B60205");
        let lines = body(&payload);
        assert!(
            lines[0]
                .ends_with("· findings changed · 2 advisories need action · critical (was high)")
        );
        assert!(lines[1].contains("RUSTSEC-2026-0003") && lines[1].ends_with("· *new*"));
        assert!(lines[2].contains("RUSTSEC-2026-0001") && !lines[2].contains("new"));
        assert_eq!(lines[3], "Pinned actions · low · *new*");
        assert_eq!(lines[4], "~RUSTSEC-2026-0002 · url 1.0.0~ · resolved");

        let edited =
            json!({"severity": "<!channel>", "findings": [], "stale": [], "actions": null});
        let payload = message("changed", ISSUE, &current, Some(&edited)).unwrap();
        assert!(!body(&payload)[0].contains("channel"));
    }

    #[test]
    fn clears_and_collapses() {
        let previous = json!({
            "severity": "low",
            "findings": (0..8)
                .map(|n| finding(&format!("RUSTSEC-2026-{n:04}"), "a", "low", None))
                .collect::<Vec<_>>(),
            "stale": [],
            "actions": null,
        });
        let current = json!({"severity": null, "findings": [], "stale": [], "actions": null});
        let payload = message("closed", ISSUE, &current, Some(&previous)).unwrap();
        assert_eq!(payload["attachments"][0]["color"], "#2DA44E");
        let lines = body(&payload);
        assert!(lines[0].ends_with("· clear, no advisory needs action"));
        assert_eq!(lines.len(), 7);
        assert_eq!(lines[6], format!("<{ISSUE}|+3 more in the issue>"));
        assert!(message("closed", "https://github.com/x", &current, None).is_err());
    }
}
