use std::fmt::Write as _;

use super::{Audit, Finding, Fix, accept};

const SEVERITIES: [&str; 4] = ["critical", "high", "moderate", "low"];

pub fn prompt(audit: &Audit, pinned_actions: bool) -> Option<String> {
    let mut items: Vec<String> = audit
        .findings
        .iter()
        .filter(|f| f.needs_action())
        .map(item)
        .collect();
    items.extend(audit.stale.iter().map(|stale| {
        format!(
            "{} ({}): the advisory no longer applies. Remove this entry from {}.",
            stale.id,
            stale.package,
            accept::FILE
        )
    }));
    if pinned_actions {
        items.push(
            "zizmor reports advisories against pinned actions in .github/workflows, which \
             `zizmor .github/workflows` lists. Bump each flagged action to a release without \
             the advisory, keeping the commit pin and its version comment, in every workflow \
             that uses it, until `zizmor .github/workflows` flags none."
                .to_owned(),
        );
    }
    if items.is_empty() {
        return None;
    }
    let mut out = String::from("Fix these dependency audit findings in this repository:\n\n");
    for (n, item) in items.iter().enumerate() {
        let _ = writeln!(out, "{}. {item}", n + 1);
    }
    let _ = write!(
        out,
        "\nIn {file}, remove only the entries your fix makes stale, or that the audit reports \
         as stale. Do not add or loosen an entry: for a finding you can't fix, stop and list it \
         with what blocks it.\n\n\
         You are done when `cargo xtask audit` reports only the findings you listed as \
         unfixable, `cargo test` passes, and the changes are in one pull request.\n",
        file = accept::FILE
    );
    Some(out)
}

fn item(finding: &Finding) -> String {
    let severity = finding
        .severity
        .as_deref()
        .filter(|s| SEVERITIES.contains(s))
        .unwrap_or("unrated");
    let fix = match &finding.fix {
        Fix::Refresh {
            to: Some(to),
            command,
        } => format!("Run `{command}`, which moves it to {}.", plain(to)),
        Fix::Refresh { to: None, command } => {
            format!("Run `{command}`, which drops it from the lockfile.")
        }
        Fix::Blocked { to, blockers } if blockers.is_empty() => format!(
            "{} fixes it, but a lockfile refresh doesn't reach it. Raise the requirement \
             that holds it back if a release allows it.",
            plain(to)
        ),
        Fix::Blocked { to, blockers } => format!(
            "{} fixes it, but these requirements hold it back: {}. Raise them if a release \
             allows it.",
            plain(to),
            blockers.join("; ")
        ),
        Fix::Upgrade { to } => format!("Upgrade it to {}.", plain(to)),
        Fix::None => "No release fixes it. List it.".to_owned(),
    };
    let lapsed = if finding.lapsed.is_empty() {
        String::new()
    } else {
        format!(" Its acceptance in {} lapsed.", accept::FILE)
    };
    format!(
        "{} ({severity}): {} {} in {}. {fix}{lapsed}",
        plain(&finding.id),
        finding.package,
        finding.version,
        finding.lockfile
    )
}

fn plain(text: &str) -> &str {
    let word = |part: &str| {
        !part.is_empty()
            && part
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || ".+_:~-".contains(c))
    };
    if text.split(" or ").all(word) {
        text
    } else {
        "[omitted]"
    }
}

#[cfg(test)]
mod tests {
    use super::prompt;
    use crate::audit::{
        Audit, Stale,
        vectors::{cases, finding, text, texts},
    };

    #[test]
    fn prompts() {
        for case in cases("prompt") {
            let name = case["name"].as_str().unwrap();
            let audit = Audit {
                findings: case["findings"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(finding)
                    .collect(),
                stale: case["stale"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|stale| Stale {
                        id: text(&stale["id"]),
                        package: text(&stale["package"]),
                    })
                    .collect(),
                informational: Vec::new(),
            };
            let prompt = prompt(&audit, case["pinned_actions"] == true);
            let lines = prompt.map(|prompt| prompt.lines().map(str::to_owned).collect::<Vec<_>>());
            let expected = case["lines"].as_array().map(|_| texts(&case["lines"]));
            assert_eq!(lines, expected, "{name}");
        }
    }
}
