//! `cargo xtask audit [--report <path> --state <path> [--pinned-actions]]`:
//! check every lockfile against the OSV database with osv-scanner, and
//! report each advisory with its fix: whether `cargo update` or
//! `bun audit fix` reaches a fixed release. The report ends with a prompt
//! to hand a coding agent, which `--pinned-actions` extends to the
//! advisories zizmor reports against the pinned actions.
//!
//! An advisory needs action unless dependency-audit.toml accepts it. An
//! acceptance records the facts it was made on (the locked versions, the
//! lockfiles, what pulls the package in, and the requirements that hold
//! the fix back) and a review date, and lapses when any of them changes. An
//! acceptance that matches no advisory needs removing.

mod accept;
mod bun;
mod cargo;
mod osv;
mod prompt;
mod registry;
mod slack;

use std::{collections::BTreeMap, env, fmt::Write as _, fs, path::Path, process::Command};

use sha3::{Digest, Sha3_256};

pub use slack::message;

/// One advisory against one locked package.
pub struct Finding {
    pub lockfile: String,
    pub package: String,
    pub version: String,
    /// The advisory's id, then its aliases.
    pub ids: Vec<String>,
    pub title: String,
    pub severity: Option<String>,
    /// What pulls the package in: workspace crates, or a project's direct
    /// dependencies.
    pub via: Vec<String>,
    pub fix: Fix,
    /// The reason dependency-audit.toml gives, when an entry accepts it.
    pub accepted: Option<String>,
    /// How the facts differ from what the acceptance recorded.
    pub lapsed: Vec<String>,
}

pub enum Fix {
    /// `command` moves the package to `to`, a fixed release, or drops it
    /// when `to` is `None`.
    Refresh { to: Option<String>, command: String },
    /// `to` fixes it, but a refresh doesn't reach it. `blockers` are the
    /// dependents whose ranges hold it, where the package manager says.
    Blocked { to: String, blockers: Vec<String> },
    /// The advisory lists a fix in `to`, and the audit can't tell whether a
    /// refresh reaches it.
    Upgrade { to: String },
    /// No release fixes it.
    None,
}

/// An informational advisory, such as a crate RustSec lists as unmaintained.
pub struct Informational {
    pub lockfile: String,
    pub package: String,
    pub version: String,
    pub id: String,
    pub kind: String,
    pub title: String,
}

/// An acceptance that matches no advisory.
pub struct Stale {
    pub id: String,
    pub package: String,
}

#[derive(Default)]
pub struct Audit {
    pub findings: Vec<Finding>,
    pub stale: Vec<Stale>,
    pub informational: Vec<Informational>,
}

impl Finding {
    fn needs_action(&self) -> bool {
        self.accepted.is_none()
            || !self.lapsed.is_empty()
            || matches!(self.fix, Fix::Refresh { .. })
    }

    fn url(&self) -> String {
        let id = &self.ids[0];
        if id.starts_with("RUSTSEC-") {
            format!("https://rustsec.org/advisories/{id}.html")
        } else if id.starts_with("GHSA-") {
            format!("https://github.com/advisories/{id}")
        } else {
            format!("https://osv.dev/vulnerability/{id}")
        }
    }
}

/// Run the audit, print the report, and write it to `report` and to the
/// GitHub Actions job summary, and what needs action to `state` as JSON.
/// `pinned_actions` says zizmor reported advisories against the pinned
/// actions, for the prompt. Returns whether nothing needs action.
pub fn run(
    root: &Path,
    report: Option<&Path>,
    state: Option<&Path>,
    pinned_actions: bool,
) -> Result<bool, String> {
    let entries = accept::read(root)?;
    let mut audit = Audit::default();
    let mut projects = BTreeMap::new();
    for hit in osv::scan(root)? {
        if let Some(kind) = hit.informational.clone() {
            audit.informational.push(Informational {
                id: hit.ids[0].clone(),
                lockfile: hit.lockfile,
                package: hit.package,
                version: hit.version,
                title: hit.title,
                kind,
            });
            continue;
        }
        // A refresh counts when it moves the package to a release the
        // advisory doesn't affect, or drops it.
        let fixes =
            |to: Option<&str>| to.is_none_or(|to| version(to).is_some_and(|v| !hit.affects(&v)));
        let blocked = |blockers| {
            hit.fixed_in()
                .map_or(Fix::None, |to| Fix::Blocked { to, blockers })
        };
        let (fix, via) = if hit.lockfile == "Cargo.lock" {
            let fix = match cargo::refresh(root, &hit.package, &hit.version)? {
                Some(to) if fixes(to.as_deref()) => Fix::Refresh {
                    to,
                    command: format!("cargo update -p {}@{}", hit.package, hit.version),
                },
                _ => blocked(Vec::new()),
            };
            let spec = format!("{}@{}", hit.package, hit.version);
            (fix, cargo::reached_from(root, &spec)?)
        } else if let Some(project) = hit.lockfile.strip_suffix("/bun.lock") {
            if !projects.contains_key(project) {
                projects.insert(project.to_owned(), bun::project(root, project)?);
            }
            let plan = &projects[project];
            let key = (hit.package.clone(), hit.version.clone());
            let fix = match (plan.fixes.get(&key), plan.blocked.get(&key)) {
                (Some(to), _) if fixes(Some(to)) => Fix::Refresh {
                    to: Some(to.clone()),
                    command: format!("bun audit fix --cwd {project}"),
                },
                (_, Some(blockers)) => blocked(blockers.clone()),
                // An advisory Bun's audit doesn't report: whether a refresh
                // reaches its fix is unknown.
                _ => hit.fixed_in().map_or(Fix::None, |to| Fix::Upgrade { to }),
            };
            (fix, plan.via(&hit.package, &hit.version))
        } else {
            let fix = hit.fixed_in().map_or(Fix::None, |to| Fix::Upgrade { to });
            (fix, Vec::new())
        };
        audit.findings.push(Finding {
            lockfile: hit.lockfile,
            package: hit.package,
            version: hit.version,
            ids: hit.ids,
            title: hit.title,
            severity: hit.severity,
            via,
            fix,
            accepted: None,
            lapsed: Vec::new(),
        });
    }
    let today = run_ok(root, "date", &["-u", "+%F"])?;
    accept::apply(&entries, today.trim(), &mut audit)?;

    let markdown = render(&audit, pinned_actions);
    print!("{markdown}");
    if let Ok(summary) = env::var("GITHUB_STEP_SUMMARY") {
        fs::write(&summary, &markdown).map_err(|e| format!("write {summary}: {e}"))?;
    }
    if env::var_os("GITHUB_ACTIONS").is_some() {
        annotate(&audit);
    }
    if let Some(path) = report {
        let contents = format!(
            "<!-- dependency-audit: {} {} -->\n{markdown}",
            fingerprint(&audit),
            highest(&audit).unwrap_or("none")
        );
        fs::write(path, contents).map_err(|e| format!("write {}: {e}", path.display()))?;
    }
    if let Some(path) = state {
        fs::write(path, slack::state(&audit).to_string())
            .map_err(|e| format!("write {}: {e}", path.display()))?;
    }
    Ok(!audit.findings.iter().any(Finding::needs_action) && audit.stale.is_empty())
}

fn render(audit: &Audit, pinned_actions: bool) -> String {
    let action: Vec<&Finding> = audit.findings.iter().filter(|f| f.needs_action()).collect();
    let accepted: Vec<&Finding> = audit
        .findings
        .iter()
        .filter(|f| !f.needs_action())
        .collect();
    let mut out = String::from("## Locked packages\n\n");
    let count = action.len() + audit.stale.len();
    let _ = write!(
        out,
        "{}",
        match count {
            0 => "No advisory needs action.".to_owned(),
            1 => "1 advisory needs action.".to_owned(),
            n => format!("{n} advisories need action."),
        }
    );
    if let Some(level) = highest(audit) {
        let _ = write!(out, " The most severe is {level}.");
    }
    out.push_str("\n\n");

    if !action.is_empty() {
        out.push_str(
            "### Needs action\n\n\
             | Advisory | Package | Lockfile | Severity | Via | Fix |\n\
             | --- | --- | --- | --- | --- | --- |\n",
        );
        for finding in &action {
            let _ = writeln!(
                out,
                "| {} | {} | {} | {} | {} | {} |",
                advisory(finding),
                package(finding),
                code(&finding.lockfile),
                finding.severity.as_deref().unwrap_or("unrated"),
                cell(&finding.via.join(", ")),
                cell(&action_text(finding)),
            );
        }
        out.push('\n');
    }

    if !audit.stale.is_empty() {
        let _ = writeln!(
            out,
            "### Acceptances that match no advisory\n\nRemove each of these from `{}`:\n",
            accept::FILE
        );
        for stale in &audit.stale {
            let _ = writeln!(out, "- `{}` ({})", stale.id, stale.package);
        }
        out.push('\n');
    }

    if let Some(prompt) = prompt::prompt(audit, pinned_actions) {
        let _ = writeln!(
            out,
            "<details><summary>Prompt to fix with an agent</summary>\n\n\
             ```text\n{prompt}```\n\n</details>\n"
        );
    }

    if !accepted.is_empty() {
        out.push_str(
            "### Accepted\n\n\
             | Advisory | Package | Lockfile | Via | Fix | Reason |\n\
             | --- | --- | --- | --- | --- | --- |\n",
        );
        for finding in &accepted {
            let _ = writeln!(
                out,
                "| {} | {} | {} | {} | {} | {} |",
                advisory(finding),
                package(finding),
                code(&finding.lockfile),
                cell(&finding.via.join(", ")),
                cell(&fix_text(&finding.fix)),
                cell(finding.accepted.as_deref().unwrap_or_default()),
            );
        }
        out.push('\n');
    }

    if !audit.informational.is_empty() {
        out.push_str(
            "### Informational advisories\n\n\
             These don't fail the audit.\n\n\
             | Advisory | Package | Lockfile | Kind | Title |\n\
             | --- | --- | --- | --- | --- |\n",
        );
        for notice in &audit.informational {
            let _ = writeln!(
                out,
                "| {} | {} {} | {} | {} | {} |",
                rustsec(&notice.id),
                notice.package,
                notice.version,
                code(&notice.lockfile),
                notice.kind,
                literal(&notice.title),
            );
        }
        out.push('\n');
    }
    out
}

/// The highest severity among the advisories that need action.
fn highest(audit: &Audit) -> Option<&'static str> {
    ["critical", "high", "moderate", "low"]
        .into_iter()
        .find(|level| {
            audit
                .findings
                .iter()
                .any(|f| f.needs_action() && f.severity.as_deref() == Some(level))
        })
}

fn fix_text(fix: &Fix) -> String {
    match fix {
        Fix::Refresh {
            to: Some(to),
            command,
        } => format!("Update to {to}: `{command}`."),
        Fix::Refresh { to: None, command } => {
            format!("A lockfile refresh drops the package: `{command}`.")
        }
        Fix::Blocked { to, blockers } if blockers.is_empty() => {
            format!("Fixed in {to}, which a lockfile refresh doesn't reach.")
        }
        Fix::Blocked { to, blockers } => format!(
            "Fixed in {to}, which these ranges keep a refresh from reaching: {}.",
            blockers.join("; ")
        ),
        Fix::Upgrade { to } => format!("The advisory lists a fix in {to}."),
        Fix::None => "No release fixes it.".to_owned(),
    }
}

/// The fix, and for a lapsed acceptance, what changed.
fn action_text(finding: &Finding) -> String {
    let fix = fix_text(&finding.fix);
    match (&finding.accepted, &finding.fix) {
        (Some(_), Fix::Refresh { .. }) => format!("{fix} Then remove the acceptance."),
        (Some(_), _) if !finding.lapsed.is_empty() => format!(
            "{fix} The acceptance lapsed: {}. Fix it, or update the entry.",
            finding.lapsed.join("; ")
        ),
        _ => fix,
    }
}

fn advisory(finding: &Finding) -> String {
    format!(
        "{} {}",
        linked(&finding.ids[0], &finding.url()),
        literal(&finding.title)
    )
}

/// The `id` of a RUSTSEC advisory, linked to its page.
fn rustsec(id: &str) -> String {
    linked(id, &format!("https://rustsec.org/advisories/{id}.html"))
}

/// `id` linked to `url`, or as literal text when it holds anything but
/// letters, digits and `.+_:~-`.
fn linked(id: &str, url: &str) -> String {
    let plain = !id.is_empty()
        && id
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || ".+_:~-".contains(c));
    if plain {
        format!("[{id}]({url})")
    } else {
        literal(id)
    }
}

/// Advisory-database text with every ASCII punctuation character escaped
/// and line breaks folded, so it renders as written and can't add links,
/// images, HTML or table cells.
fn literal(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    for c in text.chars() {
        match c {
            '\n' | '\r' => out.push(' '),
            c if c.is_ascii_punctuation() => {
                out.push('\\');
                out.push(c);
            }
            c => out.push(c),
        }
    }
    out
}

fn package(finding: &Finding) -> String {
    format!("{} {}", finding.package, finding.version)
}

fn code(text: &str) -> String {
    format!("`{text}`")
}

/// `text` with the characters that would break a table cell escaped.
fn cell(text: &str) -> String {
    text.replace('|', "\\|").replace('\n', " ")
}

/// One error annotation per advisory that needs action, so the checks list
/// shows them without opening the log.
fn annotate(audit: &Audit) {
    for finding in audit.findings.iter().filter(|f| f.needs_action()) {
        println!(
            "::error title={} in {} {}::{}",
            escape(&finding.ids[0]),
            escape(&finding.package),
            escape(&finding.version),
            escape(&format!("{}: {}", finding.lockfile, action_text(finding))),
        );
    }
    for stale in &audit.stale {
        println!(
            "::error title=Stale acceptance {}::{} accepts an advisory that no longer applies",
            escape(&stale.id),
            accept::FILE
        );
    }
}

fn escape(text: &str) -> String {
    text.replace('%', "%25")
        .replace('\r', "%0D")
        .replace('\n', "%0A")
        .replace(':', "%3A")
        .replace(',', "%2C")
}

/// A digest of what needs action, so the tracking issue changes only when
/// the findings do.
fn fingerprint(audit: &Audit) -> String {
    let mut keys: Vec<String> = audit
        .findings
        .iter()
        .filter(|f| f.needs_action())
        .map(|f| {
            format!(
                "{} {} {} {} {} {} {}",
                f.lockfile,
                f.package,
                f.version,
                f.ids[0],
                f.severity.as_deref().unwrap_or_default(),
                f.via.join(", "),
                action_text(f)
            )
        })
        .chain(
            audit
                .stale
                .iter()
                .map(|s| format!("{} {}", s.package, s.id)),
        )
        .collect();
    keys.sort();
    let digest = Sha3_256::digest(keys.join("\n").as_bytes());
    digest[..8].iter().map(|b| format!("{b:02x}")).collect()
}

/// A version as a package manager prints it, with a missing minor or patch
/// read as zero.
fn version(text: &str) -> Option<semver::Version> {
    let text = text.trim().trim_start_matches('v');
    semver::Version::parse(text)
        .or_else(|_| semver::Version::parse(&format!("{text}.0")))
        .or_else(|_| semver::Version::parse(&format!("{text}.0.0")))
        .ok()
}

/// The standard output of `program args` in `dir`, and whether it exited
/// with success.
fn output(dir: &Path, program: &str, args: &[&str]) -> Result<(bool, String, String), String> {
    let run = Command::new(program)
        .args(args)
        .current_dir(dir)
        .output()
        .map_err(|e| format!("run {program} {}: {e}", args.join(" ")))?;
    Ok((
        run.status.success(),
        String::from_utf8_lossy(&run.stdout).into_owned(),
        String::from_utf8_lossy(&run.stderr).into_owned(),
    ))
}

/// The standard output of `program args` in `dir`, which must succeed.
fn run_ok(dir: &Path, program: &str, args: &[&str]) -> Result<String, String> {
    match output(dir, program, args)? {
        (true, stdout, _) => Ok(stdout),
        (false, _, stderr) => Err(format!("{program} {} failed:\n{stderr}", args.join(" "))),
    }
}

#[cfg(test)]
mod tests {
    use super::{Finding, Fix, advisory};

    fn finding(id: &str, title: &str) -> Finding {
        Finding {
            lockfile: "Cargo.lock".to_owned(),
            package: "a".to_owned(),
            version: "1.0.0".to_owned(),
            ids: vec![id.to_owned()],
            title: title.to_owned(),
            severity: None,
            via: Vec::new(),
            fix: Fix::None,
            accepted: None,
            lapsed: Vec::new(),
        }
    }

    #[test]
    fn renders_advisory_text_literally() {
        let title = "[Fix](https://example.com) ![x](https://example.com/x.png) <b>a</b> | b\nc";
        assert_eq!(
            advisory(&finding("GHSA-xxxx-xxxx-xxxx", title)),
            "[GHSA-xxxx-xxxx-xxxx](https://github.com/advisories/GHSA-xxxx-xxxx-xxxx) \
             \\[Fix\\]\\(https\\:\\/\\/example\\.com\\) \
             \\!\\[x\\]\\(https\\:\\/\\/example\\.com\\/x\\.png\\) \
             \\<b\\>a\\<\\/b\\> \\| b c"
        );
    }

    #[test]
    fn links_only_plain_ids() {
        let id = "X](https://example.com) [Y";
        let rendered = advisory(&finding(id, "t"));
        assert!(!rendered.contains("](https://example.com)"), "{rendered}");
        assert!(rendered.starts_with("X\\]\\("), "{rendered}");
    }
}
