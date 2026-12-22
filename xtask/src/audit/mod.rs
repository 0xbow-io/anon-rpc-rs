mod accept;
mod bun;
mod cargo;
mod osv;
mod prompt;
mod registry;
mod slack;

use std::{
    collections::{BTreeMap, btree_map::Entry},
    env,
    fmt::Write as _,
    fs,
    path::Path,
    process::Command,
};

use keccak_kmac::sha3_256;

pub use slack::message;

pub struct Finding {
    pub lockfile: String,
    pub package: String,
    pub version: String,
    pub id: String,
    pub aliases: Vec<String>,
    pub title: String,
    pub severity: Option<String>,
    pub via: Vec<String>,
    pub fix: Fix,
    pub accepted: Option<String>,
    pub lapsed: Vec<String>,
}

pub enum Fix {
    Refresh { to: Option<String>, command: String },
    Blocked { to: String, blockers: Vec<String> },
    Upgrade { to: String },
    None,
}

pub struct Informational {
    pub lockfile: String,
    pub package: String,
    pub version: String,
    pub id: String,
    pub kind: String,
    pub title: String,
}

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
        let id = &self.id;
        if id.starts_with("RUSTSEC-") {
            format!("https://rustsec.org/advisories/{id}.html")
        } else if id.starts_with("GHSA-") {
            format!("https://github.com/advisories/{id}")
        } else {
            format!("https://osv.dev/vulnerability/{id}")
        }
    }
}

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
                id: hit.id.clone(),
                lockfile: hit.lockfile,
                package: hit.package,
                version: hit.version,
                title: hit.title,
                kind,
            });
            continue;
        }
        let (fix, via) = remedy(root, &hit, &mut projects)?;
        audit.findings.push(Finding {
            lockfile: hit.lockfile,
            package: hit.package,
            version: hit.version,
            id: hit.id,
            aliases: hit.aliases,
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

fn remedy(
    root: &Path,
    hit: &osv::Hit,
    projects: &mut BTreeMap<String, bun::Project>,
) -> Result<(Fix, Vec<String>), String> {
    let fixes =
        |to: Option<&str>| to.is_none_or(|to| version(to).is_some_and(|v| !hit.affects(&v)));
    let blocked = |blockers| {
        hit.fixed_in()
            .map_or(Fix::None, |to| Fix::Blocked { to, blockers })
    };
    if osv::is_cargo(&hit.lockfile) {
        let workspace = root.join(Path::new(&hit.lockfile).parent().unwrap_or(Path::new("")));
        let fix = match cargo::refresh(&workspace, &hit.package, &hit.version)? {
            Some(cargo::Refreshed { to }) if fixes(to.as_deref()) => Fix::Refresh {
                to,
                command: format!("cargo update -p {}@{}", hit.package, hit.version),
            },
            _ => blocked(Vec::new()),
        };
        let spec = format!("{}@{}", hit.package, hit.version);
        return Ok((fix, cargo::reached_from(&workspace, &spec)?));
    }
    let Some(project) = hit.lockfile.strip_suffix("/bun.lock") else {
        let fix = hit.fixed_in().map_or(Fix::None, |to| Fix::Upgrade { to });
        return Ok((fix, Vec::new()));
    };
    let plan = match projects.entry(project.to_owned()) {
        Entry::Occupied(plan) => plan.into_mut(),
        Entry::Vacant(slot) => slot.insert(bun::project(root, project)?),
    };
    let key = (hit.package.clone(), hit.version.clone());
    let fix = match (plan.fixes.get(&key), plan.blocked.get(&key)) {
        (Some(to), _) if fixes(Some(to)) => Fix::Refresh {
            to: Some(to.clone()),
            command: format!("bun audit fix --cwd {project}"),
        },
        (_, Some(blockers)) => blocked(blockers.clone()),
        _ => hit.fixed_in().map_or(Fix::None, |to| Fix::Upgrade { to }),
    };
    Ok((fix, plan.via(&hit.package, &hit.version)))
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

    needs_action(&mut out, &action);
    stale_acceptances(&mut out, audit);
    if let Some(prompt) = prompt::prompt(audit, pinned_actions) {
        let _ = writeln!(
            out,
            "<details><summary>Prompt to fix with an agent</summary>\n\n\
             ```text\n{prompt}```\n\n</details>\n"
        );
    }

    accepted_table(&mut out, &accepted);
    informational(&mut out, audit);
    out
}

fn needs_action(out: &mut String, action: &[&Finding]) {
    if !action.is_empty() {
        out.push_str(
            "### Needs action\n\n\
             | Advisory | Package | Lockfile | Severity | Via | Fix |\n\
             | --- | --- | --- | --- | --- | --- |\n",
        );
        for finding in action {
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
}

fn stale_acceptances(out: &mut String, audit: &Audit) {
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
}

fn accepted_table(out: &mut String, accepted: &[&Finding]) {
    if !accepted.is_empty() {
        out.push_str(
            "### Accepted\n\n\
             | Advisory | Package | Lockfile | Via | Fix | Reason |\n\
             | --- | --- | --- | --- | --- | --- |\n",
        );
        for finding in accepted {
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
}

fn informational(out: &mut String, audit: &Audit) {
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
}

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
        linked(&finding.id, &finding.url()),
        literal(&finding.title)
    )
}

fn rustsec(id: &str) -> String {
    linked(id, &format!("https://rustsec.org/advisories/{id}.html"))
}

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

fn cell(text: &str) -> String {
    text.replace('|', "\\|").replace('\n', " ")
}

fn annotate(audit: &Audit) {
    for finding in audit.findings.iter().filter(|f| f.needs_action()) {
        println!(
            "::error title={} in {} {}::{}",
            escape(&finding.id),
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
                f.id,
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
    let digest = sha3_256(keys.join("\n").as_bytes());
    digest.iter().take(8).fold(String::new(), |mut out, b| {
        let _ = write!(out, "{b:02x}");
        out
    })
}

fn version(text: &str) -> Option<semver::Version> {
    let text = text.trim().trim_start_matches('v');
    semver::Version::parse(text)
        .or_else(|_| semver::Version::parse(&format!("{text}.0")))
        .or_else(|_| semver::Version::parse(&format!("{text}.0.0")))
        .ok()
}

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

fn run_ok(dir: &Path, program: &str, args: &[&str]) -> Result<String, String> {
    match output(dir, program, args)? {
        (true, stdout, _) => Ok(stdout),
        (false, _, stderr) => Err(format!("{program} {} failed:\n{stderr}", args.join(" "))),
    }
}

#[cfg(test)]
mod vectors;

#[cfg(test)]
mod tests {
    use super::{
        Audit, Stale, advisory, fingerprint, vectors::cases, vectors::finding, vectors::text,
    };

    #[test]
    fn advisories() {
        for case in cases("advisory") {
            let name = case["name"].as_str().unwrap();
            assert_eq!(advisory(&finding(case)), text(&case["rendered"]), "{name}");
        }
    }

    #[test]
    fn fingerprints() {
        for case in cases("fingerprint") {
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
            assert_eq!(fingerprint(&audit), text(&case["fingerprint"]), "{name}");
        }
    }
}
