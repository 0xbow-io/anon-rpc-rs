use std::path::Path;

mod allowlist;
mod banned_text;
mod cfg;
mod comments;
mod coverage;
mod fn_length;
mod lint_set;
mod locks;
mod loop_bounds;
mod owned_code;
mod published;
mod recursion;
mod release_assertions;
mod scope;
mod shipped;
mod tree;

pub(crate) struct Finding {
    pub(crate) check: &'static str,
    pub(crate) path: String,
    pub(crate) line: usize,
    pub(crate) detail: String,
}

pub(crate) fn run(root: &Path) -> Result<bool, String> {
    self_test()?;
    let tree = tree::Tree::read(root)?;
    coverage::check(&tree)?;
    published::check(root)?;
    let mut findings = comments::check(&tree)?;
    findings.extend(loop_bounds::check(&tree));
    findings.extend(fn_length::check(&tree));
    findings.extend(recursion::check(&tree));
    findings.extend(release_assertions::check(&tree));
    findings.extend(lint_set::check(&tree)?);
    let shipped = shipped::files(&tree);
    findings.extend(banned_text::check(&shipped));
    findings.extend(owned_code::check(&shipped)?);
    findings.extend(locks::check(&shipped));
    let rows = allowlist::read(root)?;
    let verdict = allowlist::apply(&tree, &findings, rows);
    report(&verdict);
    Ok(verdict.unlisted.is_empty() && verdict.stale.is_empty())
}

fn self_test() -> Result<(), String> {
    allowlist::self_test()?;
    comments::self_test()?;
    lint_set::self_test()?;
    loop_bounds::self_test()?;
    fn_length::self_test()?;
    recursion::self_test()?;
    release_assertions::self_test()?;
    banned_text::self_test()?;
    owned_code::self_test()?;
    locks::self_test()?;
    coverage::self_test()?;
    published::self_test()
}

fn report(verdict: &allowlist::Verdict<'_>) {
    for (finding, (check, path, hash)) in &verdict.unlisted {
        let kind = if allowlist::typed(check) {
            "\t<os|ffi>: <the boundary that forces it>"
        } else {
            ""
        };
        eprintln!(
            "{check}: {path}:{}: {}\n  allowlist row: {check}\t{path}\t{hash}{kind}",
            finding.line, finding.detail
        );
    }
    for (check, path, hash) in &verdict.stale {
        eprintln!(
            "allowlist-stale: {}: no {check} finding in {path} matches {hash}; remove the row",
            allowlist::PATH
        );
    }
    eprintln!(
        "hygiene: {} finding(s) off the allowlist, {} stale row(s), {} allowlisted",
        verdict.unlisted.len(),
        verdict.stale.len(),
        verdict.listed
    );
}
