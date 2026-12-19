use super::{
    Finding,
    shipped::{self, File},
    tree::Source,
};

const CHECK: &str = "banned-text";

struct Ban {
    texts: &'static [&'static str],
    reason: &'static str,
}

const BANS: &[Ban] = &[Ban {
    texts: &["#[allow(", "#![allow("],
    reason: "suppress a lint only with `#[expect(<lint>, reason = \"...\")]` on the narrowest item",
}];

const NEGATIVE: &str = r#"
#![allow(clippy::pedantic)]
fn shipped() {}

#[allow(dead_code)]
fn unused() {}

#[expect(dead_code, reason = "a host calls it")]
fn exported() {}

#[cfg(test)]
mod tests {
    #[allow(clippy::unwrap_used)]
    fn tested() {}
}
"#;

const NEGATIVE_EXPECTED: &[usize] = &[2, 5];

pub(crate) fn self_test() -> Result<(), String> {
    let negative = Source {
        path: "negative.rs".to_owned(),
        text: NEGATIVE.to_owned(),
        test: false,
        generated: false,
    };
    let (file, _) = shipped::parse(&negative)?;
    let found = matches(&file)
        .into_iter()
        .map(|(line, _)| line)
        .collect::<Vec<_>>();
    if found != NEGATIVE_EXPECTED {
        return Err(format!(
            "{CHECK}-negative: the scan found lines {found:?} in its negative case, not \
             {NEGATIVE_EXPECTED:?}"
        ));
    }
    Ok(())
}

pub(crate) fn check(files: &[File<'_>]) -> Vec<Finding> {
    files
        .iter()
        .flat_map(|file| {
            matches(file).into_iter().map(|(line, ban)| Finding {
                check: CHECK,
                path: file.path.to_owned(),
                line,
                detail: ban.reason.to_owned(),
            })
        })
        .collect()
}

fn matches(file: &File<'_>) -> Vec<(usize, &'static Ban)> {
    let mut found = Vec::new();
    for (index, text) in file.text.lines().enumerate() {
        let line = index + 1;
        if !file.ships(line) {
            continue;
        }
        if let Some(ban) = BANS
            .iter()
            .find(|ban| ban.texts.iter().any(|banned| text.contains(banned)))
        {
            found.push((line, ban));
        }
    }
    found
}
