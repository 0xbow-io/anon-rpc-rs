use std::collections::{BTreeMap, BTreeSet};

use proc_macro2::TokenTree;

use super::{
    Finding,
    scope::SHIPPED_CRATES,
    shipped::{self, File},
    tree::Source,
};

pub(crate) const CHECK: &str = "lock";

const NAMES: &[&str] = &[
    "Mutex",
    "RwLock",
    "Condvar",
    "ReentrantMutex",
    "FairMutex",
    "SpinMutex",
    "RawMutex",
    "RawRwLock",
];

const DETAIL: &str = "give the state one owner (an actor behind a bounded mailbox, a oneshot, \
                      std atomics, or thread park and unpark); a lock an OS or FFI boundary \
                      forces takes an allowlist row that names the boundary";

const NEGATIVE: &str = r#"
use std::sync::{Arc, Mutex};
use parking_lot::RwLock as Guarded;
static TABLE: Guarded<u8> = Guarded::new(0);
type Shared = spin::Mutex<u8>;
fn read(shared: &Shared) {}
// a Mutex named in a comment
const TEXT: &str = "Condvar";
struct Mutexes;
fn wait() { loom::sync::Condvar::new(); }
use tokio::sync::Mutex as _;

#[cfg(test)]
mod tests {
    use std::sync::Mutex;
}
"#;

const NEGATIVE_OTHER: &str = "fn other(table: &Guarded<u8>) {}\nfn plain(table: &Table) {}\n";

const NEGATIVE_EXPECTED: &[(&str, usize)] = &[
    ("crates/negative/src/lib.rs", 2),
    ("crates/negative/src/lib.rs", 3),
    ("crates/negative/src/lib.rs", 4),
    ("crates/negative/src/lib.rs", 5),
    ("crates/negative/src/lib.rs", 10),
    ("crates/negative/src/lib.rs", 11),
    ("crates/negative/src/other.rs", 1),
];

pub(crate) fn self_test() -> Result<(), String> {
    let sources = [
        ("crates/negative/src/lib.rs", NEGATIVE),
        ("crates/negative/src/other.rs", NEGATIVE_OTHER),
    ]
    .map(|(path, text)| Source {
        path: path.to_owned(),
        text: text.to_owned(),
        test: false,
        generated: false,
    });
    let mut files = Vec::new();
    for source in &sources {
        files.push(shipped::parse(source)?.0);
    }
    let found = scan(&files, &["crates/negative"]);
    let found = found
        .iter()
        .map(|(path, line)| (*path, *line))
        .collect::<Vec<_>>();
    if found != NEGATIVE_EXPECTED {
        return Err(format!(
            "{CHECK}-scan-negative: the scan found {found:?} in its negative case, not \
             {NEGATIVE_EXPECTED:?}"
        ));
    }
    Ok(())
}

pub(crate) fn check(files: &[File<'_>]) -> Vec<Finding> {
    scan(files, SHIPPED_CRATES)
        .into_iter()
        .map(|(path, line)| Finding {
            check: CHECK,
            path: path.to_owned(),
            line,
            detail: DETAIL.to_owned(),
        })
        .collect()
}

fn scan<'a>(files: &'a [File<'_>], crates: &[&str]) -> Vec<(&'a str, usize)> {
    let owner = |path: &str| {
        crates
            .iter()
            .find(|directory| path.starts_with(&format!("{directory}/src/")))
            .copied()
    };
    let mut renames = BTreeMap::<&str, BTreeSet<String>>::new();
    for file in files {
        if let Some(directory) = owner(file.path) {
            renames
                .entry(directory)
                .or_default()
                .extend(file_renames(file));
        }
    }
    let empty = BTreeSet::new();
    let mut found = Vec::new();
    for file in files {
        let aliases = owner(file.path)
            .and_then(|directory| renames.get(directory))
            .unwrap_or(&empty);
        let mut lines = BTreeSet::new();
        for run in shipped::runs(file.tokens.clone()) {
            for token in run {
                if let TokenTree::Ident(ident) = token {
                    let name = ident.to_string();
                    if NAMES.contains(&name.as_str()) || aliases.contains(&name) {
                        lines.insert(ident.span().start().line);
                    }
                }
            }
        }
        found.extend(
            lines
                .into_iter()
                .filter(|&line| file.ships(line))
                .map(|line| (file.path, line)),
        );
    }
    found
}

fn file_renames(file: &File<'_>) -> Vec<String> {
    let mut renamed = Vec::new();
    for run in shipped::runs(file.tokens.clone()) {
        for window in run.windows(3) {
            let [
                TokenTree::Ident(name),
                TokenTree::Ident(keyword),
                TokenTree::Ident(alias),
            ] = window
            else {
                continue;
            };
            if keyword == "as"
                && alias != "_"
                && NAMES.contains(&name.to_string().as_str())
                && file.ships(name.span().start().line)
            {
                renamed.push(alias.to_string());
            }
        }
    }
    renamed
}
