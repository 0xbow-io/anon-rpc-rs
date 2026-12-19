use std::{collections::BTreeMap, path::Path};

use super::{Finding, tree::Tree};

pub(crate) const PATH: &str = "xtask/hygiene-allowlist.tsv";

const ROWS_MAX: usize = 20_000;

const FNV_OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
const FNV_PRIME: u64 = 0x0000_0100_0000_01b3;

const HASH_VECTORS: &[(&str, u64)] = &[
    ("", 0xcbf2_9ce4_8422_2325),
    ("a", 0xaf63_dc4c_8601_ec8c),
    ("foobar", 0x8594_4171_f739_67e8),
];

pub(crate) type Row = (String, String, String);

pub(crate) struct Verdict<'a> {
    pub(crate) unlisted: Vec<(&'a Finding, Row)>,
    pub(crate) stale: Vec<Row>,
    pub(crate) listed: usize,
}

pub(crate) fn self_test() -> Result<(), String> {
    for (text, expected) in HASH_VECTORS {
        let found = line_hash(text);
        if found != *expected {
            return Err(format!(
                "allowlist-hash: FNV-1a of {text:?} is {found:#018x}, not {expected:#018x}"
            ));
        }
    }
    Ok(())
}

pub(crate) fn line_hash(text: &str) -> u64 {
    text.trim().bytes().fold(FNV_OFFSET, |hash, byte| {
        (hash ^ u64::from(byte)).wrapping_mul(FNV_PRIME)
    })
}

pub(crate) fn row(tree: &Tree, finding: &Finding) -> Row {
    (
        finding.check.to_owned(),
        finding.path.clone(),
        format!("{:016x}", line_hash(tree.line(&finding.path, finding.line))),
    )
}

pub(crate) fn read(root: &Path) -> Result<BTreeMap<Row, u32>, String> {
    let text = match std::fs::read_to_string(root.join(PATH)) {
        Ok(text) => text,
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => String::new(),
        Err(error) => return Err(format!("read {PATH}: {error}")),
    };
    let mut rows = BTreeMap::new();
    for (index, line) in text
        .lines()
        .enumerate()
        .filter(|(_, line)| !line.is_empty())
    {
        if index == ROWS_MAX {
            return Err(format!("{PATH}: more than {ROWS_MAX} rows"));
        }
        let fields = line.split('\t').collect::<Vec<_>>();
        let [check, path, hash] = fields.as_slice() else {
            return Err(format!(
                "{PATH}:{}: a row is `check<TAB>path<TAB>hash`",
                index + 1
            ));
        };
        if hash.len() != 16 || !hash.bytes().all(|byte| byte.is_ascii_hexdigit()) {
            return Err(format!("{PATH}:{}: the hash is 16 hex digits", index + 1));
        }
        *rows
            .entry(((*check).to_owned(), (*path).to_owned(), (*hash).to_owned()))
            .or_insert(0) += 1;
    }
    Ok(rows)
}

pub(crate) fn apply<'a>(
    tree: &Tree,
    findings: &'a [Finding],
    mut rows: BTreeMap<Row, u32>,
) -> Verdict<'a> {
    let mut unlisted = Vec::new();
    let mut listed = 0;
    for finding in findings {
        let row = row(tree, finding);
        match rows.get_mut(&row) {
            Some(count) if *count > 0 => {
                *count -= 1;
                listed += 1;
            }
            _ => unlisted.push((finding, row)),
        }
    }
    let stale = rows
        .into_iter()
        .flat_map(|(row, count)| std::iter::repeat_n(row, usize::try_from(count).unwrap_or(0)))
        .collect();
    Verdict {
        unlisted,
        stale,
        listed,
    }
}
