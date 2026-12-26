use std::{collections::BTreeMap, path::Path};

use super::{Finding, locks, tree::Tree};

pub(crate) const PATH: &str = "xtask/hygiene-allowlist.tsv";

const ROWS_MAX: usize = 20_000;

const FNV_OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
const FNV_PRIME: u64 = 0x0000_0100_0000_01b3;

const HASH_VECTORS: &[(&str, u64)] = &[
    ("", 0xcbf2_9ce4_8422_2325),
    ("a", 0xaf63_dc4c_8601_ec8c),
    ("foobar", 0x8594_4171_f739_67e8),
];

const BOUNDARY_NAME_MIN: usize = 16;

const TYPED_CHECKS: &[&str] = &[locks::CHECK];

const BOUNDARY_VECTORS: &[(&str, bool)] = &[
    (
        "ffi: the C ABI handle table that host threads pass handles back to",
        true,
    ),
    (
        "os: a signal handler that runs on a thread the kernel picks",
        true,
    ),
    ("ffi: the FFI", false),
    ("ffi:", false),
    ("boundary: a reason that names no kind of boundary", false),
    ("the C ABI handle table, with no kind", false),
];

pub(crate) type Row = (String, String, String);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Boundary {
    Os,
    Ffi,
}

pub(crate) fn boundary(field: &str) -> Result<(Boundary, &str), String> {
    let (kind, name) = field
        .split_once(':')
        .ok_or_else(|| format!("`{field}` is `os: <boundary>` or `ffi: <boundary>`"))?;
    let name = name.trim();
    if name.len() < BOUNDARY_NAME_MIN {
        return Err(format!(
            "`{field}` names no boundary; say which OS or FFI boundary forces the lock"
        ));
    }
    match kind.trim() {
        "os" => Ok((Boundary::Os, name)),
        "ffi" => Ok((Boundary::Ffi, name)),
        other => Err(format!(
            "`{other}` is not a boundary kind; use `os` or `ffi`"
        )),
    }
}

pub(crate) fn typed(check: &str) -> bool {
    TYPED_CHECKS.contains(&check)
}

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
    for (field, accepted) in BOUNDARY_VECTORS {
        if boundary(field).is_ok() != *accepted {
            return Err(format!(
                "allowlist-boundary: `{field}` should be {}",
                if *accepted { "accepted" } else { "refused" }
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
        let (check, path, hash) = match fields.as_slice() {
            [check, path, hash] if !typed(check) => (check, path, hash),
            [check, path, hash, kind] if typed(check) => {
                boundary(kind).map_err(|error| format!("{PATH}:{}: {error}", index + 1))?;
                (check, path, hash)
            }
            _ => {
                return Err(format!(
                    "{PATH}:{}: a row is `check<TAB>path<TAB>hash`; a {} row adds \
                     `<TAB>os: <boundary>` or `<TAB>ffi: <boundary>`",
                    index + 1,
                    TYPED_CHECKS.join(" or ")
                ));
            }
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
