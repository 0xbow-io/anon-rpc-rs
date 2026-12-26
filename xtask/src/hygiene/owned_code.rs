use crate::rust::{Delim, Kind, Syntax, Tree, int_digits};

use super::{
    Finding,
    shipped::{self, File},
    tree::Source,
};

const CHECK: &str = "owned-code";

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Home {
    Secp256k1,
    P256,
    P384,
    Base64,
    Choice,
    Barrier,
    Volatile,
}

impl Home {
    fn what(self) -> &'static str {
        match self {
            Self::Secp256k1 => "secp256k1 constant (call ecc-k256)",
            Self::P256 => "P-256 constant (call ecc-p256)",
            Self::P384 => "P-384 constant (call ecc-p384)",
            Self::Base64 => "base64 alphabet (encode and decode with ct-base64)",
            Self::Choice => "`Choice` type (use ct-choice's)",
            Self::Barrier => "assembly barrier (use ct-choice's `hide` or ct-wipe's `barrier`)",
            Self::Volatile => "volatile write (wipe with ct-wipe)",
        }
    }

    fn owners(self) -> &'static [&'static str] {
        match self {
            Self::Secp256k1 => &["libs/ecc/crates/k256/"],
            Self::P256 => &["libs/ecc/crates/p256/"],
            Self::P384 => &["libs/ecc/crates/p384/"],
            Self::Base64 => &["libs/ct/crates/base64/"],
            Self::Choice => &["libs/ct/crates/choice/"],
            Self::Barrier => &["libs/ct/crates/choice/", "libs/ct/crates/wipe/"],
            Self::Volatile => &["libs/ct/crates/wipe/"],
        }
    }
}

const WORDS: &[(u128, Home)] = &[
    (0xffff_fffe_ffff_fc2f, Home::Secp256k1),
    (0xf_fffe_ffff_fc2f, Home::Secp256k1),
    (0x1_0000_03d1, Home::Secp256k1),
    (0xbfd2_5e8c_d036_4141, Home::Secp256k1),
    (0xbaae_dce6_af48_a03b, Home::Secp256k1),
    (0xdfe9_2f46_681b_20a0, Home::Secp256k1),
    (0xf3b9_cac2_fc63_2551, Home::P256),
    (0xbce6_faad_a717_9e84, Home::P256),
    (0xecec_196a_ccc5_2973, Home::P384),
    (0x581a_0db2_48b0_a77a, Home::P384),
    (0xc763_4d81_f437_2ddf, Home::P384),
];

const BASE64_LETTERS: &str = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz";

const NEGATIVE: &str = r#"
const N: [u64; 2] = [0xbfd2_5e8c_d036_4141, 0xBAAEDCE6AF48A03B];
const ORDER: u64 = 0xf3b9cac2fc632551u64;
const FINE: u64 = 0xffff_ffff_0000_0001;
const TABLE: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
pub struct Choice(u64);
pub struct Choices(u64);
struct Choice { notes: usize }
fn hide(mut value: u64) -> u64 {
    unsafe { core::arch::asm!("/* {0} */", inout(reg) value, options(pure, nomem)) };
    unsafe { core::arch::asm!("msr DIT, #1", options(nostack)) };
    value
}
fn wipe(word: &mut u64) {
    unsafe { core::ptr::write_volatile(word, 0) };
    core::hint::black_box(&mut *word);
    core::hint::black_box(&*word);
}

#[cfg(test)]
mod tests { const P: u64 = 0xecec_196a_ccc5_2973; }
"#;

const NEGATIVE_EXPECTED: &[(usize, Home)] = &[
    (2, Home::Secp256k1),
    (3, Home::P256),
    (5, Home::Base64),
    (6, Home::Choice),
    (10, Home::Barrier),
    (15, Home::Volatile),
    (16, Home::Volatile),
];

pub(crate) fn self_test() -> Result<(), String> {
    let negative = Source::new("negative.rs".to_owned(), NEGATIVE.to_owned(), false, false)?;
    let (file, _) = shipped::parse(&negative);
    let found = copies(&file).lines;
    if found != NEGATIVE_EXPECTED {
        return Err(format!(
            "{CHECK}-scan-negative: the scan found {found:?} in its negative case, not \
             {NEGATIVE_EXPECTED:?}"
        ));
    }
    Ok(())
}

pub(crate) fn check(files: &[File<'_>]) -> Result<Vec<Finding>, String> {
    let mut findings = Vec::new();
    let mut owned_words = Vec::new();
    for file in files {
        let Found { lines, words } = copies(file);
        let owns = |home: Home| {
            home.owners()
                .iter()
                .any(|owner| file.path.starts_with(owner))
        };
        owned_words.extend(words.into_iter().filter(|&(_, home)| owns(home)));
        findings.extend(
            lines
                .into_iter()
                .filter(|&(_, home)| !owns(home))
                .map(|(line, home)| Finding {
                    check: CHECK,
                    path: file.path.to_owned(),
                    line,
                    detail: format!("a copy of code with one home: {}", home.what()),
                }),
        );
    }
    if let Some((word, home)) = WORDS
        .iter()
        .find(|(word, _)| !owned_words.iter().any(|(owned, _)| owned == word))
    {
        return Err(format!(
            "{CHECK}-word-unowned: {} holds no {word:#x}; the scan's word is wrong or the \
             constant moved",
            home.owners().join(" or ")
        ));
    }
    Ok(findings)
}

struct Found {
    lines: Vec<(usize, Home)>,
    words: Vec<(u128, Home)>,
}

fn copies(file: &File<'_>) -> Found {
    let syntax = file.syntax;
    let mut lines = Vec::new();
    let mut words = Vec::new();
    for tokens in shipped::runs(syntax) {
        for (index, token) in tokens.iter().enumerate() {
            match *token {
                Tree::Literal(literal) => {
                    let text = syntax.text(literal);
                    let line = syntax.line(literal);
                    if let Some(&(word, home)) = int_value(text)
                        .and_then(|value| WORDS.iter().find(|(word, _)| *word == value))
                    {
                        if file.ships(line) {
                            words.push((word, home));
                        }
                        lines.push((line, home));
                    } else if text.contains(BASE64_LETTERS) {
                        lines.push((line, Home::Base64));
                    }
                }
                Tree::Ident(ident) => {
                    if let Some(home) = ident_home(syntax, &tokens, index, ident) {
                        lines.push((syntax.line(ident), home));
                    }
                }
                Tree::Punct(..) | Tree::Group(_) | Tree::Doc(_) => {}
            }
        }
    }
    lines.retain(|&(line, _)| file.ships(line));
    lines.sort_unstable();
    lines.dedup();
    Found { lines, words }
}

fn ident_home(syntax: Syntax<'_>, tokens: &[Tree], index: usize, ident: usize) -> Option<Home> {
    let name = syntax.name(ident);
    let next = tokens.get(index + 1).copied();
    let paren = |tree: Option<Tree>| matches!(tree, Some(Tree::Group(open)) if syntax.kind(open) == Some(Kind::Open(Delim::Paren)));
    if name == "struct"
        && matches!(next, Some(Tree::Ident(next)) if syntax.name(next) == "Choice")
        && paren(tokens.get(index + 2).copied())
    {
        return Some(Home::Choice);
    }
    if name == "asm" && is_barrier(syntax, tokens.get(index + 1..).unwrap_or_default()) {
        return Some(Home::Barrier);
    }
    let volatile = name == "write_volatile"
        || name == "black_box"
            && matches!(next, Some(Tree::Group(open)) if paren(next) && takes_mut(syntax, open));
    volatile.then_some(Home::Volatile)
}

fn int_value(text: &str) -> Option<u128> {
    int_digits(text)
        .filter(|(_, suffix)| !matches!(*suffix, "f32" | "f64"))
        .map(|(value, _)| value)
}

fn is_barrier(syntax: Syntax<'_>, tokens: &[Tree]) -> bool {
    let [Tree::Punct(_, b'!'), Tree::Group(arguments), ..] = *tokens else {
        return false;
    };
    if syntax.kind(arguments) != Some(Kind::Open(Delim::Paren)) {
        return false;
    }
    let templates = syntax
        .stream(syntax.group(arguments))
        .into_iter()
        .map_while(|token| match token {
            Tree::Literal(literal) => Some(Some(syntax.text(literal))),
            Tree::Punct(_, b',') => Some(None),
            _ => None,
        })
        .flatten()
        .collect::<Vec<_>>();
    !templates.is_empty() && templates.iter().all(|template| only_comments(template))
}

fn only_comments(template: &str) -> bool {
    let Some(mut rest) = template
        .strip_prefix('"')
        .and_then(|text| text.strip_suffix('"'))
    else {
        return false;
    };
    // Bound: each pass removes a comment or returns.
    loop {
        rest = rest.trim_start();
        if rest.is_empty() {
            return true;
        }
        let Some(comment) = rest.strip_prefix("/*") else {
            return false;
        };
        let Some(end) = comment.find("*/") else {
            return false;
        };
        rest = &comment[end + 2..];
    }
}

fn takes_mut(syntax: Syntax<'_>, arguments: usize) -> bool {
    let tokens = syntax.stream(syntax.group(arguments));
    matches!(
        tokens.as_slice(),
        [Tree::Punct(_, b'&'), Tree::Ident(mutable), ..] if syntax.name(*mutable) == "mut"
    )
}
