use proc_macro2::{Delimiter, TokenTree};

use super::{
    Finding,
    shipped::{self, File},
    tree::Source,
};

const CHECK: &str = "owned-code";

struct Home {
    what: &'static str,
    owners: &'static [&'static str],
}

const SECP256K1: usize = 0;
const P256: usize = 1;
const P384: usize = 2;
const BASE64: usize = 3;
const CHOICE: usize = 4;
const BARRIER: usize = 5;
const VOLATILE: usize = 6;

const HOMES: &[Home] = &[
    Home {
        what: "secp256k1 constant (call ecc-k256)",
        owners: &["libs/ecc/crates/k256/"],
    },
    Home {
        what: "P-256 constant (call ecc-p256)",
        owners: &["libs/ecc/crates/p256/"],
    },
    Home {
        what: "P-384 constant (call ecc-p384)",
        owners: &["libs/ecc/crates/p384/"],
    },
    Home {
        what: "base64 alphabet (encode and decode with ct-base64)",
        owners: &["libs/ct/crates/base64/"],
    },
    Home {
        what: "`Choice` type (use ct-choice's)",
        owners: &["libs/ct/crates/choice/"],
    },
    Home {
        what: "assembly barrier (use ct-choice's `hide` or ct-wipe's `barrier`)",
        owners: &["libs/ct/crates/choice/", "libs/ct/crates/wipe/"],
    },
    Home {
        what: "volatile write (wipe with ct-wipe)",
        owners: &["libs/ct/crates/wipe/"],
    },
];

const WORDS: &[(u128, usize)] = &[
    (0xffff_fffe_ffff_fc2f, SECP256K1),
    (0xf_fffe_ffff_fc2f, SECP256K1),
    (0x1_0000_03d1, SECP256K1),
    (0xbfd2_5e8c_d036_4141, SECP256K1),
    (0xbaae_dce6_af48_a03b, SECP256K1),
    (0xdfe9_2f46_681b_20a0, SECP256K1),
    (0xf3b9_cac2_fc63_2551, P256),
    (0xbce6_faad_a717_9e84, P256),
    (0xecec_196a_ccc5_2973, P384),
    (0x581a_0db2_48b0_a77a, P384),
    (0xc763_4d81_f437_2ddf, P384),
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

const NEGATIVE_EXPECTED: &[(usize, usize)] = &[
    (2, SECP256K1),
    (3, P256),
    (5, BASE64),
    (6, CHOICE),
    (10, BARRIER),
    (15, VOLATILE),
    (16, VOLATILE),
];

pub(crate) fn self_test() -> Result<(), String> {
    let negative = Source {
        path: "negative.rs".to_owned(),
        text: NEGATIVE.to_owned(),
        test: false,
        generated: false,
    };
    let (file, _) = shipped::parse(&negative)?;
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
        let owns = |home: usize| {
            HOMES[home]
                .owners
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
                    detail: format!("a copy of code with one home: {}", HOMES[home].what),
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
            HOMES[*home].owners[0]
        ));
    }
    Ok(findings)
}

struct Found {
    lines: Vec<(usize, usize)>,
    words: Vec<(u128, usize)>,
}

fn copies(file: &File<'_>) -> Found {
    let mut lines = Vec::new();
    let mut words = Vec::new();
    for tokens in shipped::runs(file.tokens.clone()) {
        for (index, token) in tokens.iter().enumerate() {
            match token {
                TokenTree::Literal(literal) => {
                    let text = literal.to_string();
                    if let Some(&(word, home)) = int_value(&text)
                        .and_then(|value| WORDS.iter().find(|(word, _)| *word == value))
                    {
                        if file.ships(literal.span().start().line) {
                            words.push((word, home));
                        }
                        lines.push((literal.span().start().line, home));
                    } else if text.contains(BASE64_LETTERS) {
                        lines.push((literal.span().start().line, BASE64));
                    }
                }
                TokenTree::Ident(ident) => {
                    let next = tokens.get(index + 1);
                    let home = if ident == "struct"
                        && matches!(next, Some(TokenTree::Ident(name)) if name == "Choice")
                        && matches!(tokens.get(index + 2), Some(TokenTree::Group(fields))
                            if fields.delimiter() == Delimiter::Parenthesis)
                    {
                        Some(CHOICE)
                    } else if ident == "asm" && is_barrier(&tokens[index + 1..]) {
                        Some(BARRIER)
                    } else if ident == "write_volatile"
                        || (ident == "black_box"
                            && matches!(next, Some(TokenTree::Group(arguments))
                                if takes_mut(arguments)))
                    {
                        Some(VOLATILE)
                    } else {
                        None
                    };
                    if let Some(home) = home {
                        lines.push((ident.span().start().line, home));
                    }
                }
                _ => {}
            }
        }
    }
    lines.retain(|&(line, _)| file.ships(line));
    lines.sort_unstable();
    lines.dedup();
    Found { lines, words }
}

fn int_value(text: &str) -> Option<u128> {
    syn::parse_str::<syn::LitInt>(text)
        .ok()?
        .base10_parse::<u128>()
        .ok()
}

fn is_barrier(tokens: &[TokenTree]) -> bool {
    let [TokenTree::Punct(bang), TokenTree::Group(arguments), ..] = tokens else {
        return false;
    };
    if bang.as_char() != '!' || arguments.delimiter() != Delimiter::Parenthesis {
        return false;
    }
    let templates = arguments
        .stream()
        .into_iter()
        .map_while(|token| match token {
            TokenTree::Literal(literal) => Some(Some(literal.to_string())),
            TokenTree::Punct(comma) if comma.as_char() == ',' => Some(None),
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

fn takes_mut(arguments: &proc_macro2::Group) -> bool {
    let mut tokens = arguments.stream().into_iter();
    matches!(
        (tokens.next(), tokens.next()),
        (Some(TokenTree::Punct(and)), Some(TokenTree::Ident(mutable)))
            if and.as_char() == '&' && mutable == "mut"
    )
}
