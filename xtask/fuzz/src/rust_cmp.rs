use crate::{Rng, ours, rust, theirs};

#[derive(Default, PartialEq, Eq, Debug)]
pub struct Facts {
    pub tokens: Vec<String>,
    pub items: Vec<String>,
    pub nodes: Vec<String>,
    pub file_attrs: Vec<String>,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Outcome {
    BothRefuse,
    Equal,
    OursRefusesOnly(String),
    TheirsRefusesOnly(String),
    Differ(String),
}

fn first_difference(name: &str, theirs: &[String], ours: &[String]) -> Option<String> {
    if theirs == ours {
        return None;
    }
    let index = theirs
        .iter()
        .zip(ours)
        .position(|(left, right)| left != right)
        .unwrap_or(theirs.len().min(ours.len()));
    Some(format!(
        "{name} differ at {index} of {} and {}:\n  syn:  {:?}\n  ours: {:?}",
        theirs.len(),
        ours.len(),
        theirs.get(index),
        ours.get(index)
    ))
}

fn theirs(text: &str) -> Result<Facts, String> {
    let content = theirs::strip(text);
    let stream = content
        .parse::<proc_macro2::TokenStream>()
        .map_err(|error| error.to_string())?;
    let file = syn::parse_file(text).map_err(|error| error.to_string())?;
    let mut facts = theirs::facts(&file);
    facts.tokens = theirs::tokens(stream);
    Ok(facts)
}

const SYN_STACK_BYTES: usize = 1 << 30;

fn theirs_on_large_stack(text: &str) -> Result<Facts, String> {
    let owned = text.to_owned();
    let worker = std::thread::Builder::new()
        .stack_size(SYN_STACK_BYTES)
        .spawn(move || theirs(&owned))
        .map_err(|error| error.to_string())?;
    worker
        .join()
        .unwrap_or_else(|_| Err("syn panicked".to_owned()))
}

pub fn compare(text: &str) -> Outcome {
    let theirs = theirs_on_large_stack(text);
    let ours = rust::parse(text);
    match (theirs, ours) {
        (Err(_), Err(_)) => Outcome::BothRefuse,
        (Ok(_), Err(error)) => Outcome::OursRefusesOnly(error.to_string()),
        (Err(error), Ok(_)) => Outcome::TheirsRefusesOnly(error),
        (Ok(theirs), Ok(parsed)) => {
            let mut facts = ours::facts(text, &parsed);
            facts.tokens = ours::tokens(text, &parsed);
            let (theirs, facts) = if cfg!(fuzzing) {
                (without_positions(theirs), without_positions(facts))
            } else {
                (theirs, facts)
            };
            let differences = [
                first_difference("tokens", &theirs.tokens, &facts.tokens),
                first_difference("file attributes", &theirs.file_attrs, &facts.file_attrs),
                first_difference("items", &theirs.items, &facts.items),
                first_difference("nodes", &sorted(theirs.nodes), &sorted(facts.nodes)),
            ];
            match differences.into_iter().flatten().next() {
                None => Outcome::Equal,
                Some(difference) => Outcome::Differ(difference),
            }
        }
    }
}

fn strip_positions(fact: &str) -> String {
    let mut out = String::with_capacity(fact.len());
    let bytes = fact.as_bytes();
    let mut index = 0;
    // Bound: each pass consumes at least one byte of the fact.
    while index < bytes.len() {
        let digits = bytes[index..]
            .iter()
            .take_while(|byte| byte.is_ascii_digit())
            .count();
        let after = index + digits;
        let column = bytes.get(after + 1..).map_or(0, |rest| {
            rest.iter().take_while(|byte| byte.is_ascii_digit()).count()
        });
        if digits > 0 && bytes.get(after) == Some(&b':') && column > 0 {
            out.push('_');
            index = after + 1 + column;
        } else if let Some(character) = fact.get(index..).and_then(|rest| rest.chars().next()) {
            out.push(character);
            index += character.len_utf8();
        } else {
            index += 1;
        }
    }
    out
}

fn without_positions(facts: Facts) -> Facts {
    let strip = |list: Vec<String>| list.iter().map(|fact| strip_positions(fact)).collect();
    Facts {
        tokens: Vec::new(),
        items: strip(facts.items),
        nodes: strip(facts.nodes),
        file_attrs: strip(facts.file_attrs),
    }
}

fn sorted(mut list: Vec<String>) -> Vec<String> {
    list.sort();
    list
}

const PIECES: &[&str] = &[
    "(",
    ")",
    "[",
    "]",
    "{",
    "}",
    "<",
    ">",
    ";",
    ",",
    ".",
    "..",
    "..=",
    "...",
    "::",
    ":",
    "=",
    "==",
    "=>",
    "->",
    "<-",
    "|",
    "||",
    "&",
    "&&",
    "*",
    "!",
    "?",
    "-",
    "+",
    "/",
    "%",
    "^",
    "@",
    "#",
    "#!",
    "$",
    "'",
    "'a",
    "'a'",
    "'\\''",
    "\"",
    "\"\\\"\"",
    "r\"",
    "r#\"",
    "\"#",
    "r#",
    "b'",
    "b\"",
    "br\"",
    "c\"",
    "cr\"",
    "/*",
    "*/",
    "/**",
    "/*!",
    "//",
    "///",
    "//!",
    "\n",
    " ",
    "\r\n",
    "\t",
    "0",
    "1",
    "1.",
    "1.0",
    "1e3",
    "0x",
    "0b1",
    "1u8",
    "1f32",
    "1.0.1",
    "0.0",
    "_",
    "a",
    "self",
    "Self",
    "super",
    "crate",
    "fn",
    "let",
    "else",
    "if",
    "match",
    "loop",
    "while",
    "for",
    "in",
    "as",
    "impl",
    "dyn",
    "where",
    "async",
    "await",
    ".await",
    "move",
    "unsafe",
    "const",
    "static",
    "mut",
    "ref",
    "box",
    "return",
    "break",
    "continue",
    "yield",
    "pub",
    "pub(crate)",
    "extern",
    "\"C\"",
    "mod",
    "use",
    "trait",
    "struct",
    "enum",
    "union",
    "type",
    "macro_rules!",
    "#[a]",
    "#![a]",
    "#[cfg(test)]",
    "x!()",
    "x![]",
    "x!{}",
    "é",
    "ß",
    "\u{feff}",
    "try",
    "default",
    "auto",
    "safe",
    "raw",
    "gen",
    "do",
    "become",
    ".0",
    ".0.1",
    "|x|",
    "&mut",
    "&raw const",
    "<T as U>::",
    "::<>",
    "'_",
    "!",
    "~",
];

pub fn mutate(text: &str, rng: &mut Rng) -> String {
    let lines = text.split_inclusive('\n').collect::<Vec<_>>();
    let mut out = text.to_owned();
    for _ in 0..=rng.below(3) {
        let mut at = rng.below(out.len().max(1));
        // Bound: at most three steps back to a char boundary.
        while !out.is_char_boundary(at) {
            at -= 1;
        }
        match rng.below(4) {
            0 => {
                let mut end = (at + 1 + rng.below(4)).min(out.len());
                // Bound: at most three steps forward to a char boundary.
                while !out.is_char_boundary(end) {
                    end += 1;
                }
                out.replace_range(at..end, "");
            }
            1 | 2 => out.insert_str(
                at,
                PIECES.get(rng.below(PIECES.len())).copied().unwrap_or(""),
            ),
            _ => {
                if let Some(line) = lines.get(rng.below(lines.len())) {
                    out.insert_str(at, line);
                }
            }
        }
    }
    out
}
