use std::ops::Range;

use crate::rust::{Kind, LitKind, Syntax};

const TOOLING_FEATURES: &[&str] = &["fuzz", "serde-reference", "sim", "test-route"];
const TOOLING_CFGS: &[&str] = &["test", "kani", "fuzzing", "miri"];
const CFG_NESTING_MAX: usize = 32;
const META_ITEMS_MAX: usize = 4096;

pub(crate) fn marks_test_scope(syntax: &Syntax<'_>, attributes: &[usize]) -> bool {
    attributes.iter().any(|&attribute| {
        syntax.attr_is(attribute, "test")
            || syntax.attr_is(attribute, "cfg")
                && syntax
                    .attr_list(attribute)
                    .is_some_and(|tokens| requires_test(syntax, tokens))
    })
}

fn requires_test(syntax: &Syntax<'_>, tokens: Range<usize>) -> bool {
    let mut streams = vec![tokens];
    // Bound: each group's stream is pushed once, and an attribute holds finitely many.
    while let Some(stream) = streams.pop() {
        let mut conjunction = false;
        for token in syntax.trees(stream) {
            match syntax.kind(token) {
                Some(Kind::Ident | Kind::Lifetime) if syntax.name(token) == "test" => return true,
                Some(Kind::Ident | Kind::Lifetime) => conjunction = syntax.name(token) == "all",
                Some(Kind::Open(_)) => {
                    if conjunction {
                        streams.push(syntax.group(token));
                    }
                    conjunction = false;
                }
                _ => conjunction = false,
            }
        }
    }
    false
}

pub(crate) fn skipped(syntax: &Syntax<'_>, attributes: &[usize]) -> bool {
    attributes
        .iter()
        .any(|&attribute| syntax.attr_is(attribute, "test"))
        || attributes.iter().any(|&attribute| {
            syntax.attr_is(attribute, "cfg")
                && syntax.attr_list(attribute).is_some_and(|tokens| {
                    tooling_only(syntax, tokens.clone()) || statically_false(syntax, tokens)
                })
        })
}

fn tooling_only(syntax: &Syntax<'_>, tokens: Range<usize>) -> bool {
    let mut tooling = false;
    let mut streams = vec![tokens];
    // Bound: each group's stream is pushed once, and an attribute holds finitely many.
    while let Some(stream) = streams.pop() {
        let trees = syntax.trees(stream).collect::<Vec<_>>();
        let mut position = 0;
        // Bound: each pass advances `position` through `trees`.
        while let Some(&token) = trees.get(position) {
            position += 1;
            let text = syntax.name(token);
            match syntax.kind(token) {
                Some(Kind::Open(_)) => streams.push(syntax.group(token)),
                Some(Kind::Ident | Kind::Lifetime) if text == "any" || text == "all" => {}
                Some(Kind::Ident) if text == "feature" => {
                    let name = trees.get(position + 1).copied();
                    let Some(name) =
                        name.filter(|&name| matches!(syntax.kind(name), Some(Kind::Literal(_))))
                    else {
                        return false;
                    };
                    if !TOOLING_FEATURES.contains(&syntax.text(name).trim_matches('"')) {
                        return false;
                    }
                    tooling = true;
                    position += 2;
                }
                Some(Kind::Ident | Kind::Lifetime) if TOOLING_CFGS.contains(&text) => {
                    tooling = true;
                }
                Some(Kind::Ident | Kind::Lifetime | Kind::Literal(_) | Kind::Doc { .. }) => {
                    return false;
                }
                _ => {}
            }
        }
    }
    tooling
}

#[derive(Clone)]
enum Meta {
    List {
        name: Option<String>,
        tokens: Range<usize>,
    },
    Other,
}

enum Combinator {
    Any,
    All,
    Not,
}

struct Frame {
    combinator: Combinator,
    items: Vec<Meta>,
    next: usize,
    unknown: bool,
    decided: Option<bool>,
}

fn statically_false(syntax: &Syntax<'_>, tokens: Range<usize>) -> bool {
    let end = tokens.end;
    let mut position = tokens.start;
    let Some(meta) = meta(syntax, &mut position, end) else {
        return false;
    };
    position == end && static_value(syntax, &meta) == Some(false)
}

fn meta(syntax: &Syntax<'_>, position: &mut usize, end: usize) -> Option<Meta> {
    let mut segments = Vec::new();
    if syntax.is_ident(*position, "unsafe") {
        segments.push(*position);
        *position += 1;
    } else {
        let punct = |at: usize, byte: u8| syntax.kind(at) == Some(Kind::Punct(byte));
        if punct(*position, b':') && punct(*position + 1, b':') {
            *position += 2;
        }
        // Bound: each pass consumes a segment, and a meta holds finitely many tokens.
        loop {
            if *position >= end || syntax.kind(*position) != Some(Kind::Ident) {
                return None;
            }
            segments.push(*position);
            *position += 1;
            if !(punct(*position, b':') && punct(*position + 1, b':')) {
                break;
            }
            *position += 2;
        }
    }
    let name = match segments.as_slice() {
        [segment] => Some(syntax.text(*segment).to_owned()),
        _ => None,
    };
    meta_rest(syntax, position, end, name)
}

fn meta_rest(
    syntax: &Syntax<'_>,
    position: &mut usize,
    end: usize,
    name: Option<String>,
) -> Option<Meta> {
    if *position < end && matches!(syntax.kind(*position), Some(Kind::Open(_))) {
        let tokens = syntax.group(*position);
        *position = tokens.end + 1;
        return Some(Meta::List { name, tokens });
    }
    let joint = syntax
        .tokens
        .get(*position)
        .is_some_and(|token| token.joint);
    let equals = *position < end
        && syntax.kind(*position) == Some(Kind::Punct(b'='))
        && !(joint && matches!(syntax.kind(*position + 1), Some(Kind::Punct(b'=' | b'>'))));
    if equals {
        *position += 1;
        let negative = syntax.kind(*position) == Some(Kind::Punct(b'-'))
            && matches!(
                syntax.kind(*position + 1),
                Some(Kind::Literal(LitKind::Int | LitKind::Float))
            );
        let literal = matches!(syntax.kind(*position), Some(Kind::Literal(_)))
            || syntax.is_ident(*position, "true")
            || syntax.is_ident(*position, "false");
        if !(literal || negative) {
            return None;
        }
        *position += if negative { 2 } else { 1 };
    }
    Some(Meta::Other)
}

fn list(syntax: &Syntax<'_>, tokens: Range<usize>) -> Option<Vec<Meta>> {
    let mut items = Vec::new();
    let mut position = tokens.start;
    // Bound: at most META_ITEMS_MAX items, each consuming tokens.
    while position < tokens.end {
        if items.len() == META_ITEMS_MAX {
            return None;
        }
        items.push(meta(syntax, &mut position, tokens.end)?);
        if position >= tokens.end {
            break;
        }
        if syntax.kind(position) != Some(Kind::Punct(b',')) {
            return None;
        }
        position += 1;
    }
    Some(items)
}

fn frame(syntax: &Syntax<'_>, meta: &Meta) -> Option<Frame> {
    let Meta::List { name, tokens } = meta else {
        return None;
    };
    let combinator = match name.as_deref() {
        Some("any") => Combinator::Any,
        Some("all") => Combinator::All,
        Some("not") => Combinator::Not,
        _ => return None,
    };
    let items = list(syntax, tokens.clone())?;
    if matches!(combinator, Combinator::Not) && items.len() != 1 {
        return None;
    }
    Some(Frame {
        combinator,
        items,
        next: 0,
        unknown: false,
        decided: None,
    })
}

fn static_value(syntax: &Syntax<'_>, meta: &Meta) -> Option<bool> {
    let mut frames = vec![frame(syntax, meta)?];
    let mut returned: Option<Option<bool>> = None;
    // Bound: the stack holds at most CFG_NESTING_MAX frames, and each frame visits its items once.
    while let Some(top) = frames.last_mut() {
        if let Some(value) = returned.take() {
            fold(top, value);
        }
        if top.decided.is_none()
            && let Some(item) = top.items.get(top.next).cloned()
        {
            top.next += 1;
            match frame(syntax, &item) {
                Some(child) if frames.len() < CFG_NESTING_MAX => frames.push(child),
                _ => returned = Some(None),
            }
            continue;
        }
        let done = frames.pop()?;
        returned = Some(finish(&done));
    }
    returned.flatten()
}

fn fold(frame: &mut Frame, value: Option<bool>) {
    match (&frame.combinator, value) {
        (_, None) => frame.unknown = true,
        (Combinator::Not, Some(value)) => frame.decided = Some(!value),
        (Combinator::Any, Some(true)) => frame.decided = Some(true),
        (Combinator::All, Some(false)) => frame.decided = Some(false),
        (Combinator::Any | Combinator::All, Some(_)) => {}
    }
}

fn finish(frame: &Frame) -> Option<bool> {
    if let Some(decided) = frame.decided {
        return Some(decided);
    }
    if frame.unknown {
        return None;
    }
    match frame.combinator {
        Combinator::Any => Some(false),
        Combinator::All => Some(true),
        Combinator::Not => None,
    }
}
