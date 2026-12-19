use proc_macro2::{TokenStream, TokenTree};
use syn::parse::Parser;

const TOOLING_FEATURES: &[&str] = &["arti", "fuzz", "serde-reference", "sim", "test-route"];
const TOOLING_CFGS: &[&str] = &["test", "kani", "fuzzing", "miri"];
const CFG_NESTING_MAX: usize = 32;

pub(crate) fn marks_test_scope(attributes: &[syn::Attribute]) -> bool {
    attributes.iter().any(|attribute| {
        attribute.path().is_ident("test")
            || attribute.path().is_ident("cfg")
                && matches!(&attribute.meta, syn::Meta::List(list) if requires_test(&list.tokens))
    })
}

fn requires_test(tokens: &TokenStream) -> bool {
    let mut streams = vec![tokens.clone()];
    // Bound: each group's stream is pushed once, and an attribute holds finitely many.
    while let Some(stream) = streams.pop() {
        let mut conjunction = false;
        for token in stream {
            match token {
                TokenTree::Ident(ident) if ident == "test" => return true,
                TokenTree::Ident(ident) => conjunction = ident == "all",
                TokenTree::Group(group) => {
                    if conjunction {
                        streams.push(group.stream());
                    }
                    conjunction = false;
                }
                TokenTree::Punct(_) | TokenTree::Literal(_) => conjunction = false,
            }
        }
    }
    false
}

pub(crate) fn skipped(attributes: &[syn::Attribute]) -> bool {
    attributes
        .iter()
        .any(|attribute| attribute.path().is_ident("test"))
        || attributes.iter().any(|attribute| {
            attribute.path().is_ident("cfg")
                && matches!(&attribute.meta, syn::Meta::List(list)
                    if tooling_only(&list.tokens) || statically_false(&list.tokens))
        })
}

fn tooling_only(tokens: &TokenStream) -> bool {
    let mut tooling = false;
    let mut streams = vec![tokens.clone()];
    // Bound: each group's stream is pushed once, and an attribute holds finitely many.
    while let Some(stream) = streams.pop() {
        let tokens = stream.into_iter().collect::<Vec<_>>();
        let mut position = 0;
        // Bound: each pass advances `position` through `tokens`.
        while let Some(token) = tokens.get(position) {
            position += 1;
            match token {
                TokenTree::Group(group) => streams.push(group.stream()),
                TokenTree::Ident(ident) if ident == "any" || ident == "all" => {}
                TokenTree::Ident(ident) if ident == "feature" => {
                    let Some(TokenTree::Literal(name)) = tokens.get(position + 1) else {
                        return false;
                    };
                    if !TOOLING_FEATURES.contains(&name.to_string().trim_matches('"')) {
                        return false;
                    }
                    tooling = true;
                    position += 2;
                }
                TokenTree::Ident(ident) if TOOLING_CFGS.contains(&ident.to_string().as_str()) => {
                    tooling = true;
                }
                TokenTree::Ident(_) | TokenTree::Literal(_) => return false,
                TokenTree::Punct(_) => {}
            }
        }
    }
    tooling
}

enum Combinator {
    Any,
    All,
    Not,
}

struct Frame {
    combinator: Combinator,
    items: Vec<syn::Meta>,
    next: usize,
    unknown: bool,
    decided: Option<bool>,
}

fn statically_false(tokens: &TokenStream) -> bool {
    syn::parse2::<syn::Meta>(tokens.clone())
        .ok()
        .and_then(|meta| static_value(&meta))
        == Some(false)
}

fn frame(meta: &syn::Meta) -> Option<Frame> {
    let syn::Meta::List(list) = meta else {
        return None;
    };
    let combinator = if list.path.is_ident("any") {
        Combinator::Any
    } else if list.path.is_ident("all") {
        Combinator::All
    } else if list.path.is_ident("not") {
        Combinator::Not
    } else {
        return None;
    };
    let items = syn::punctuated::Punctuated::<syn::Meta, syn::Token![,]>::parse_terminated
        .parse2(list.tokens.clone())
        .ok()?
        .into_iter()
        .collect::<Vec<_>>();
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

fn static_value(meta: &syn::Meta) -> Option<bool> {
    let mut frames = vec![frame(meta)?];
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
            match frame(&item) {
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
