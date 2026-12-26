use std::fmt::Write as _;

use crate::toml_reader as ours;

const NESTING_MAX: usize = 4096;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    BothRefuse,
    Equal,
    OursRefusesOnly,
    Bad,
}

enum Node<'a, V> {
    Value(&'a V),
    Text(&'static str),
}

fn theirs_canon(root: &toml::Table) -> Option<String> {
    let mut out = String::new();
    let mut stack = vec![Node::Text("}")];
    for value in root.values().rev() {
        stack.push(Node::Text(","));
        stack.push(Node::Value(value));
        stack.push(Node::Text(""));
    }
    out.push('{');
    let mut keys = root.keys().map(String::as_str).collect::<Vec<_>>();
    keys.reverse();
    let mut pending_keys = vec![keys];
    // Bound: each value is pushed once; NESTING_MAX bounds the depth.
    while let Some(node) = stack.pop() {
        match node {
            Node::Text("") => {
                let key = pending_keys.last_mut()?.pop()?;
                let _ = write!(out, "{key:?}=");
            }
            Node::Text(text) => {
                if text == "}" {
                    pending_keys.pop();
                }
                out.push_str(text);
            }
            Node::Value(value) => {
                if pending_keys.len() > NESTING_MAX {
                    return None;
                }
                theirs_value(value, &mut out, &mut stack, &mut pending_keys)?;
            }
        }
    }
    Some(out)
}

fn theirs_value<'a>(
    value: &'a toml::Value,
    out: &mut String,
    stack: &mut Vec<Node<'a, toml::Value>>,
    keys: &mut Vec<Vec<&'a str>>,
) -> Option<()> {
    match value {
        toml::Value::String(text) => write!(out, "s{text:?}").ok()?,
        toml::Value::Integer(number) => write!(out, "i{number}").ok()?,
        toml::Value::Boolean(flag) => write!(out, "b{flag}").ok()?,
        toml::Value::Datetime(date) if date.time.is_none() && date.offset.is_none() => {
            write!(out, "d{date}").ok()?;
        }
        toml::Value::Array(items) => {
            out.push('[');
            stack.push(Node::Text("]"));
            for item in items.iter().rev() {
                stack.push(Node::Text(","));
                stack.push(Node::Value(item));
            }
        }
        toml::Value::Table(table) => {
            out.push('{');
            stack.push(Node::Text("}"));
            let mut names = Vec::new();
            for (key, item) in table.iter().rev() {
                stack.push(Node::Text(","));
                stack.push(Node::Value(item));
                stack.push(Node::Text(""));
                names.push(key.as_str());
            }
            keys.push(names);
        }
        _ => return None,
    }
    Some(())
}

fn ours_canon(root: &ours::Table) -> String {
    let mut out = String::from("{");
    let mut stack: Vec<Node<'_, ours::Value>> = vec![Node::Text("}")];
    let mut keys = vec![Vec::new()];
    for (key, value) in root.iter().rev() {
        stack.push(Node::Text(","));
        stack.push(Node::Value(value));
        stack.push(Node::Text(""));
        if let Some(names) = keys.last_mut() {
            names.push(key.as_str());
        }
    }
    // Bound: each value is pushed once.
    while let Some(node) = stack.pop() {
        match node {
            Node::Text("") => {
                if let Some(key) = keys.last_mut().and_then(Vec::pop) {
                    let _ = write!(out, "{key:?}=");
                }
            }
            Node::Text(text) => {
                if text == "}" {
                    keys.pop();
                }
                out.push_str(text);
            }
            Node::Value(value) => ours_value(value, &mut out, &mut stack, &mut keys),
        }
    }
    out
}

fn ours_value<'a>(
    value: &'a ours::Value,
    out: &mut String,
    stack: &mut Vec<Node<'a, ours::Value>>,
    keys: &mut Vec<Vec<&'a str>>,
) {
    match value {
        ours::Value::String(text) => {
            let _ = write!(out, "s{text:?}");
        }
        ours::Value::Integer(number) => {
            let _ = write!(out, "i{number}");
        }
        ours::Value::Boolean(flag) => {
            let _ = write!(out, "b{flag}");
        }
        ours::Value::Date(date) => {
            let _ = write!(out, "d{date}");
        }
        ours::Value::Array(items) => {
            out.push('[');
            stack.push(Node::Text("]"));
            for item in items.iter().rev() {
                stack.push(Node::Text(","));
                stack.push(Node::Value(item));
            }
        }
        ours::Value::Table(table) => {
            out.push('{');
            stack.push(Node::Text("}"));
            let mut names = Vec::new();
            for (key, item) in table.iter().rev() {
                stack.push(Node::Text(","));
                stack.push(Node::Value(item));
                stack.push(Node::Text(""));
                names.push(key.as_str());
            }
            keys.push(names);
        }
    }
}

pub fn compare(text: &str) -> (Verdict, String) {
    let theirs = text
        .parse::<toml::Table>()
        .ok()
        .and_then(|table| theirs_canon(&table));
    match (theirs, ours::parse(text)) {
        (None, Err(_)) => (Verdict::BothRefuse, String::new()),
        (Some(_), Err(error)) => (Verdict::OursRefusesOnly, error),
        (None, Ok(_)) => (
            Verdict::Bad,
            "ours accepts what toml refuses (or holds a float or datetime)".to_owned(),
        ),
        (Some(theirs), Ok(table)) => {
            if theirs == ours_canon(&table) {
                (Verdict::Equal, String::new())
            } else {
                (
                    Verdict::Bad,
                    format!("values differ:\n{theirs}\n{}", ours_canon(&table)),
                )
            }
        }
    }
}
