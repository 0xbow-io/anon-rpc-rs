use std::{collections::BTreeMap, fs, io::ErrorKind, path::Path};

use crate::error::{Error, Kind, Result};

pub(crate) struct Env {
    file: BTreeMap<String, String>,
}

impl Env {
    pub(crate) fn load(path: Option<&Path>) -> Result<Env> {
        let text = match path {
            Some(path) => fs::read_to_string(path)
                .map_err(|e| Error::new(Kind::Config, format!("read {}: {e}", path.display())))?,
            None => match fs::read_to_string(".env") {
                Ok(text) => text,
                Err(e) if e.kind() == ErrorKind::NotFound => String::new(),
                Err(e) => return Err(Error::new(Kind::Config, format!("read .env: {e}"))),
            },
        };
        Ok(Env {
            file: parse_dotenv(&text),
        })
    }

    pub(crate) fn get(&self, name: &str, flag: Option<&str>) -> Option<String> {
        let value = match flag {
            Some(flag) => flag.to_owned(),
            None => match std::env::var(name) {
                Ok(value) => value,
                Err(_) => self.file.get(name).cloned()?,
            },
        };
        (!value.is_empty()).then_some(value)
    }
}

pub(crate) fn parse_dotenv(text: &str) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    for line in text.split('\n') {
        let line = line.strip_suffix('\r').unwrap_or(line).trim_start();
        let key_len = line
            .bytes()
            .take_while(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || *b == b'_')
            .count();
        if key_len == 0 {
            continue;
        }
        let (key, rest) = line.split_at(key_len);
        let Some(value) = rest.trim_start().strip_prefix('=') else {
            continue;
        };
        let value = value.trim();
        let value = match value.chars().next() {
            Some(quote @ ('"' | '\'')) => {
                let inner = &value[1..];
                match inner.find(quote) {
                    Some(end) => &inner[..end],
                    None => inner,
                }
            }
            _ => strip_inline_comment(value).trim(),
        };
        out.insert(key.to_owned(), value.to_owned());
    }
    out
}

fn strip_inline_comment(value: &str) -> &str {
    let mut whitespace_from = None;
    for (i, c) in value.char_indices() {
        if c.is_whitespace() {
            whitespace_from.get_or_insert(i);
        } else if c == '#' && whitespace_from.is_some() {
            return &value[..whitespace_from.unwrap_or(i)];
        } else {
            whitespace_from = None;
        }
    }
    value
}
