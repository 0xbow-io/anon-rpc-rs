use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Debug;
use std::hash::{BuildHasher, Hash};
use std::path::PathBuf;
use std::rc::Rc;
use std::sync::Arc;

use serde::de::Error as _;

use crate::counts::Counts;

const MAX_POINTERS: usize = 64;

const MAX_EDITED: usize = 4;

const GROWN_ENTRIES: usize = 70;

const MAX_WRAPPED_DEPTH: usize = 126;

const MAX_PRETTY_DEPTH: usize = 8;

const ODD_POINTERS: [&str; 12] = [
    "", "/", "a", "/0", "/00", "/+0", "/-", "/~0", "/~1", "/a~1b", "/0/0", "/\"\"",
];

fn same(what: &str, text: &str, codec: &impl Debug, serde: &impl Debug) {
    let (codec, serde) = (format!("{codec:?}"), format!("{serde:?}"));
    assert_eq!(codec, serde, "{what} of {text:?}");
}

fn depth(value: &serde_json::Value) -> usize {
    let mut deepest = 0;
    let mut pending = vec![(value, 0)];
    // Bound: each node of the value is visited once.
    while let Some((node, level)) = pending.pop() {
        deepest = deepest.max(level);
        match node {
            serde_json::Value::Array(items) => {
                pending.extend(items.iter().map(|item| (item, level + 1)));
            }
            serde_json::Value::Object(map) => {
                pending.extend(map.values().map(|item| (item, level + 1)));
            }
            _ => {}
        }
    }
    deepest
}

fn hash_of(value: &impl Hash) -> u64 {
    std::hash::BuildHasherDefault::<std::hash::DefaultHasher>::default().hash_one(value)
}

pub fn check(
    text: &str,
    codec: &json::Result<json::Value>,
    serde: &serde_json::Result<serde_json::Value>,
    counts: &mut Counts,
) {
    match (codec, serde) {
        (Ok(codec), Ok(serde)) => {
            value(text, codec, serde);
            edits(text, codec, serde, counts);
            conversions(text, codec, serde);
            writers(text, codec, serde, counts);
            through_value(text, codec, serde, counts);
            counts.reach("value-api");
        }
        (Err(codec), Err(serde)) if codec.repeated_key().is_none() => {
            error(text, codec, serde);
            made_errors(text, codec.line(), codec.column());
            counts.reach("error-api");
        }
        _ => {}
    }
    reads(text, counts);
}

fn value(text: &str, codec: &json::Value, serde: &serde_json::Value) {
    same("the debug text", text, codec, serde);
    if depth(serde) <= MAX_PRETTY_DEPTH {
        assert_eq!(format!("{codec:#?}"), format!("{serde:#?}"), "{text:?}");
    }
    assert_eq!(codec.to_string(), serde.to_string(), "{text:?}");
    assert_eq!(format!("{codec:#}"), format!("{serde:#}"), "{text:?}");
    assert_eq!(hash_of(codec), hash_of(serde), "the hash of {text:?}");
    slots(text, codec, serde);
    let mut pending = vec![(String::new(), codec, serde)];
    let mut pointers = 0;
    // Bound: each node of the value is visited once.
    while let Some((pointer, codec_node, serde_node)) = pending.pop() {
        node(text, codec_node, serde_node, pointers < MAX_EDITED);
        if pointers < MAX_POINTERS {
            pointers += 1;
            same(
                "a pointer",
                text,
                &codec.pointer(&pointer).map(hash_of),
                &serde.pointer(&pointer).map(hash_of),
            );
        }
        if pointers <= MAX_EDITED {
            let mut codec_copy = codec.clone();
            let mut serde_copy = serde.clone();
            if let (Some(codec_at), Some(serde_at)) = (
                codec_copy.pointer_mut(&pointer),
                serde_copy.pointer_mut(&pointer),
            ) {
                *codec_at = json::Value::from(pointer.len());
                *serde_at = serde_json::Value::from(pointer.len());
            }
            same("a value set by pointer", text, &codec_copy, &serde_copy);
        }
        match (codec_node, serde_node) {
            (json::Value::Array(codec_items), serde_json::Value::Array(serde_items)) => {
                for (index, pair) in codec_items.iter().zip(serde_items).enumerate() {
                    pending.push((format!("{pointer}/{index}"), pair.0, pair.1));
                }
            }
            (json::Value::Object(codec_map), serde_json::Value::Object(serde_map)) => {
                for (pair, serde_member) in codec_map.iter().zip(serde_map.values()) {
                    let token = pair.0.replace('~', "~0").replace('/', "~1");
                    pending.push((format!("{pointer}/{token}"), pair.1, serde_member));
                }
            }
            _ => {}
        }
    }
    for pointer in ODD_POINTERS {
        same(
            "a pointer",
            text,
            &codec.pointer(pointer),
            &serde.pointer(pointer),
        );
        let mut codec_copy = codec.clone();
        let mut serde_copy = serde.clone();
        same(
            "a pointer to change",
            text,
            &codec_copy.pointer_mut(pointer),
            &serde_copy.pointer_mut(pointer),
        );
    }
}

macro_rules! mirror {
    ($text:expr, $codec:expr, $serde:expr, |$v:ident| $($what:literal => $body:expr),+ $(,)?) => {{
        $(
            let codec = { let $v = $codec; $body };
            let serde = { let $v = $serde; $body };
            same($what, $text, &codec, &serde);
        )+
    }};
}

#[expect(
    clippy::needless_borrows_for_generic_args,
    reason = "a borrowed index reaches the index impl for references"
)]
fn node(text: &str, codec: &json::Value, serde: &serde_json::Value, edit: bool) {
    let own = serde.as_str().unwrap_or("a").to_owned();
    mirror!(text, codec, serde, |v|
        "is_null" => v.is_null(),
        "as_null" => v.as_null(),
        "is_boolean" => v.is_boolean(),
        "as_bool" => v.as_bool(),
        "is_number" => v.is_number(),
        "as_number" => v.as_number(),
        "is_i64" => v.is_i64(),
        "is_u64" => v.is_u64(),
        "is_f64" => v.is_f64(),
        "as_i64" => v.as_i64(),
        "as_u64" => v.as_u64(),
        "as_f64" => v.as_f64(),
        "is_string" => v.is_string(),
        "as_str" => v.as_str(),
        "is_array" => v.is_array(),
        "as_array" => v.as_array().map(Vec::len),
        "is_object" => v.is_object(),
        "as_object" => v.as_object().map(|map| (map.len(), map.is_empty())),
        "a string equal" => (
            v == own.as_str(),
            *v == own.as_str(),
            *v == own,
            *own.as_str() == *v,
            own.as_str() == *v,
            own == *v,
        ),
        "another string equal" => (v == "a", *v == "", "a" == *v, String::new() == *v),
        "a bool equal" => (*v == true, *v == false, true == *v, false == *v),
        "an absent key" => (v.get("\u{0}absent"), &v["\u{0}absent"], v.get(usize::MAX)),
        "an absent position" => (&v[usize::MAX], &v[String::from("a")], v.get(&String::new())),
    );
    if edit {
        node_edits(text, codec, serde);
    }
    if let (Some(codec_number), Some(serde_number)) = (codec.as_number(), serde.as_number()) {
        number(text, codec_number, serde_number);
    }
    match (codec, serde) {
        (json::Value::Array(codec_items), serde_json::Value::Array(serde_items)) => {
            for index in 0..=codec_items.len() {
                mirror!(text, codec, serde, |v|
                    "a position" => (
                        v.get(index).map(hash_of),
                        hash_of(&v[index]),
                        v.get(&index).map(hash_of),
                    ),
                );
            }
            if edit {
                same("the items", text, codec_items, serde_items);
            }
        }
        (json::Value::Object(codec_map), serde_json::Value::Object(serde_map)) => {
            object(text, codec_map, serde_map, edit);
            for key in serde_map.keys() {
                mirror!(text, codec, serde, |v|
                    "a key" => (
                        v.get(key).map(hash_of),
                        hash_of(&v[key.as_str()]),
                        v.get(&key).map(hash_of),
                    ),
                );
            }
        }
        _ => {}
    }
}

fn node_edits(text: &str, codec: &json::Value, serde: &serde_json::Value) {
    let mut codec_copy = codec.clone();
    let mut serde_copy = serde.clone();
    mirror!(text, &mut codec_copy, &mut serde_copy, |v|
        "a key to change" => v.get_mut("a").map(std::mem::take),
        "a position to change" => v.get_mut(0).map(std::mem::take),
        "an array to change" => v.as_array_mut().map(Vec::pop),
        "an object to change" => v.as_object_mut().map(|map| map.remove("b")),
        "a named key to change" => {
            let key = v.as_object().and_then(|map| map.keys().next_back().cloned());
            key.and_then(|key| v.get_mut(&key).map(std::mem::take))
        },
    );
    mirror!(text, &mut codec_copy, &mut serde_copy, |v|
        "taken" => v.take(),
    );
    same("what a take leaves", text, &codec_copy, &serde_copy);
}

fn slots(text: &str, codec: &json::Value, serde: &serde_json::Value) {
    mirror!(text, &mut codec.clone(), &mut serde.clone(), |v|
        "a key's slot" => panic_text(|| v["c"] = true.into()),
        "a position's slot" => panic_text(|| v[1] = false.into()),
    );
}

fn panic_text(run: impl FnOnce()) -> Option<String> {
    let hook = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| {}));
    let outcome = std::panic::catch_unwind(std::panic::AssertUnwindSafe(run));
    std::panic::set_hook(hook);
    outcome
        .err()
        .map(|payload| match payload.downcast::<String>() {
            Ok(text) => *text,
            Err(payload) => payload
                .downcast_ref::<&str>()
                .map(ToString::to_string)
                .unwrap_or_default(),
        })
}

fn number(text: &str, codec: &json::Number, serde: &serde_json::Number) {
    mirror!(text, codec, serde, |n|
        "a number" => (n.is_i64(), n.is_u64(), n.is_f64(), n.as_i64(), n.as_u64(), n.as_f64()),
        "a number's text" => (n.to_string(), format!("{n:?}")),
    );
    assert_eq!(
        hash_of(codec),
        hash_of(serde),
        "a number's hash in {text:?}"
    );
    let float = serde.as_f64().unwrap_or_default();
    same(
        "a float number",
        text,
        &json::Number::from_f64(float),
        &serde_json::Number::from_f64(float),
    );
    let wide = [
        serde.as_i64().map_or(0, i128::from),
        serde.as_u64().map_or(-1, i128::from),
        i128::from(u64::MAX) + 1,
        i128::from(i64::MIN) - 1,
    ];
    for value in wide {
        same(
            "a number from i128",
            text,
            &json::Number::from_i128(value),
            &serde_json::Number::from_i128(value),
        );
        let unsigned = value.cast_unsigned();
        same(
            "a number from u128",
            text,
            &json::Number::from_u128(unsigned),
            &serde_json::Number::from_u128(unsigned),
        );
    }
}

fn object(
    text: &str,
    codec: &json::Map<String, json::Value>,
    serde: &serde_json::Map<String, serde_json::Value>,
    whole: bool,
) {
    let absent = String::from("\u{0}absent");
    if whole {
        mirror!(text, codec, serde, |map|
            "the entries" => map.iter().collect::<Vec<_>>(),
            "the entries backwards" => map.iter().rev().collect::<Vec<_>>(),
            "the values" => map.values().rev().collect::<Vec<_>>(),
        );
    }
    mirror!(text, codec, serde, |map|
        "the keys" => map.keys().rev().collect::<Vec<_>>(),
        "the size" => (map.len(), map.is_empty(), map.iter().size_hint()),
        "the entry of an absent key" => (
            map.get(&absent),
            map.get_key_value(absent.as_str()),
            map.contains_key(absent.as_str()),
        ),
    );
    for key in serde.keys() {
        mirror!(text, codec, serde, |map|
            "an entry" => (
                map.get_key_value(key.as_str()).map(|(key, value)| (key, hash_of(value))),
                map.get(key).map(hash_of),
                map.contains_key(key.as_str()),
                hash_of(&map[key.as_str()]),
            ),
        );
    }
    if whole {
        assert_eq!(
            hash_of(codec),
            hash_of(serde),
            "an object's hash in {text:?}"
        );
    }
}

macro_rules! map_edits {
    ($map:expr, $value:ty, $keys:expr) => {{
        let mut map = $map;
        let keys: &[String] = $keys;
        let mut log = Vec::<String>::new();
        let mut note = |entry: String| log.push(entry);
        for (index, key) in keys.iter().enumerate() {
            match index % 8 {
                0 => note(format!(
                    "{:?}",
                    map.insert(key.clone(), <$value>::from(index))
                )),
                1 => note(format!("{:?}", map.remove(key.as_str()))),
                2 => note(format!("{:?}", map.remove_entry(key.as_str()))),
                3 => note(format!(
                    "{:?}",
                    map.entry(key.as_str()).or_insert(<$value>::Bool(true))
                )),
                4 => {
                    let entry = map
                        .entry(key.clone())
                        .and_modify(|value| *value = <$value>::Null);
                    note(format!("{:?}", entry.key()));
                    note(format!(
                        "{:?}",
                        entry.or_insert_with(|| <$value>::from("made"))
                    ));
                }
                5 => note(format!(
                    "{:?}",
                    map.get_mut(key.as_str()).map(|value| value.take())
                )),
                6 => {
                    if let Some(value) = map.get_mut(key.as_str()) {
                        *value = <$value>::from(key.len());
                    }
                    note(format!("{:?}", map.get(key.as_str())));
                }
                _ => note(format!("{:?}", map.contains_key(key.as_str()))),
            }
            note(format!("{map:?}"));
        }
        for key in keys.iter().take(4) {
            match map.entry(key.clone()) {
                Entry::Occupied(mut occupied) => {
                    note(format!(
                        "occupied {:?} {:?}",
                        occupied.key(),
                        occupied.get()
                    ));
                    *occupied.get_mut() = <$value>::from(1_u8);
                    note(format!("{:?}", occupied.insert(<$value>::from(2_u8))));
                    if key.len().is_multiple_of(2) {
                        note(format!("{:?}", occupied.remove()));
                    } else {
                        *occupied.into_mut() = <$value>::from(3_u8);
                    }
                }
                Entry::Vacant(vacant) => {
                    note(format!("vacant {:?}", vacant.key()));
                    note(format!("{:?}", vacant.insert(<$value>::from(4_u8))));
                }
            }
            note(format!("{map:?}"));
        }
        map.retain(|key, value| {
            *value = <$value>::from(key.len());
            key.len() % 3 != 1
        });
        note(format!("{map:?} {} {}", map.len(), map.is_empty()));
        for (key, value) in &mut map {
            *value = <$value>::from(key.as_str());
        }
        for value in map.values_mut() {
            if value
                .as_str()
                .is_some_and(|key| key.len().is_multiple_of(2))
            {
                *value = <$value>::Null;
            }
        }
        for (_, value) in map.iter_mut().rev().take(1) {
            *value = <$value>::Bool(false);
        }
        if let Some(key) = keys.iter().find(|key| map.contains_key(key.as_str())) {
            map[key.as_str()] = <$value>::from(5_u8);
        }
        note(format!("{map:?}"));
        let mut other = map.clone();
        other.extend(
            keys.iter()
                .rev()
                .map(|key| (format!("{key}!"), <$value>::Null)),
        );
        map.append(&mut other);
        note(format!("{map:?} {other:?}"));
        note(format!(
            "{:?}",
            map.clone().into_values().rev().collect::<Vec<_>>()
        ));
        note(format!(
            "{:?}",
            map.clone().into_iter().rev().collect::<Vec<_>>()
        ));
        map.clear();
        note(format!("{map:?} {}", map.is_empty()));
        log
    }};
}

fn large_text(text: &str, grown: &str) {
    let codec = json::from_str::<json::Value>(grown).map(|read| json::encode_string(&read));
    let serde = serde_json::from_str::<serde_json::Value>(grown).map(|read| read.to_string());
    assert_eq!(
        codec.map_err(|error| error.to_string()),
        serde.map_err(|error| error.to_string()),
        "the grown text of {text:?}"
    );
    let open = grown.strip_suffix('}').expect("an object's text");
    let repeated = format!("{open},\"g00\":0}}");
    let refused = json::from_str::<json::Value>(&repeated);
    assert_eq!(
        refused.as_ref().err().and_then(json::Error::repeated_key),
        Some("g00"),
        "the grown text of {text:?} with a key repeated"
    );
}

#[expect(
    clippy::too_many_lines,
    reason = "one comparison per line of the shared interface"
)]
fn edits(text: &str, codec: &json::Value, serde: &serde_json::Value, counts: &mut Counts) {
    let mut keys: Vec<String> = Vec::new();
    json::walk::all(codec, |node| {
        if let Some(map) = node.as_object() {
            keys.extend(map.keys().cloned());
        }
        if let Some(text) = node.as_str() {
            keys.push(text.to_owned());
        }
        true
    });
    keys.extend(["", "a", "b", "k", "zz"].map(String::from));
    let grown: Vec<String> = (0..GROWN_ENTRIES)
        .map(|index| format!("g{index:02}"))
        .collect();
    let mut pending = vec![(codec, serde)];
    let mut edited_objects = 0;
    // Bound: each node of the value is visited once, and at most `MAX_EDITED` objects edited.
    while let Some(pair) = pending.pop() {
        match pair {
            (json::Value::Object(codec_map), serde_json::Value::Object(serde_map))
                if edited_objects < MAX_EDITED =>
            {
                edited_objects += 1;
                let edited = {
                    use json::map::Entry;
                    map_edits!(codec_map.clone(), json::Value, &keys)
                };
                let expected = {
                    use serde_json::map::Entry;
                    map_edits!(serde_map.clone(), serde_json::Value, &keys)
                };
                assert_eq!(edited, expected, "the edits of an object in {text:?}");
                pending.extend(codec_map.values().zip(serde_map.values()));
                counts.reach("object-edited");
                if edited_objects > 1 {
                    continue;
                }
                let mut codec_grown = codec_map.clone();
                let mut serde_grown = serde_map.clone();
                for key in &grown {
                    codec_grown.insert(key.clone(), json::Value::from(key.as_str()));
                    serde_grown.insert(key.clone(), serde_json::Value::from(key.as_str()));
                }
                large_text(
                    text,
                    &serde_json::to_string(&serde_grown).expect("serde writes it"),
                );
                let edited = {
                    use json::map::Entry;
                    map_edits!(codec_grown, json::Value, &keys)
                };
                let expected = {
                    use serde_json::map::Entry;
                    map_edits!(serde_grown, serde_json::Value, &keys)
                };
                assert_eq!(edited, expected, "the edits of a grown object in {text:?}");
            }
            (json::Value::Array(codec_items), serde_json::Value::Array(serde_items)) => {
                pending.extend(codec_items.iter().zip(serde_items));
            }
            _ => {}
        }
    }
    let mut codec_copy = codec.clone();
    let mut serde_copy = serde.clone();
    if codec_copy.is_null() || codec_copy.is_object() {
        codec_copy["zz"] = json::Value::from(1_u8);
        serde_copy["zz"] = serde_json::Value::from(1_u8);
        if codec_copy
            .get("a")
            .is_none_or(|a| a.is_null() || a.is_object())
        {
            codec_copy[String::from("a")]["b"] = json::Value::Bool(true);
            serde_copy[String::from("a")]["b"] = serde_json::Value::Bool(true);
        }
    }
    if codec_copy.as_array().is_some_and(|items| !items.is_empty()) {
        codec_copy[0] = json::Value::Null;
        serde_copy[0] = serde_json::Value::Null;
    }
    same("a value set by index", text, &codec_copy, &serde_copy);
    let mut visited = 0_usize;
    json::walk::for_each_mut(&mut codec_copy, |node| {
        visited += 1;
        if let Some(items) = node.as_array_mut() {
            items.truncate(1);
        }
        if node.is_string() {
            *node = json::Value::from(visited);
        }
    });
    let mut expected = 0_usize;
    let mut pending = vec![&mut serde_copy];
    // Bound: each node of the value is visited once.
    while let Some(node) = pending.pop() {
        expected += 1;
        if let Some(items) = node.as_array_mut() {
            items.truncate(1);
        }
        if node.is_string() {
            *node = serde_json::Value::from(expected);
        }
        match node {
            serde_json::Value::Array(items) => pending.extend(items.iter_mut().rev()),
            serde_json::Value::Object(map) => pending.extend(map.values_mut().rev()),
            _ => {}
        }
    }
    same("a value walked", text, &codec_copy, &serde_copy);
    assert_eq!(visited, expected, "the nodes walked in {text:?}");
    let mut seen = 0_usize;
    let whole = json::walk::all(&codec_copy, |node| {
        seen += 1;
        !node.is_boolean()
    });
    let booleans =
        serde_copy.to_string().contains("true") || serde_copy.to_string().contains("false");
    if whole {
        assert_eq!(seen, visited, "a walk that skips nodes of {text:?}");
    } else {
        assert!(
            booleans && seen <= visited,
            "a walk that stops early in {text:?}"
        );
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "one comparison per line of the shared interface"
)]
fn conversions(text: &str, codec: &json::Value, serde: &serde_json::Value) {
    let string = serde.as_str().unwrap_or(text).to_owned();
    let float = serde.as_f64().unwrap_or(f64::NAN);
    let items: Vec<json::Value> = codec.as_array().cloned().unwrap_or_default();
    let serde_items: Vec<serde_json::Value> = serde.as_array().cloned().unwrap_or_default();
    same(
        "from f64",
        text,
        &json::Value::from(float),
        &serde_json::Value::from(float),
    );
    #[expect(clippy::cast_possible_truncation, reason = "any float will do")]
    let narrow = float as f32;
    same(
        "from f32",
        text,
        &json::Value::from(narrow),
        &serde_json::Value::from(narrow),
    );
    same(
        "from bool",
        text,
        &json::Value::from(codec.is_null()),
        &serde_json::Value::from(serde.is_null()),
    );
    same(
        "from strings",
        text,
        &[
            json::Value::from(string.clone()),
            json::Value::from(string.as_str()),
            json::Value::from(&string),
            json::Value::from(Cow::Borrowed(string.as_str())),
        ],
        &[
            serde_json::Value::from(string.clone()),
            serde_json::Value::from(string.as_str()),
            serde_json::Value::from(string.as_str()),
            serde_json::Value::from(Cow::Borrowed(string.as_str())),
        ],
    );
    if let (Some(codec_number), Some(serde_number)) = (codec.as_number(), serde.as_number()) {
        same(
            "from a number",
            text,
            &json::Value::from(*codec_number),
            &serde_json::Value::from(serde_number.clone()),
        );
    }
    if let (Some(codec_map), Some(serde_map)) = (codec.as_object(), serde.as_object()) {
        same(
            "from a map",
            text,
            &json::Value::from(codec_map.clone()),
            &serde_json::Value::from(serde_map.clone()),
        );
        let tree: BTreeMap<String, json::Value> = codec_map.clone().into_iter().collect();
        same(
            "a map from a tree",
            text,
            &json::Map::from(tree),
            &serde_map
                .clone()
                .into_iter()
                .collect::<serde_json::Map<_, _>>(),
        );
    }
    same(
        "from items",
        text,
        &[
            json::Value::from(items.clone()),
            json::Value::from(items.as_slice()),
            json::Value::from(Some(string.clone())),
            json::Value::from(None::<bool>),
            json::Value::from(()),
            items.iter().cloned().collect::<json::Value>(),
        ],
        &[
            serde_json::Value::from(serde_items.clone()),
            serde_json::Value::from(serde_items.as_slice()),
            serde_json::Value::from(Some(string.clone())),
            serde_json::Value::from(None::<bool>),
            serde_json::Value::from(()),
            serde_items.iter().cloned().collect::<serde_json::Value>(),
        ],
    );
    let members: Vec<(String, u64)> = string
        .bytes()
        .rev()
        .enumerate()
        .map(|(index, byte)| ((char::from(byte % 4 + b'a')).to_string(), index as u64))
        .collect();
    same(
        "from members",
        text,
        &members.iter().cloned().collect::<json::Value>(),
        &members.iter().cloned().collect::<serde_json::Value>(),
    );
    let pairs =
        |count: usize| (0..count).map(move |index| (format!("m{}", (index * 7) % count), index));
    for count in [members.len(), 3, 80] {
        use json::CollectObject as _;
        let collected: json::Map<String, json::Value> = pairs(count)
            .map(|(key, index)| (key, json::Value::from(index)))
            .collect();
        let object = pairs(count)
            .map(|(key, index)| (key, json::Value::from(index)))
            .collect_object();
        let expected: serde_json::Map<String, serde_json::Value> = pairs(count)
            .map(|(key, index)| (key, serde_json::Value::from(index)))
            .collect();
        same("a collected map", text, &collected, &expected);
        same("a collected object", text, &object, &expected);
        let mut sized = json::Map::with_capacity(count);
        sized.extend(collected);
        same("a map with room", text, &sized, &expected);
    }
    written(text, codec, serde, &string);
}

macro_rules! write_both {
    ($text:expr, $exact:expr, $what:literal, $codec:expr, $serde:expr) => {{
        let codec = json::encode_string(&$codec);
        let serde = serde_json::to_string(&$serde).expect("serde writes it");
        assert_eq!(codec, serde, "{} of {:?}", $what, $text);
        if $exact {
            let codec = json::to_value($codec).expect("a value");
            let serde = serde_json::to_value($serde).expect("a value");
            same(concat!($what, " as a value"), $text, &codec, &serde);
        }
    }};
}

#[expect(
    clippy::too_many_lines,
    reason = "one comparison per line of the shared interface"
)]
fn written(text: &str, codec: &json::Value, serde: &serde_json::Value, string: &str) {
    let wide = serde
        .as_u64()
        .map_or(u128::MAX, |value| u128::from(value) << 64);
    let signed = serde
        .as_i64()
        .map_or(i128::MIN, |value| i128::from(value) << 64);
    let keys: BTreeSet<String> = serde
        .as_object()
        .map(|map| map.keys().cloned().collect())
        .unwrap_or_default();
    let codec_tree: BTreeMap<String, json::Value> = codec
        .as_object()
        .cloned()
        .unwrap_or_default()
        .into_iter()
        .collect();
    let serde_tree: BTreeMap<String, serde_json::Value> = serde
        .as_object()
        .cloned()
        .unwrap_or_default()
        .into_iter()
        .collect();
    let mut codec_copy = codec.clone();
    let mut serde_copy = serde.clone();
    let exact = serde_json::from_str::<serde_json::Value>(&serde.to_string())
        .ok()
        .as_ref()
        == Some(serde)
        && depth(serde) < MAX_WRAPPED_DEPTH;
    write_both!(text, exact, "a value", codec, serde);
    write_both!(text, exact, "a value by reference", &codec, &serde);
    write_both!(
        text,
        exact,
        "a value to change",
        &mut codec_copy,
        &mut serde_copy
    );
    write_both!(
        text,
        exact,
        "a boxed value",
        Box::new(codec.clone()),
        Box::new(serde.clone())
    );
    write_both!(
        text,
        exact,
        "a shared value",
        Rc::new(codec.clone()),
        serde.clone()
    );
    write_both!(
        text,
        exact,
        "an atomic value",
        Arc::new(codec.clone()),
        serde.clone()
    );
    write_both!(
        text,
        exact,
        "a borrowed value",
        Cow::Borrowed(codec),
        Cow::Borrowed(serde)
    );
    write_both!(
        text,
        exact,
        "a pair",
        (codec.clone(), string),
        (serde.clone(), string)
    );
    write_both!(text, exact, "a tree", codec_tree, serde_tree);
    write_both!(text, exact, "a set", keys.clone(), keys);
    let written = serde_json::to_string(&wide).expect("serde writes u128");
    assert_eq!(json::encode_string(&wide), written, "u128 of {text:?}");
    let written = serde_json::to_string(&signed).expect("serde writes i128");
    assert_eq!(json::encode_string(&signed), written, "i128 of {text:?}");
    write_both!(
        text,
        exact,
        "a string",
        string.to_owned(),
        string.to_owned()
    );
    write_both!(text, exact, "a str", string, string);
    write_both!(text, exact, "a bool", codec.is_null(), serde.is_null());
    write_both!(text, exact, "unit", (), ());
    write_both!(text, exact, "some", Some(string), Some(string));
    write_both!(
        text,
        exact,
        "a list",
        vec![codec.clone()],
        vec![serde.clone()]
    );
    write_both!(
        text,
        exact,
        "a slice",
        std::slice::from_ref(codec),
        std::slice::from_ref(serde)
    );
    write_both!(
        text,
        exact,
        "an array",
        [codec.clone(), json::Value::Null],
        [serde.clone(), serde_json::Value::Null]
    );
    write_both!(
        text,
        exact,
        "a path",
        PathBuf::from(string),
        PathBuf::from(string)
    );
    write_both!(
        text,
        exact,
        "a path by reference",
        std::path::Path::new(string),
        std::path::Path::new(string)
    );
    let float = serde.as_f64().unwrap_or(0.5);
    write_both!(text, exact, "f64", float, float);
    if let (Some(codec_number), Some(serde_number)) = (codec.as_number(), serde.as_number()) {
        write_both!(text, exact, "a number", *codec_number, serde_number.clone());
    }
    if let (Some(codec_map), Some(serde_map)) = (codec.as_object(), serde.as_object()) {
        write_both!(text, exact, "a map", codec_map.clone(), serde_map.clone());
    }
    let interpolated =
        json::json!({ "v": codec.clone(), "s": [string, 1, null, true, { "k": false }] });
    let expected =
        serde_json::json!({ "v": serde.clone(), "s": [string, 1, null, true, { "k": false }] });
    same("an interpolated value", text, &interpolated, &expected);
}

#[expect(
    clippy::too_many_lines,
    reason = "one comparison per line of the shared interface"
)]
fn writers(text: &str, codec: &json::Value, serde: &serde_json::Value, counts: &mut Counts) {
    let compact = serde_json::to_string(serde).expect("serde writes it");
    let pretty = serde_json::to_string_pretty(serde).expect("serde writes it");
    let mut writer = json::Writer::reusing(String::from("left over"));
    assert!(writer.is_empty(), "a reused writer starts empty");
    json::Encode::encode(codec, &mut writer);
    assert_eq!(writer.as_str(), compact, "{text:?}");
    assert_eq!(writer.len(), compact.len(), "{text:?}");
    assert!(!writer.is_empty(), "{text:?}");
    writer.truncate(1);
    assert_eq!(Some(writer.as_str()), compact.get(..1), "{text:?}");
    assert_eq!(
        json::encoded_with(|writer| json::Encode::encode(codec, writer)),
        *codec,
        "what a writer wrote of {text:?}, as a value"
    );
    assert_eq!(
        json::to_string(codec).ok().as_ref(),
        Some(&compact),
        "{text:?}"
    );
    assert_eq!(
        json::to_vec(codec).ok(),
        Some(compact.clone().into_bytes()),
        "{text:?}"
    );
    assert_eq!(
        json::to_vec_pretty(codec).ok(),
        Some(pretty.clone().into_bytes()),
        "{text:?}"
    );
    let mut out = Vec::new();
    json::to_writer(&mut out, codec).expect("a vector takes it");
    assert_eq!(out, compact.as_bytes(), "{text:?}");
    out.clear();
    json::to_writer_pretty(&mut out, codec).expect("a vector takes it");
    assert_eq!(out, pretty.as_bytes(), "{text:?}");
    if compact.contains('\\') {
        assert!(codec.unescaped_len() < compact.len(), "{text:?}");
    } else {
        assert_eq!(codec.unescaped_len(), compact.len(), "{text:?}");
    }
    for room in [codec.unescaped_len(), 0, compact.len() + 7] {
        let sized = json::encode_string_with_capacity(codec, room);
        assert_eq!(sized, compact, "{text:?}");
        assert_eq!(sized.capacity(), sized.len(), "the room left in {text:?}");
    }
    let full: &mut [u8] = &mut [];
    let failed = json::to_writer(full, codec).map(|()| compact.is_empty());
    let expected = serde_json::to_writer(&mut [][..], serde).map(|()| compact.is_empty());
    match (failed, expected) {
        (Err(codec), Err(serde)) => error(text, &codec, &serde),
        (codec, serde) => panic!("a full writer for {text:?}: {codec:?}, {serde:?}"),
    }
    let raw = json::to_raw_value(codec).expect("a raw value");
    let serde_raw = serde_json::value::to_raw_value(serde).expect("a raw value");
    same("a raw value", text, &raw, &serde_raw);
    assert_eq!(raw.to_string(), serde_raw.to_string(), "{text:?}");
    assert_eq!(json::encode_string(&raw), compact, "{text:?}");
    let trimmed = text.trim_matches([' ', '\n', '\t', '\r']);
    if trimmed.len() == text.len() {
        let kept = json::RawValue::from_string(text.to_owned());
        let serde_kept = serde_json::value::RawValue::from_string(text.to_owned());
        same(
            "a raw value from a string",
            text,
            &kept.map_err(|error| error.to_string()),
            &serde_kept.map_err(|error| error.to_string()),
        );
    }
    let mut backwards = String::new();
    reversed(codec, &mut backwards);
    let backwards = json::RawValue::from_string(backwards).expect("the codec's own text");
    assert_eq!(json::encode_sorted(&*backwards), compact, "{text:?}");
    let canonical = json::CanonicalJson::of(&*backwards);
    assert_eq!(canonical.json(), compact, "{text:?}");
    assert_eq!(canonical.is_null(), serde.is_null(), "{text:?}");
    assert_eq!(
        format!("{canonical:?}"),
        "CanonicalJson(..)",
        "it names no content"
    );
    let parsed = json::CanonicalJson::parse(text).expect("a value's text");
    assert_eq!(parsed, canonical, "{text:?}");
    assert_eq!(json::encode_string(&parsed), compact, "{text:?}");
    let read: json::CanonicalJson = json::from_str(text).expect("a value's text");
    assert_eq!(read, canonical, "{text:?}");
    let exact = serde_json::from_str::<serde_json::Value>(&compact)
        .ok()
        .as_ref()
        == Some(serde);
    if exact {
        assert_eq!(read.decode::<json::Value>().as_ref(), Ok(codec), "{text:?}");
    }
    assert_eq!(json::CanonicalJson::default(), json::CanonicalJson::null());
    assert_eq!(json::CanonicalJson::null().json(), "null");
    if compact.contains('{') {
        counts.reach("sorted-written");
    }
}

fn reversed(value: &json::Value, out: &mut String) {
    match value {
        json::Value::Array(items) => {
            out.push('[');
            for (index, item) in items.iter().enumerate() {
                if index > 0 {
                    out.push(',');
                }
                reversed(item, out);
            }
            out.push(']');
        }
        json::Value::Object(map) => {
            out.push('{');
            for (index, (key, member)) in map.iter().rev().enumerate() {
                if index > 0 {
                    out.push(',');
                }
                out.push_str(&json::encode_string(key));
                out.push(':');
                reversed(member, out);
            }
            out.push('}');
        }
        scalar => out.push_str(&json::encode_string(scalar)),
    }
}

fn tied<T: json::Decode + json::Encode>(
    what: &str,
    text: &str,
    value: &json::Value,
    walked: &Result<String, String>,
) {
    if crate::holds_float(value) {
        return;
    }
    let written = json::encode_string(value);
    let read = json::from_str::<T>(&written).map(|read| json::encode_string(&read));
    match (walked, &read) {
        (Ok(walked), Ok(read)) => {
            assert_eq!(walked, read, "{what}, walked and read, of {text:?}");
        }
        (Err(_), Err(_)) => {}
        _ => panic!("{what} of {text:?}: walked {walked:?}, read from its text {read:?}"),
    }
}

macro_rules! through {
    ($text:ident, $codec:ident, $serde:ident, $counts:ident: $($ty:ty),*) => {
        $(
            let codec = json::from_value::<$ty>($codec.clone());
            let by_ref = json::from_value_ref::<$ty>($codec);
            let serde = serde_json::from_value::<$ty>($serde.clone());
            match (&codec, &serde) {
                (Err(codec), Err(serde)) => error($text, codec, serde),
                (Ok(_), Ok(_)) => $counts.reach("value-typed"),
                _ => {}
            }
            let codec = codec.map(|value| json::encode_string(&value));
            let by_ref = by_ref.map(|value| json::encode_string(&value));
            tied::<$ty>(
                concat!("a value read as ", stringify!($ty)),
                $text,
                $codec,
                &codec.as_ref().map(Clone::clone).map_err(ToString::to_string),
            );
            let serde = serde.map(|value| serde_json::to_string(&value).expect("it writes"));
            same(
                concat!("a value read as ", stringify!($ty)),
                $text,
                &codec.map_err(|error| error.to_string()),
                &serde.as_ref().map_err(ToString::to_string),
            );
            same(
                concat!("a borrowed value read as ", stringify!($ty)),
                $text,
                &by_ref.map_err(|error| error.to_string()),
                &serde.map_err(|error| error.to_string()),
            );
        )*
    };
}

fn through_value(text: &str, codec: &json::Value, serde: &serde_json::Value, counts: &mut Counts) {
    through!(text, codec, serde, counts: u8, u64, i32, i64, f32, f64, bool, char, (), String);
    through!(text, codec, serde, counts: Option<String>, Vec<u64>, Vec<Option<f64>>, Vec<String>);
    through!(text, codec, serde, counts: [i64; 2], (u64, String), (bool, Option<u8>), u128, i128);
    through!(text, codec, serde, counts: BTreeMap<String, u64>, BTreeMap<String, Vec<bool>>);
    through!(text, codec, serde, counts: BTreeMap<String, BTreeMap<String, bool>>);
    through!(text, codec, serde, counts: BTreeSet<String>, Box<str>, PathBuf, Box<u64>);
    let read = json::from_value::<json::Value>(codec.clone()).expect("a value reads as one");
    assert_eq!(&read, codec, "{text:?}");
    let read = json::from_value_ref::<json::Value>(codec).expect("a value reads as one");
    assert_eq!(&read, codec, "{text:?}");
    if let Some(map) = codec.as_object() {
        let read = json::from_value::<json::Map<String, json::Value>>(codec.clone());
        assert_eq!(read.as_ref(), Ok(map), "{text:?}");
    }
    let read = json::from_value::<json::Number>(codec.clone()).map(|number| number.to_string());
    let expected = serde_json::from_value::<serde_json::Number>(serde.clone());
    same(
        "a value read as a number",
        text,
        &read.map_err(|error| error.to_string()),
        &expected
            .map(|number| number.to_string())
            .map_err(|error| error.to_string()),
    );
}

fn reads(text: &str, counts: &mut Counts) {
    let expected =
        serde_json::from_str::<serde_json::Value>(text).map_err(|error| error.to_string());
    let parsed = text.parse::<json::Value>();
    let sliced = json::from_slice::<json::Value>(text.as_bytes());
    let streamed = json::from_reader::<_, json::Value>(text.as_bytes());
    let from_str = json::from_str::<json::Value>(text);
    if from_str
        .as_ref()
        .is_err_and(|error| error.repeated_key().is_some())
    {
        return;
    }
    for read in [parsed, sliced, streamed] {
        same(
            "a value read another way",
            text,
            &read
                .map(|value| json::encode_string(&value))
                .map_err(|error| error.to_string()),
            &expected.as_ref().map(ToString::to_string),
        );
    }
    let mut cut = text.as_bytes().to_vec();
    if cut.len() > 1 {
        cut.insert(cut.len() / 2, 0xff);
        let codec = json::from_slice::<json::Value>(&cut).map_err(|error| error.to_string());
        let message = codec.expect_err("bytes that are not UTF-8");
        let at = message.starts_with("invalid unicode code point");
        assert!(at, "{message} for the bytes of {text:?}");
        counts.reach("bytes-refused");
    }
    let failing = json::from_reader::<_, json::Value>(Failing);
    let expected = serde_json::from_reader::<_, serde_json::Value>(Failing);
    match (failing, expected) {
        (Err(codec), Err(serde)) => error(text, &codec, &serde),
        (codec, serde) => panic!("a failing reader: {codec:?}, {serde:?}"),
    }
}

struct Failing;

impl std::io::Read for Failing {
    fn read(&mut self, _: &mut [u8]) -> std::io::Result<usize> {
        Err(std::io::Error::other("the reader fails"))
    }
}

pub fn repeated_detail(text: &str, codec: &json::Error) {
    let Some(key) = codec.repeated_key() else {
        return;
    };
    let plain = (1..=64).contains(&key.len())
        && key
            .bytes()
            .all(|byte| byte.is_ascii_alphanumeric() || byte == b'_' || byte == b'-');
    let named = if plain {
        format!(" `{key}`")
    } else {
        String::new()
    };
    let (line, column) = (codec.line(), codec.column());
    let expected = match codec.byte_offset() {
        Some(offset) => {
            format!("(repeated key{named} at byte {offset}, line {line} column {column})")
        }
        None => format!("({:?} at line {line} column {column})", codec.classify()),
    };
    assert_eq!(codec.redacted_detail(), expected, "{text:?}");
}

pub fn error(text: &str, codec: &json::Error, serde: &serde_json::Error) {
    assert_eq!(codec.to_string(), serde.to_string(), "{text:?}");
    same("an error", text, codec, serde);
    same(
        "an error's class",
        text,
        &codec.classify(),
        &serde.classify(),
    );
    same(
        "an error's category",
        text,
        &codec.category(),
        &serde.classify(),
    );
    mirror!(text, codec, serde, |e|
        "an error's kinds" => (e.is_syntax(), e.is_data(), e.is_eof(), e.is_io()),
        "an error's position" => (e.line(), e.column()),
    );
    assert_eq!(
        codec.offset(),
        None,
        "a located error has no offset in flight"
    );
    if let Some(at) = codec.byte_offset() {
        let before = text.as_bytes().get(..at).expect("an offset in the text");
        let line = before.split(|byte| *byte == b'\n').count();
        let column = before
            .iter()
            .rev()
            .take_while(|byte| **byte != b'\n')
            .count();
        assert_eq!((line, column), (codec.line(), codec.column()), "{text:?}");
    } else {
        assert!(
            codec.line() == 0 || codec.is_data(),
            "an unlocated error in {text:?}"
        );
    }
    if codec.repeated_key().is_some() {
        return repeated_detail(text, codec);
    }
    let detail = codec.redacted_detail();
    let expected = format!(
        "({:?} at line {} column {})",
        codec.classify(),
        codec.line(),
        codec.column()
    );
    assert_eq!(detail, expected, "{text:?}");
}

const NAME_LISTS: [&[&str]; 4] = [&[], &["a"], &["a", "b"], &["a", "b", "c"]];

#[expect(
    clippy::too_many_lines,
    reason = "one comparison per line of the shared interface"
)]
fn made_errors(text: &str, line: usize, column: usize) {
    let name = text.get(..text.len().min(8)).unwrap_or("x");
    let made = |codec: json::Error, serde: serde_json::Error| error(text, &codec, &serde);
    let placed = json::Error::custom("a failure in flight").at(column);
    assert_eq!(placed.offset(), Some(column), "{text:?}");
    for expected in NAME_LISTS {
        made(
            json::Error::unknown_field(name, expected),
            serde_json::Error::unknown_field(name, expected),
        );
        made(
            json::Error::unknown_variant(name, expected),
            serde_json::Error::unknown_variant(name, expected),
        );
    }
    let positioned = format!("{name} at line {line} column {column}");
    for message in [
        name,
        positioned.as_str(),
        "x at line 1 column",
        "y at line 2 column 3x",
    ] {
        made(
            json::Error::custom(message),
            serde_json::Error::custom(message),
        );
    }
    made(
        json::Error::missing_field(name),
        serde_json::Error::custom(format_args!("missing field `{name}`")),
    );
    made(
        json::Error::duplicate_field(name),
        serde_json::Error::custom(format_args!("duplicate field `{name}`")),
    );
    made(
        json::Error::invalid_length(line, name),
        serde_json::Error::invalid_length(line, &name),
    );
    let (line_number, column_number) = (
        u64::try_from(line).unwrap_or_default(),
        i64::try_from(column).unwrap_or_default(),
    );
    let float = f64::from_bits(column_number.cast_unsigned() * 0x0010_0000_0000_0001);
    let unexpected = [
        (
            json::Unexpected::Bool(line.is_multiple_of(2)),
            serde::de::Unexpected::Bool(line.is_multiple_of(2)),
        ),
        (
            json::Unexpected::Unsigned(line_number),
            serde::de::Unexpected::Unsigned(line_number),
        ),
        (
            json::Unexpected::Signed(-column_number),
            serde::de::Unexpected::Signed(-column_number),
        ),
        (
            json::Unexpected::Float(float),
            serde::de::Unexpected::Float(float),
        ),
        (
            json::Unexpected::Float(f64::NAN),
            serde::de::Unexpected::Float(f64::NAN),
        ),
        (
            json::Unexpected::Str(name),
            serde::de::Unexpected::Str(name),
        ),
        (json::Unexpected::Null, serde::de::Unexpected::Unit),
        (json::Unexpected::Seq, serde::de::Unexpected::Seq),
        (json::Unexpected::Map, serde::de::Unexpected::Map),
        (
            json::Unexpected::Other(name),
            serde::de::Unexpected::Other(name),
        ),
    ];
    for (codec, serde) in unexpected {
        made(
            json::Error::invalid_type(codec, name),
            serde_json::Error::invalid_type(serde, &name),
        );
        made(
            json::Error::invalid_value(codec, name),
            serde_json::Error::invalid_value(serde, &name),
        );
    }
    let io = json::Error::io("the reader fails");
    let expected = serde_json::Error::io(std::io::Error::other("the reader fails"));
    error(text, &io, &expected);
}
