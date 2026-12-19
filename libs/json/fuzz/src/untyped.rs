use json::RawValue;

use crate::counts::Counts;
use crate::{Outcome, agree};

pub fn check(text: &str, counts: &mut Counts) {
    let serde_value = serde_json::from_str::<serde_json::Value>(text);
    let codec_value = json::from_str::<json::Value>(text);
    crate::api::check(text, &codec_value, &serde_value, counts);
    let values = codec_value.as_ref().ok().zip(serde_value.as_ref().ok());
    crate::shapes::check(text, values, counts);
    let serde = Outcome::of(serde_value, ToString::to_string);
    let repeats = codec_value
        .as_ref()
        .err()
        .and_then(json::Error::repeated_key)
        .is_some();
    if let Err(error) = &codec_value {
        crate::api::repeated_detail(text, error);
    }
    let codec = Outcome::of(codec_value, json::encode_string);
    counts.absorb(&format!("{codec:?}"));
    if repeats {
        repeated(text, &codec, counts);
    } else {
        compare("a value", text, &codec, &serde);
        classify(&serde, counts);
        plant(text, &codec, &serde, counts);
        let checked = Outcome::of(json::check(text), |()| String::new());
        let expected = match &serde {
            Outcome::Read(_) => Outcome::Read(String::new()),
            refused @ Outcome::Refused(_) => refused.clone(),
        };
        compare("a checked value", text, &checked, &expected);
    }
    passed_over(text, counts);
    if let Ok(value) = json::from_str::<json::Value>(text) {
        round_trip(text, &value, counts);
    }
}

pub fn compare(what: &str, text: &str, codec: &Outcome, serde: &Outcome) {
    if let Err(difference) = agree(codec, serde) {
        panic!("{what} {text:?}: {difference}");
    }
}

fn repeated(text: &str, codec: &Outcome, counts: &mut Counts) {
    counts.reach("repeated-key");
    assert!(text.matches(':').count() >= 2, "{text:?} repeats no key");
    let checked = Outcome::of(json::check(text), |()| String::new());
    compare("a repeated key", text, &checked, codec);
}

fn passed_over(text: &str, counts: &mut Counts) {
    let serde = serde_json::from_str::<&serde_json::value::RawValue>(text);
    let serde = Outcome::of(serde, |raw| raw.get().to_owned());
    let codec = json::from_str::<json::de::IgnoredAny>(text);
    let codec = Outcome::of(codec, |_| {
        text.trim_matches([' ', '\n', '\t', '\r']).to_owned()
    });
    compare("a value passed over", text, &codec, &serde);
    let raw = json::from_str::<RawValue>(text);
    let raw = Outcome::of(raw, |raw| raw.get().to_owned());
    if let (Outcome::Read(_), Outcome::Read(_)) = (&raw, &serde) {
        compare("raw text", text, &raw, &serde);
    }
    let span = Outcome::of(json::RawSpan::read(text), |span| span.get().to_owned());
    compare("a raw span", text, &span, &serde);
    members(text);
    let texts = |raws: &[&str]| raws.join(" ");
    let codec = json::from_str::<Vec<RawValue>>(text);
    let codec = Outcome::of(codec, |raws| {
        texts(&raws.iter().map(RawValue::get).collect::<Vec<_>>())
    });
    let serde = serde_json::from_str::<Vec<&serde_json::value::RawValue>>(text);
    let serde = Outcome::of(serde, |raws| {
        texts(&raws.iter().map(|raw| raw.get()).collect::<Vec<_>>())
    });
    compare("raw elements", text, &codec, &serde);
    if matches!(serde, Outcome::Read(_)) {
        let value = json::from_str::<json::Value>(text);
        if let Err(error) = value {
            counts.reach(if error.repeated_key().is_some() {
                "repeat-in-skipped"
            } else {
                "deep-skipped"
            });
        }
    }
}

fn members(text: &str) {
    let read = json::RawMembers::read(text);
    let object = serde_json::from_str::<&serde_json::value::RawValue>(text)
        .is_ok_and(|raw| raw.get().starts_with('{'));
    let value = json::from_str::<json::Value>(text);
    match &read {
        Ok(_) => assert!(object, "members of {text:?}"),
        Err(error) if error.repeated_key().is_some() => {
            assert!(value.is_err(), "a repeated key in {text:?}");
        }
        Err(_) => assert!(!object, "members of {text:?}"),
    }
    let (Ok(read), Ok(json::Value::Object(object))) = (read, value) else {
        return;
    };
    assert_eq!(object.len(), read.len(), "members of {text:?}");
    for (name, value) in &object {
        let span = read.get(name).expect("a member the value holds");
        let again = json::from_str::<json::Value>(span.get()).expect("a member's text reads");
        assert_eq!(&again, value, "member {name:?} of {text:?}");
    }
}

fn round_trip(text: &str, value: &json::Value, counts: &mut Counts) {
    let written = json::encode_string(value);
    let again = json::from_str::<json::Value>(&written).expect("the codec reads its own text");
    let first: serde_json::Value = serde_json::from_str(text).expect("serde reads the text");
    let serde: serde_json::Value = serde_json::from_str(&written).expect("serde reads the text");
    assert_eq!(json::encode_string(&again), serde.to_string(), "{text:?}");
    assert_eq!(again == *value, serde == first, "{text:?}");
    counts.reach(if serde == first {
        "round-trip"
    } else {
        "float-moved"
    });
    let pretty = json::to_string_pretty(value).expect("a value has a pretty text");
    let expected = serde_json::to_string_pretty(&serde).expect("serde writes it");
    let pretty_again = json::to_string_pretty(&again).expect("a value has a pretty text");
    assert_eq!(pretty_again, expected, "{text:?}");
    if serde == first {
        assert_eq!(pretty, expected, "{text:?}");
    }
    assert!(value.unescaped_len() <= written.len());
}

fn classify(serde: &Outcome, counts: &mut Counts) {
    let message = match serde {
        Outcome::Read(written) => {
            counts.reach("value-read");
            for (mark, class) in [
                ("\\", "escape-read"),
                (".", "float-read"),
                ("-", "negative-read"),
            ] {
                if written.contains(mark) {
                    counts.reach(class);
                }
            }
            return;
        }
        Outcome::Refused(message) => message,
    };
    counts.reach("value-refused");
    for (start, class) in [
        ("recursion limit", "too-deep"),
        ("EOF", "eof"),
        ("trailing characters", "trailing"),
        ("invalid escape", "bad-escape"),
        ("lone leading surrogate", "lone-surrogate"),
        ("control character", "control-character"),
        ("invalid number", "bad-number"),
        ("number out of range", "number-out-of-range"),
    ] {
        if message.starts_with(start) {
            counts.reach(class);
        }
    }
}

fn plant(text: &str, codec: &Outcome, serde: &Outcome, counts: &mut Counts) {
    let mut canary = |name, planted: Option<Outcome>| {
        counts.canary(name, planted.map(|planted| agree(&planted, serde)));
    };
    match codec {
        Outcome::Refused(message) => {
            let moved = message.rsplit_once(' ').and_then(|(start, column)| {
                let column: usize = column.parse().ok()?;
                Some(Outcome::Refused(format!("{start} {}", column + 1)))
            });
            canary("position-off-by-one", moved);
            canary("refusal-missed", Some(Outcome::Read(text.to_owned())));
            let deep = message.starts_with("recursion limit");
            canary(
                "depth-unbounded",
                deep.then(|| Outcome::Read(text.to_owned())),
            );
            let trailing = message.starts_with("trailing characters");
            let first = (0..text.len()).rev().find_map(|end| {
                let value = text.get(..end).filter(|_| trailing)?;
                let value = serde_json::from_str::<serde_json::Value>(value).ok()?;
                Some(Outcome::Read(value.to_string()))
            });
            canary("trailing-ignored", first);
        }
        Outcome::Read(written) => {
            canary("value-refused", Some(Outcome::Refused(String::new())));
            let digit = written.find(|byte: char| byte.is_ascii_digit());
            canary(
                "number-changed",
                digit.map(|at| {
                    let mut changed = written.clone();
                    let old = &written[at..=at];
                    changed.replace_range(at..=at, if old == "7" { "8" } else { "7" });
                    Outcome::Read(changed)
                }),
            );
            let escaped = written.contains("\\n");
            canary(
                "escape-unwritten",
                escaped.then(|| Outcome::Read(written.replacen("\\n", "\n", 1))),
            );
        }
    }
}
