mod api;
mod counts;
mod numbers;
mod shapes;
mod text;
mod typed;
mod untyped;

pub use counts::{CANARIES, CLASSES, Counts};
pub use text::MAX_INPUT_BYTES;

#[derive(Clone, Debug, PartialEq, Eq)]
enum Outcome {
    Read(String),
    Refused(String),
}

impl Outcome {
    fn of<T>(read: Result<T, impl ToString>, write: impl FnOnce(&T) -> String) -> Self {
        match read {
            Ok(value) => Self::Read(write(&value)),
            Err(error) => Self::Refused(error.to_string()),
        }
    }
}

fn holds_float(value: &json::Value) -> bool {
    match value {
        json::Value::Number(number) => number.is_f64(),
        json::Value::Array(elements) => elements.iter().any(holds_float),
        json::Value::Object(entries) => entries.values().any(holds_float),
        json::Value::Null | json::Value::Bool(_) | json::Value::String(_) => false,
    }
}

fn agree(codec: &Outcome, serde: &Outcome) -> Result<(), String> {
    if codec == serde {
        return Ok(());
    }
    Err(format!("the codec {codec:?}, serde_json {serde:?}"))
}

pub fn check(data: &[u8], counts: &mut Counts) {
    let Some((&kind, rest)) = data.split_first() else {
        return;
    };
    if kind % 8 == 7 {
        numbers::check(rest, counts);
    } else {
        let text = text::generate(rest, kind);
        untyped::check(&text, counts);
        typed::check(&text, counts);
    }
    counts.inputs += 1;
}
