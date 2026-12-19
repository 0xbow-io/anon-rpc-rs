use serde::Serialize;
use serde::de::DeserializeOwned;

use crate::error::{Error, Result};
use crate::read::Parser;
use crate::ser::Writer;

pub fn decode<T: DeserializeOwned>(parser: &mut Parser<'_>) -> Result<T> {
    parser.peek();
    let text = parser.raw_value()?;
    serde_json::from_str(&text).map_err(|error| {
        let message = error.to_string();
        let message = match message.rfind(" at line ") {
            Some(end) if error.line() != 0 => message.get(..end).unwrap_or(&message),
            _ => &message,
        };
        parser.fix(Error::custom(message))
    })
}

pub fn encode<T: Serialize + ?Sized>(value: &T, writer: &mut Writer) {
    match serde_json::to_string(value) {
        Ok(text) => writer.raw(&text),
        Err(_) => writer.null(),
    }
}
