use crate::{Decode, Encode, Parser, Value, Writer};

#[derive(Clone, PartialEq, Eq, Hash)]
pub struct CanonicalJson {
    json: Box<str>,
}

impl CanonicalJson {
    #[must_use]
    pub fn null() -> Self {
        Self {
            json: "null".into(),
        }
    }

    #[must_use]
    pub fn of<T: Encode + ?Sized>(value: &T) -> Self {
        Self {
            json: crate::encode_sorted(value).into_boxed_str(),
        }
    }

    pub fn parse(text: &str) -> crate::Result<Self> {
        crate::from_str::<Value>(text).map(|value| Self::of(&value))
    }

    pub fn decode<T: Decode>(&self) -> crate::Result<T> {
        crate::from_str(&self.json)
    }

    #[must_use]
    pub fn json(&self) -> &str {
        &self.json
    }

    #[must_use]
    pub fn is_null(&self) -> bool {
        &*self.json == "null"
    }
}

impl Default for CanonicalJson {
    fn default() -> Self {
        Self::null()
    }
}

impl Encode for CanonicalJson {
    fn encode(&self, writer: &mut Writer) {
        writer.raw(&self.json);
    }
}

impl Decode for CanonicalJson {
    fn decode(parser: &mut Parser<'_>) -> crate::Result<Self> {
        Value::decode(parser).map(|value| Self {
            json: crate::encode_string(&value).into_boxed_str(),
        })
    }
}

impl std::fmt::Debug for CanonicalJson {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str("CanonicalJson(..)")
    }
}
