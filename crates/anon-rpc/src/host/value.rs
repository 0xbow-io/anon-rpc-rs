/// A host value delivered to a worker as its `config` (§7.1): the subset of
/// structured clone that anon-rpc supports. The worker receives a copy.
#[derive(Clone, Debug, PartialEq)]
pub enum Value {
    /// `null`.
    Null,
    /// A boolean.
    Bool(bool),
    /// A finite number. A worker given a non-finite number fails with
    /// [`ErrorCode::Unsupported`](crate::ErrorCode::Unsupported).
    Number(f64),
    /// A string.
    String(String),
    /// Bytes, delivered as a `Uint8Array`.
    Bytes(Vec<u8>),
    /// An array.
    Array(Vec<Value>),
    /// Entries in insertion order, delivered as a plain object.
    Map(Vec<(String, Value)>),
}

impl Value {
    /// Whether every number in the value is finite.
    pub(crate) fn is_finite(&self) -> bool {
        match self {
            Value::Number(n) => n.is_finite(),
            Value::Array(items) => items.iter().all(Value::is_finite),
            Value::Map(entries) => entries.iter().all(|(_, value)| value.is_finite()),
            Value::Null | Value::Bool(_) | Value::String(_) | Value::Bytes(_) => true,
        }
    }
}
