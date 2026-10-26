/// A plain value (SPEC §9.4): what a worker receives as its `config` (§7.1)
/// and as a forwarded fetch-init entry (§9.1). The worker receives a copy.
#[derive(Clone, Debug, PartialEq)]
pub enum Value {
    /// `undefined`.
    Undefined,
    /// `null`.
    Null,
    /// A boolean.
    Bool(bool),
    /// A number, delivered exactly: `NaN`, the infinities and `-0` included.
    Number(f64),
    /// A string.
    String(String),
    /// Bytes, delivered as a `Uint8Array`.
    Bytes(Vec<u8>),
    /// Bytes, delivered as an `ArrayBuffer`.
    ArrayBuffer(Vec<u8>),
    /// An array.
    Array(Vec<Value>),
    /// Entries in insertion order, delivered as a plain object.
    Map(Vec<(String, Value)>),
}
