#[derive(Clone, Debug, PartialEq)]
pub enum Value {
    Undefined,
    Null,
    Bool(bool),
    Number(f64),
    String(String),
    Bytes(Vec<u8>),
    ArrayBuffer(Vec<u8>),
    Array(Vec<Value>),
    Map(Vec<(String, Value)>),
}
