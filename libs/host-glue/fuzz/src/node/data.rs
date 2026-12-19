#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Data {
    Undefined,
    Null,
    Bool(bool),
    Number(i64),
    Text(String),
    Bytes(Vec<u8>),
    Words(Vec<u8>),
    Object(Vec<(String, Data)>),
    External,
    Promise(usize),
    Error(String, String),
}

impl Data {
    pub fn kind(&self) -> i32 {
        match self {
            Self::Undefined => 0,
            Self::Null => 1,
            Self::Bool(_) => 2,
            Self::Number(_) => 3,
            Self::Text(_) => 4,
            Self::External => 8,
            _ => 6,
        }
    }

    pub fn changed(&self) -> Self {
        match self {
            Self::Bool(value) => Self::Bool(!value),
            Self::Number(value) => Self::Number(value ^ 1),
            Self::Text(text) => Self::Text(format!("{text}\0")),
            Self::Bytes(bytes) => Self::Bytes([bytes.as_slice(), &[0]].concat()),
            Self::Undefined => Self::Null,
            _ => Self::Undefined,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Settled {
    pub resolved: bool,
    pub value: Data,
}
