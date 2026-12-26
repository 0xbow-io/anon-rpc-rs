use crate::error::{Error, Syntax, Unexpected};
use crate::map;
use crate::number::Num;
use crate::stack::{Stack, TREE_INLINE};
use crate::value::Value;

enum Frame {
    Array(std::vec::IntoIter<Value>),
    Object(map::IntoIter),
    Entries(std::vec::IntoIter<(String, Value)>),
}

enum Node<'a> {
    Value(Value),
    Entries(Vec<(String, Value)>),
    Lent(&'a Value),
}

pub(crate) struct Tree<'a> {
    stack: Stack<Frame, TREE_INLINE>,
    current: Option<Node<'a>>,
}

impl<'a> Tree<'a> {
    #[inline]
    pub(crate) fn new(value: Value) -> Self {
        Self {
            stack: Stack::default(),
            current: Some(Node::Value(value)),
        }
    }

    #[inline]
    pub(crate) fn lent(value: &'a Value) -> Self {
        Self {
            stack: Stack::default(),
            current: Some(Node::Lent(value)),
        }
    }

    #[inline]
    fn own(&mut self) {
        if let Some(Node::Lent(value)) = self.current {
            self.current = Some(Node::Value(lent_clone(value)));
        }
    }

    pub(crate) fn of_entries(entries: Vec<(String, Value)>) -> Self {
        Self {
            stack: Stack::default(),
            current: Some(Node::Entries(entries)),
        }
    }

    #[inline]
    pub(crate) fn holds_nothing(&self) -> bool {
        self.current.is_none() && self.stack.holds_nothing()
    }

    fn current_value(&self) -> Option<&Value> {
        match self.current.as_ref()? {
            Node::Value(value) => Some(value),
            Node::Lent(value) => Some(value),
            Node::Entries(_) => None,
        }
    }

    #[inline]
    pub(crate) fn peek(&self) -> Option<u8> {
        if let Some(Node::Entries(_)) = self.current {
            return Some(b'{');
        }
        Some(match self.current_value()? {
            Value::Null => b'n',
            Value::Bool(true) => b't',
            Value::Bool(false) => b'f',
            Value::Number(number) => match number.num() {
                Num::I64(_) => b'-',
                Num::F64(value) if value.is_sign_negative() => b'-',
                Num::U64(_) | Num::F64(_) => b'0',
            },
            Value::String(_) => b'"',
            Value::Array(_) => b'[',
            Value::Object(_) => b'{',
        })
    }

    pub(crate) fn take_value(&mut self) -> Value {
        match self.current.take() {
            Some(Node::Value(value)) => value,
            Some(Node::Lent(value)) => lent_clone(value),
            Some(Node::Entries(entries)) => {
                let count = entries.len();
                let object: map::Map<String, Value> = entries.into_iter().collect();
                assert_eq!(
                    object.len(),
                    count,
                    "a flattened object's entries repeat a key"
                );
                Value::Object(object)
            }
            None => Value::Null,
        }
    }

    #[inline]
    pub(crate) fn take(&mut self) {
        drop(self.current.take());
    }

    #[inline]
    fn take_scalar(&mut self) {
        assert!(
            matches!(
                self.current,
                Some(
                    Node::Value(Value::Null | Value::Bool(_) | Value::Number(_))
                        | Node::Lent(Value::Null | Value::Bool(_) | Value::Number(_))
                )
            ),
            "a scalar take of a value that holds a heap"
        );
        std::mem::forget(self.current.take());
    }

    #[inline]
    pub(crate) fn take_string(&mut self) -> String {
        match self.current.take() {
            Some(Node::Value(Value::String(text))) => text,
            Some(Node::Lent(Value::String(text))) => text.clone(),
            _ => String::new(),
        }
    }

    pub(crate) fn take_number(&mut self) -> Num {
        let number = match self.current_value() {
            Some(Value::Number(number)) => number.num(),
            _ => Num::U64(0),
        };
        self.take();
        number
    }

    #[inline]
    pub(crate) fn take_if_string(&mut self) -> Option<String> {
        let Some(Node::Value(Value::String(text))) = &mut self.current else {
            return None;
        };
        let text = std::mem::take(text);
        std::mem::forget(self.current.take());
        Some(text)
    }

    #[inline]
    pub(crate) fn take_if_unsigned(&mut self, max: u64) -> Option<u64> {
        let Some(Node::Value(Value::Number(number))) = &self.current else {
            return None;
        };
        let Num::U64(value) = number.num() else {
            return None;
        };
        if value > max {
            return None;
        }
        self.take_scalar();
        Some(value)
    }

    #[inline]
    pub(crate) fn take_if_null(&mut self) -> bool {
        let null = matches!(
            self.current,
            Some(Node::Value(Value::Null) | Node::Lent(Value::Null))
        );
        if null {
            self.take_scalar();
        }
        null
    }

    #[inline]
    pub(crate) fn take_if_bool(&mut self) -> Option<bool> {
        let Some(Node::Value(Value::Bool(value))) = self.current else {
            return None;
        };
        self.take_scalar();
        Some(value)
    }

    #[inline]
    pub(crate) fn take_array(&mut self) -> Option<Vec<Value>> {
        match self.current.take() {
            Some(Node::Value(Value::Array(values))) => Some(values),
            Some(Node::Lent(Value::Array(values))) => Some(lent_clone_array(values)),
            other => {
                self.current = other;
                None
            }
        }
    }

    #[inline]
    pub(crate) fn array_len(&self) -> Option<usize> {
        match self.current_value()? {
            Value::Array(values) => Some(values.len()),
            _ => None,
        }
    }

    pub(crate) fn object_len(&self) -> Option<usize> {
        match self.current.as_ref()? {
            Node::Entries(entries) => Some(entries.len()),
            Node::Value(Value::Object(map)) | Node::Lent(Value::Object(map)) => Some(map.len()),
            Node::Value(_) | Node::Lent(_) => None,
        }
    }

    pub(crate) fn take_entry(&mut self, key: &str) -> Option<Value> {
        self.own();
        match self.current.as_mut()? {
            Node::Value(Value::Object(map)) => map.remove(key),
            Node::Entries(entries) => {
                let index = entries.iter().position(|(name, _)| name == key)?;
                Some(entries.remove(index).1)
            }
            Node::Value(_) | Node::Lent(_) => None,
        }
    }

    #[inline]
    pub(crate) fn take_object(&mut self) -> Option<map::Map<String, Value>> {
        match self.current.take() {
            Some(Node::Value(Value::Object(map))) => Some(map),
            Some(Node::Lent(Value::Object(map))) => Some(lent_clone_map(map)),
            other => {
                self.current = other;
                None
            }
        }
    }

    #[inline]
    pub(crate) fn take_if_small_object(&mut self) -> Option<Vec<(String, Value)>> {
        let Some(Node::Value(Value::Object(map))) = &mut self.current else {
            return None;
        };
        let entries = map.take_small()?;
        std::mem::forget(self.current.take());
        Some(entries)
    }

    #[inline]
    pub(crate) fn take_if_small_lent_object(&mut self) -> Option<&'a [(String, Value)]> {
        let Some(Node::Lent(value)) = &self.current else {
            return None;
        };
        let value: &'a Value = value;
        let Value::Object(map) = value else {
            return None;
        };
        let entries = map.as_small()?;
        self.current = None;
        Some(entries)
    }

    #[inline]
    pub(crate) fn replace(&mut self, value: Value) {
        self.current = Some(Node::Value(value));
    }

    pub(crate) fn enter(&mut self) -> Result<(), Error> {
        if self.stack.is_full() {
            return Err(Error::syntax(Syntax::RecursionLimitExceeded, 0));
        }
        self.own();
        let frame = match self.current.take() {
            Some(Node::Value(Value::Array(values))) => Frame::Array(values.into_iter()),
            Some(Node::Value(Value::Object(map))) => Frame::Object(map.into_iter()),
            Some(Node::Entries(entries)) => Frame::Entries(entries.into_iter()),
            other => {
                self.current = other;
                return Err(Error::custom("a value that is no container was entered"));
            }
        };
        self.stack.push(frame);
        Ok(())
    }

    pub(crate) fn leave(&mut self) {
        let closed = self.stack.pop();
        assert!(closed.is_some(), "left a container that was not entered");
    }

    #[inline]
    pub(crate) fn next_key(&mut self) -> Option<String> {
        match self.stack.last_mut()? {
            Frame::Object(entries) => {
                let (key, value) = entries.next()?;
                self.current = Some(Node::Value(value));
                Some(key)
            }
            Frame::Entries(entries) => {
                let (key, value) = entries.next()?;
                self.current = Some(Node::Value(value));
                Some(key)
            }
            Frame::Array(_) => None,
        }
    }

    #[inline]
    pub(crate) fn next_element(&mut self) -> bool {
        match self.stack.last_mut() {
            Some(Frame::Array(values)) => match values.next() {
                Some(value) => {
                    self.current = Some(Node::Value(value));
                    true
                }
                None => false,
            },
            _ => false,
        }
    }

    pub(crate) fn invalid_type(&mut self, expected: &str) -> Error {
        let value = self.take_value();
        Error::invalid_type(unexpected(&value), expected)
    }
}

#[cold]
#[inline(never)]
fn lent_clone(value: &Value) -> Value {
    value.clone()
}

#[cold]
#[inline(never)]
fn lent_clone_array(values: &[Value]) -> Vec<Value> {
    values.to_vec()
}

#[cold]
#[inline(never)]
fn lent_clone_map(map: &map::Map<String, Value>) -> map::Map<String, Value> {
    map.clone()
}

pub(crate) fn unexpected(value: &Value) -> Unexpected<'_> {
    match value {
        Value::Null => Unexpected::Null,
        Value::Bool(value) => Unexpected::Bool(*value),
        Value::Number(number) => number.unexpected(),
        Value::String(text) => Unexpected::Str(text),
        Value::Array(_) => Unexpected::Seq,
        Value::Object(_) => Unexpected::Map,
    }
}

#[cfg(kani)]
mod proofs;
