use std::sync::atomic::{AtomicBool, Ordering};

use super::{Frame, Node, Tree};
use crate::error::{Error, Syntax};
use crate::map::Map;
use crate::number::Number;
use crate::stack::Stack;
use crate::value::Value;

static FULL: AtomicBool = AtomicBool::new(false);

#[expect(dead_code, reason = "Kani calls it only through `#[kani::stub]`")]
fn full_as_chosen<T, const INLINE: usize>(_stack: &Stack<T, INLINE>) -> bool {
    FULL.load(Ordering::SeqCst)
}

#[expect(dead_code, reason = "Kani calls it only through `#[kani::stub]`")]
fn clone_of_empty(value: &Value) -> Value {
    match value {
        Value::Array(values) => {
            assert!(values.is_empty());
            Value::Array(Vec::new())
        }
        Value::Object(map) => {
            assert!(map.is_empty());
            Value::Object(Map::new())
        }
        _ => {
            assert!(matches!(value, Value::Null));
            Value::Null
        }
    }
}

static LENT_NULL: Value = Value::Null;
static LENT_ARRAY: Value = Value::Array(Vec::new());
static LENT_OBJECT: Value = Value::Object(Map::new());

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Shape {
    Scalar,
    Array,
    Object,
    Entries,
}

fn shape(node: &Node<'_>) -> Shape {
    let value = match node {
        Node::Value(value) => value,
        Node::Lent(value) => *value,
        Node::Entries(_) => return Shape::Entries,
    };
    match value {
        Value::Array(_) => Shape::Array,
        Value::Object(_) => Shape::Object,
        _ => Shape::Scalar,
    }
}

fn enter_from(node: Node<'static>) {
    let full: bool = kani::any();
    FULL.store(full, Ordering::SeqCst);
    let lent = matches!(node, Node::Lent(_));
    let before = shape(&node);
    let mut tree = Tree {
        stack: Stack::default(),
        current: Some(node),
    };
    let result = tree.enter();
    if full {
        assert_eq!(
            result,
            Err(Error::syntax(Syntax::RecursionLimitExceeded, 0))
        );
        assert_eq!(tree.stack.depth(), 0);
        assert_eq!(tree.current.as_ref().map(shape), Some(before));
        assert_eq!(matches!(tree.current, Some(Node::Lent(_))), lent);
    } else if before == Shape::Scalar {
        assert_eq!(
            result,
            Err(Error::custom("a value that is no container was entered"))
        );
        assert_eq!(tree.stack.depth(), 0);
        assert_eq!(tree.current.as_ref().map(shape), Some(before));
    } else {
        assert_eq!(result, Ok(()));
        assert_eq!(tree.stack.depth(), 1);
        assert!(tree.current.is_none());
        let opened = match tree.stack.last_mut() {
            Some(Frame::Array(_)) => Shape::Array,
            Some(Frame::Object(_)) => Shape::Object,
            Some(Frame::Entries(_)) => Shape::Entries,
            None => Shape::Scalar,
        };
        assert_eq!(opened, before);
    }
    core::mem::forget(result);
    core::mem::forget(tree);
}

#[kani::proof]
#[kani::stub(crate::stack::Stack::is_full, full_as_chosen)]
#[kani::stub(super::lent_clone, clone_of_empty)]
#[kani::unwind(48)]
fn entering_opens_one_frame_unless_full() {
    match kani::any::<u8>() {
        0 => enter_from(Node::Value(Value::Null)),
        1 => enter_from(Node::Value(Value::Bool(kani::any()))),
        2 => enter_from(Node::Value(Value::Number(Number::from(kani::any::<u64>())))),
        3 => enter_from(Node::Value(Value::String(String::new()))),
        4 => enter_from(Node::Value(Value::Array(Vec::new()))),
        5 => enter_from(Node::Value(Value::Object(Map::new()))),
        6 => enter_from(Node::Entries(Vec::new())),
        7 => enter_from(Node::Lent(&LENT_NULL)),
        8 => enter_from(Node::Lent(&LENT_ARRAY)),
        _ => enter_from(Node::Lent(&LENT_OBJECT)),
    }
}
