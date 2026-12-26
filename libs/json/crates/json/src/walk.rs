use crate::Value;

pub fn all(value: &Value, mut keep: impl FnMut(&Value) -> bool) -> bool {
    let mut pending = vec![value];
    // Bound: each nested value is visited once.
    while let Some(value) = pending.pop() {
        if !keep(value) {
            return false;
        }
        match value {
            Value::Array(items) => pending.extend(items.iter().rev()),
            Value::Object(members) => pending.extend(members.values().rev()),
            Value::Null | Value::Bool(_) | Value::Number(_) | Value::String(_) => {}
        }
    }
    true
}

pub fn for_each_mut(value: &mut Value, mut visit: impl FnMut(&mut Value)) {
    let mut pending = vec![value];
    // Bound: each nested value is visited once.
    while let Some(value) = pending.pop() {
        visit(value);
        match value {
            Value::Array(items) => pending.extend(items.iter_mut().rev()),
            Value::Object(members) => pending.extend(members.values_mut().rev()),
            Value::Null | Value::Bool(_) | Value::Number(_) | Value::String(_) => {}
        }
    }
}
