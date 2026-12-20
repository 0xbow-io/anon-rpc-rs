use core::fmt;
use std::borrow::Cow;

use json::{RawMembers, RawSpan, Value};

use crate::{
    address::Address,
    u256::{U256, parse_quantity},
};

pub const NO_PARAMS: &str = "[]";
pub const FEE_HISTORY_PARAMS: &str = r#"["0xa","latest",[20.0]]"#;
pub const LATEST_BLOCK_PARAMS: &str = r#"["latest",false]"#;
pub const MIN_PRIORITY_FEE: u128 = 1;
pub const BASE_FEE_MULTIPLIER: u128 = 2;

const BODY_FRAME_BYTES: usize = 48;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Block {
    Latest,
    Pending,
}

impl Block {
    fn as_str(self) -> &'static str {
        match self {
            Block::Latest => "latest",
            Block::Pending => "pending",
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DataKey {
    Data,
    Input,
}

pub fn body(method: &str, params_len: usize, params: impl FnOnce(&mut String)) -> String {
    assert!(
        method
            .bytes()
            .all(|byte| byte.is_ascii_alphanumeric() || byte == b'_'),
        "a JSON-RPC method name needs no escape"
    );
    let mut out = String::with_capacity(BODY_FRAME_BYTES + method.len() + params_len);
    out.push_str(r#"{"id":1,"jsonrpc":"2.0","method":""#);
    out.push_str(method);
    out.push_str(r#"","params":"#);
    params(&mut out);
    out.push('}');
    out
}

fn push_quoted_hex(out: &mut String, bytes: &[u8]) {
    out.push('"');
    crate::hex::push_prefixed(out, bytes);
    out.push('"');
}

fn push_quoted_address(out: &mut String, address: &Address) {
    out.push('"');
    address.push_lower(out);
    out.push('"');
}

pub fn call_params_len(data: &[u8]) -> usize {
    64 + 2 * data.len()
}

pub fn push_call_params(out: &mut String, key: DataKey, to: &Address, data: &[u8], block: Block) {
    out.push_str(match key {
        DataKey::Data => r#"[{"data":"#,
        DataKey::Input => r#"[{"input":"#,
    });
    push_quoted_hex(out, data);
    out.push_str(r#","to":"#);
    push_quoted_address(out, to);
    out.push_str("},\"");
    out.push_str(block.as_str());
    out.push_str("\"]");
}

pub fn estimate_params_len(input: &[u8]) -> usize {
    128 + 2 * input.len()
}

pub fn push_estimate_params(out: &mut String, from: &Address, to: Option<&Address>, input: &[u8]) {
    out.push_str(r#"[{"from":"#);
    push_quoted_address(out, from);
    out.push_str(r#","input":"#);
    push_quoted_hex(out, input);
    out.push_str(r#","to":"#);
    match to {
        Some(to) => push_quoted_address(out, to),
        None => out.push_str("null"),
    }
    out.push_str(r#"},"pending"]"#);
}

pub fn push_address_params(out: &mut String, address: &Address, block: Block) {
    out.push('[');
    push_quoted_address(out, address);
    out.push_str(",\"");
    out.push_str(block.as_str());
    out.push_str("\"]");
}

pub fn push_data_params(out: &mut String, data: &[u8]) {
    out.push('[');
    push_quoted_hex(out, data);
    out.push(']');
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum ReplyError {
    InvalidJson,
    Rpc { code: i64, message: String },
    NoResult,
}

impl fmt::Display for ReplyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ReplyError::InvalidJson => f.write_str("RPC provider answered with invalid JSON"),
            ReplyError::Rpc { code, message } => write!(f, "RPC error {code}: {message}"),
            ReplyError::NoResult => f.write_str("RPC provider answered without a result"),
        }
    }
}

fn error_of(error: RawSpan<'_>) -> ReplyError {
    let members = error.members().ok().flatten();
    let member = |key: &str| members.as_ref().and_then(|members| members.get(key));
    ReplyError::Rpc {
        code: member("code")
            .and_then(|code| code.decode::<i64>().ok())
            .unwrap_or(0),
        message: member("message")
            .and_then(|message| message.get().starts_with('"').then_some(message))
            .and_then(|message| message.decode::<String>().ok())
            .unwrap_or_default(),
    }
}

pub fn result(reply: &[u8]) -> Result<RawSpan<'_>, ReplyError> {
    let text = core::str::from_utf8(reply).map_err(|_| ReplyError::InvalidJson)?;
    json::check(text).map_err(|_| ReplyError::InvalidJson)?;
    if !text
        .trim_start_matches([' ', '\t', '\n', '\r'])
        .starts_with('{')
    {
        return Err(ReplyError::NoResult);
    }
    let members = RawMembers::read(text).map_err(|_| ReplyError::InvalidJson)?;
    if let Some(error) = members.get("error") {
        return Err(error_of(error));
    }
    members.get("result").ok_or(ReplyError::NoResult)
}

pub fn text(span: RawSpan<'_>) -> Option<Cow<'_, str>> {
    let json = span.get();
    let inner = json.strip_prefix('"')?.strip_suffix('"')?;
    if inner.contains('\\') {
        return span.decode::<String>().ok().map(Cow::Owned);
    }
    Some(Cow::Borrowed(inner))
}

pub fn value(span: RawSpan<'_>) -> Option<Value> {
    span.decode::<Value>().ok()
}

pub fn quantity(value: &Value) -> Option<U256> {
    match value {
        Value::String(text) => parse_quantity(text).ok(),
        Value::Number(_) => value
            .as_u64()
            .map(|number| U256::from_u128(u128::from(number))),
        _ => None,
    }
}

pub fn quantity_u64(value: &Value) -> Option<u64> {
    quantity(value)?.to_u64()
}

pub fn quantity_u128(value: &Value) -> Option<u128> {
    quantity(value)?.to_u128()
}

pub fn span_quantity(span: RawSpan<'_>) -> Option<U256> {
    match text(span) {
        Some(text) => parse_quantity(&text).ok(),
        None => span
            .decode::<u64>()
            .ok()
            .map(|number| U256::from_u128(u128::from(number))),
    }
}

pub fn span_quantity_u64(span: RawSpan<'_>) -> Option<u64> {
    span_quantity(span)?.to_u64()
}

pub fn span_quantity_u128(span: RawSpan<'_>) -> Option<u128> {
    span_quantity(span)?.to_u128()
}

pub fn data(span: RawSpan<'_>) -> Option<Vec<u8>> {
    let inner = span.get().strip_prefix('"')?.strip_suffix('"')?;
    match crate::hex::decode_prefixed(inner) {
        Some(data) => Some(data),
        None if inner.contains('\\') => crate::hex::decode_prefixed(&text(span)?),
        None => None,
    }
}

pub fn value_data(value: &Value) -> Option<Vec<u8>> {
    crate::hex::decode_prefixed(value.as_str()?)
}

pub fn hash(span: RawSpan<'_>) -> Option<[u8; 32]> {
    crate::hex::decode_array(&text(span)?)
}

pub fn address(value: &Value) -> Option<Address> {
    Address::parse(value.as_str()?)
}

#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct FeeHistory {
    pub base_fee_per_gas: Vec<u128>,
    pub reward: Vec<Vec<u128>>,
}

impl FeeHistory {
    pub fn latest_base_fee(&self) -> Option<u128> {
        self.base_fee_per_gas.iter().rev().nth(1).copied()
    }
}

fn quantities(value: Option<&Value>) -> Option<Vec<u128>> {
    match value {
        None | Some(Value::Null) => Some(Vec::new()),
        Some(Value::Array(items)) => items.iter().map(quantity_u128).collect(),
        Some(_) => None,
    }
}

fn ratios(value: Option<&Value>) -> Option<()> {
    match value {
        None | Some(Value::Null) => Some(()),
        Some(Value::Array(items)) => items
            .iter()
            .all(|item| matches!(item, Value::Number(_)))
            .then_some(()),
        Some(_) => None,
    }
}

pub fn fee_history(result: &Value) -> Option<FeeHistory> {
    let object = result.as_object()?;
    ratios(Some(object.get("gasUsedRatio")?))?;
    ratios(object.get("blobGasUsedRatio"))?;
    quantities(object.get("baseFeePerBlobGas"))?;
    if let Some(oldest) = object.get("oldestBlock") {
        quantity_u64(oldest)?;
    }
    let base_fee_per_gas = quantities(object.get("baseFeePerGas"))?;
    let reward = match object.get("reward") {
        None | Some(Value::Null) => Vec::new(),
        Some(Value::Array(blocks)) => blocks
            .iter()
            .map(|block| match block {
                Value::Array(_) => quantities(Some(block)),
                _ => None,
            })
            .collect::<Option<Vec<_>>>()?,
        Some(_) => return None,
    };
    Some(FeeHistory {
        base_fee_per_gas,
        reward,
    })
}

fn priority_fee(rewards: &[Vec<u128>]) -> u128 {
    let mut firsts: Vec<u128> = rewards
        .iter()
        .filter_map(|block| block.first().copied())
        .filter(|&reward| reward > 0)
        .collect();
    if firsts.is_empty() {
        return MIN_PRIORITY_FEE;
    }
    firsts.sort_unstable();
    let middle = firsts.len() / 2;
    let upper = firsts.get(middle).copied().unwrap_or(MIN_PRIORITY_FEE);
    let median = if firsts.len().is_multiple_of(2) {
        let lower = firsts.get(middle - 1).copied().unwrap_or(upper);
        u128::midpoint(lower, upper)
    } else {
        upper
    };
    median.max(MIN_PRIORITY_FEE)
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Eip1559Fees {
    pub max_fee_per_gas: u128,
    pub max_priority_fee_per_gas: u128,
}

pub fn eip1559_fees(base_fee_per_gas: u128, rewards: &[Vec<u128>]) -> Option<Eip1559Fees> {
    let max_priority_fee_per_gas = priority_fee(rewards);
    let max_fee_per_gas = base_fee_per_gas
        .checked_mul(BASE_FEE_MULTIPLIER)?
        .checked_add(max_priority_fee_per_gas)?;
    Some(Eip1559Fees {
        max_fee_per_gas,
        max_priority_fee_per_gas,
    })
}
