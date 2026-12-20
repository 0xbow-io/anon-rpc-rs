use std::str::FromStr;

use alloy::{
    consensus::{SignableTransaction, TxEip1559, TxEnvelope, TxLegacy},
    eips::eip2718::Encodable2718,
    primitives::{self, B256, Bytes, TxKind},
    signers::{SignerSync, local::PrivateKeySigner},
    sol,
    sol_types::{SolCall, SolValue},
};
use anon_rpc_specifier::{
    Address, U256, abi, form, hex,
    rpc::{self, Block, DataKey},
    tx::{self, Fees, Transaction},
    u256,
};
use ecc_k256::SecretKey;

sol! {
    function setWorker(bytes32 hash, string[] resolvers);
    function transferOwnership(address newOwner);
    function renounceOwnership();
    function owner() returns (address);
    function workerHash() returns (bytes32);
    function workerResolvers() returns (string[]);
}

#[derive(Debug, Default)]
pub struct Counts {
    pub inputs: u64,
    pub encoded: u64,
    pub decoded: u64,
    pub both_refused: u64,
    pub lossy_utf8: u64,
    pub lenient_layout: u64,
    pub signed: u64,
    pub invalid_key: u64,
    pub parsed: u64,
    pub not_utf8: u64,
    pub replies: u64,
    pub fee_histories: u64,
    pub fee_overflow: u64,
    pub unprefixed_data: u64,
    pub repeated_key: u64,
    pub bodies: u64,
    pub forms: u64,
}

struct Input<'a>(&'a [u8]);

impl<'a> Input<'a> {
    fn take(&mut self, len: usize) -> &'a [u8] {
        let (head, rest) = self.0.split_at(len.min(self.0.len()));
        self.0 = rest;
        head
    }

    fn byte(&mut self) -> u8 {
        self.take(1).first().copied().unwrap_or(0)
    }

    fn array<const N: usize>(&mut self) -> [u8; N] {
        let mut out = [0_u8; N];
        let head = self.take(N);
        out.get_mut(..head.len())
            .expect("a prefix of the array")
            .copy_from_slice(head);
        out
    }

    fn u64(&mut self) -> u64 {
        u64::from_le_bytes(self.array())
    }

    fn u128(&mut self) -> u128 {
        u128::from_le_bytes(self.array())
    }

    fn rest(&mut self) -> &'a [u8] {
        self.take(self.0.len())
    }
}

fn resolvers(input: &mut Input<'_>) -> Vec<String> {
    (0..input.byte() % 6)
        .map(|_| {
            let len = usize::from(input.byte() % 80);
            String::from_utf8_lossy(input.take(len)).into_owned()
        })
        .collect()
}

fn check_encodings(input: &mut Input<'_>, counts: &mut Counts) {
    let hash = input.array::<32>();
    let resolvers = resolvers(input);
    let owner = input.array::<20>();
    let call = setWorkerCall {
        hash: B256::from(hash),
        resolvers: resolvers.clone(),
    };
    let encoded = call.abi_encode();
    assert_eq!(abi::set_worker(&hash, &resolvers), encoded, "setWorker");
    assert_eq!(abi::worker_len(&resolvers) + 4, encoded.len(), "worker_len");
    let len = usize::from(input.byte());
    let bytecode = input.take(len);
    let mut deployment = bytecode.to_vec();
    deployment.extend((B256::from(hash), resolvers.clone()).abi_encode_params());
    assert_eq!(abi::deployment(bytecode, &hash, &resolvers), deployment);
    let transfer = transferOwnershipCall {
        newOwner: primitives::Address::from(owner),
    };
    assert_eq!(
        abi::address_call(abi::TRANSFER_OWNERSHIP, &Address(owner)),
        transfer.abi_encode()
    );
    assert_eq!(
        abi::RENOUNCE_OWNERSHIP.to_vec(),
        renounceOwnershipCall {}.abi_encode()
    );
    assert_eq!(abi::OWNER.to_vec(), ownerCall {}.abi_encode());
    assert_eq!(abi::WORKER_HASH.to_vec(), workerHashCall {}.abi_encode());
    assert_eq!(
        abi::WORKER_RESOLVERS.to_vec(),
        workerResolversCall {}.abi_encode()
    );
    let returned = workerResolversCall::abi_encode_returns(&resolvers);
    assert_eq!(abi::decode_string_array(&returned).ok(), Some(resolvers));
    counts.encoded += 1;
}

fn check_strings(data: &[u8], counts: &mut Counts) {
    let mine = abi::decode_string_array(data);
    match (workerResolversCall::abi_decode_returns(data), mine) {
        (Ok(oracle), Ok(mine)) => {
            assert_eq!(oracle, mine, "string[] decode");
            counts.decoded += 1;
        }
        (Ok(oracle), Err(error)) => panic!("refused {oracle:?} that alloy read: {error}"),
        (Err(_), Err(_)) => counts.both_refused += 1,
        (Err(_), Ok(mine)) => {
            if mine.iter().any(|text| text.contains('\u{fffd}')) {
                counts.lossy_utf8 += 1;
            } else {
                counts.lenient_layout += 1;
            }
        }
    }
}

fn check_words(data: &[u8], counts: &mut Counts) {
    let hash = workerHashCall::abi_decode_returns(data).map(|hash| hash.0);
    assert_eq!(hash.ok(), abi::decode_bytes32(data).ok(), "bytes32 decode");
    let owner = ownerCall::abi_decode_returns(data).map(|owner| owner.0.0);
    let mine = abi::decode_address(data).map(|owner| owner.0);
    assert_eq!(owner.ok(), mine.ok(), "address decode");
    counts.decoded += 1;
}

pub fn check_abi(data: &[u8], counts: &mut Counts) {
    counts.inputs += 1;
    let mut input = Input(data);
    if input.byte() & 1 == 0 {
        check_encodings(&mut input, counts);
    }
    let rest = input.rest();
    check_strings(rest, counts);
    check_words(rest, counts);
}

fn oracle_signed(
    transaction: &Transaction<'_>,
    signer: &PrivateKeySigner,
) -> (B256, Vec<u8>, B256) {
    let to = transaction.to.map_or(TxKind::Create, |to| {
        TxKind::Call(primitives::Address::from(to.0))
    });
    let input = Bytes::copy_from_slice(transaction.input);
    let sign = |hash: &B256| signer.sign_hash_sync(hash).expect("a signature");
    let envelope: TxEnvelope = match transaction.fees {
        Fees::Eip1559 {
            max_fee_per_gas,
            max_priority_fee_per_gas,
        } => {
            let tx = TxEip1559 {
                chain_id: transaction.chain_id,
                nonce: transaction.nonce,
                gas_limit: transaction.gas_limit,
                max_fee_per_gas,
                max_priority_fee_per_gas,
                to,
                value: primitives::U256::ZERO,
                access_list: alloy::eips::eip2930::AccessList::default(),
                input,
            };
            let digest = tx.signature_hash();
            let signature = sign(&digest);
            tx.into_signed(signature).into()
        }
        Fees::Legacy { gas_price } => {
            let tx = TxLegacy {
                chain_id: Some(transaction.chain_id),
                nonce: transaction.nonce,
                gas_price,
                gas_limit: transaction.gas_limit,
                to,
                value: primitives::U256::ZERO,
                input,
            };
            let digest = tx.signature_hash();
            let signature = sign(&digest);
            tx.into_signed(signature).into()
        }
    };
    let digest = match &envelope {
        TxEnvelope::Eip1559(eip1559) => eip1559.signature_hash(),
        TxEnvelope::Legacy(legacy) => legacy.signature_hash(),
        _ => unreachable!("only EIP-1559 and legacy transactions are built"),
    };
    (digest, envelope.encoded_2718(), *envelope.tx_hash())
}

pub fn check_tx(data: &[u8], counts: &mut Counts) {
    counts.inputs += 1;
    let mut input = Input(data);
    let key = input.array::<32>();
    let mine = SecretKey::from_bytes(&key);
    let Ok(signer) = PrivateKeySigner::from_slice(&key) else {
        assert!(mine.is_err(), "accepted a key alloy refused");
        counts.invalid_key += 1;
        return;
    };
    let mine = mine.expect("a key alloy accepted");
    assert_eq!(
        tx::address_of(&mine).0,
        signer.address().0.0,
        "address of key"
    );
    let shape = input.byte();
    let chain_id = input.u64();
    let nonce = input.u64();
    let gas_limit = input.u64();
    let fees = if shape & 1 == 0 {
        Fees::Eip1559 {
            max_fee_per_gas: input.u128(),
            max_priority_fee_per_gas: input.u128(),
        }
    } else {
        Fees::Legacy {
            gas_price: input.u128(),
        }
    };
    let to = (shape & 2 == 0).then(|| Address(input.array()));
    let payload = input.rest();
    let transaction = Transaction {
        chain_id,
        nonce,
        gas_limit,
        fees,
        to,
        input: payload,
    };
    let (digest, raw, hash) = oracle_signed(&transaction, &signer);
    assert_eq!(transaction.signing_hash(), digest.0, "signing hash");
    let ours = transaction.sign(&mine).expect("a signature");
    assert_eq!(ours.raw, raw, "raw transaction");
    assert_eq!(ours.hash, hash.0, "transaction hash");
    counts.signed += 1;
}

pub fn check_text(data: &[u8], counts: &mut Counts) {
    counts.inputs += 1;
    let Ok(text) = std::str::from_utf8(data) else {
        counts.not_utf8 += 1;
        return;
    };
    let address = primitives::Address::from_str(text).ok().map(|a| a.0.0);
    assert_eq!(Address::parse(text).map(|a| a.0), address, "address parse");
    if let Some(address) = Address::parse(text) {
        let shown = primitives::Address::from(address.0).to_checksum(None);
        assert_eq!(address.checksummed().as_slice(), shown.as_bytes(), "EIP-55");
        assert_eq!(address.to_string(), shown, "Display");
    }
    match (hex::decode_prefixed(text), Bytes::from_str(text).ok()) {
        (Some(mine), Some(oracle)) => assert_eq!(mine, oracle.to_vec(), "hex data"),
        (None, Some(_)) => assert!(!text.starts_with("0x"), "refused prefixed hex"),
        (Some(_), None) => panic!("read hex alloy refused"),
        (None, None) => {}
    }
    let hash = B256::from_str(text).ok().map(|h| h.0);
    assert_eq!(hex::decode_array::<32>(text), hash, "hash parse");
    let key = PrivateKeySigner::from_str(text)
        .ok()
        .map(|s| s.address().0.0);
    let mine = tx::parse_private_key(text).map(|k| tx::address_of(&k).0);
    assert_eq!(mine, key, "private key parse");
    let quantity = primitives::U256::from_str(text).ok();
    let parsed = u256::parse_quantity(text).ok();
    assert_eq!(
        parsed.map(|q| q.to_be_bytes()),
        quantity.map(|q| q.to_be_bytes::<32>()),
        "quantity"
    );
    counts.parsed += 1;
}

pub fn check_u256(data: &[u8], counts: &mut Counts) {
    counts.inputs += 1;
    let mut input = Input(data);
    let a_bytes = input.array::<32>();
    let b_bytes = input.array::<32>();
    let (a, oracle_a) = (
        U256::from_be_bytes(&a_bytes),
        primitives::U256::from_be_bytes(a_bytes),
    );
    let (b, oracle_b) = (
        U256::from_be_bytes(&b_bytes),
        primitives::U256::from_be_bytes(b_bytes),
    );
    assert_eq!(a.to_string(), oracle_a.to_string(), "decimal");
    assert_eq!(a.to_be_bytes(), a_bytes, "round trip");
    assert_eq!(a.cmp(&b), oracle_a.cmp(&oracle_b), "order");
    assert_eq!(a.to_u128(), u128::try_from(oracle_a).ok(), "to_u128");
    assert_eq!(a.to_u64(), u64::try_from(oracle_a).ok(), "to_u64");
    let (x, y) = (input.u64(), input.u128());
    let product = primitives::U256::from(x) * primitives::U256::from(y);
    assert_eq!(
        U256::product(x, y).to_be_bytes(),
        product.to_be_bytes::<32>(),
        "product"
    );
    assert_eq!(U256::from_u128(y).to_string(), y.to_string(), "from_u128");
    counts.parsed += 1;
}

fn oracle_reply(reply: &[u8]) -> Result<serde_json::Value, rpc::ReplyError> {
    let reply: serde_json::Value =
        serde_json::from_slice(reply).map_err(|_| rpc::ReplyError::InvalidJson)?;
    if let Some(error) = reply.get("error") {
        return Err(rpc::ReplyError::Rpc {
            code: error
                .get("code")
                .and_then(serde_json::Value::as_i64)
                .unwrap_or(0),
            message: error
                .get("message")
                .and_then(serde_json::Value::as_str)
                .unwrap_or("")
                .to_owned(),
        });
    }
    reply
        .get("result")
        .cloned()
        .ok_or(rpc::ReplyError::NoResult)
}

fn check_fees(mine: &json::Value, oracle: &serde_json::Value, counts: &mut Counts) {
    let history = serde_json::from_value::<alloy::rpc::types::FeeHistory>(oracle.clone()).ok();
    let parsed = rpc::fee_history(mine);
    assert_eq!(
        parsed
            .as_ref()
            .map(|h| (&h.base_fee_per_gas, h.reward.clone())),
        history
            .as_ref()
            .map(|h| (&h.base_fee_per_gas, h.reward.clone().unwrap_or_default())),
        "fee history"
    );
    let (Some(parsed), Some(history)) = (parsed, history) else {
        return;
    };
    counts.fee_histories += 1;
    assert_eq!(
        parsed.latest_base_fee(),
        history.latest_block_base_fee(),
        "base fee"
    );
    let base = parsed.latest_base_fee().unwrap_or(0);
    let mine = rpc::eip1559_fees(base, &parsed.reward);
    let small = |value: u128| value < 1 << 125;
    let all_small = small(base) && parsed.reward.iter().flatten().all(|&r| small(r));
    if !all_small {
        counts.fee_overflow += 1;
        return;
    }
    let oracle = alloy::providers::utils::eip1559_default_estimator(base, &parsed.reward);
    let mine = mine.expect("fees without overflow");
    assert_eq!(mine.max_fee_per_gas, oracle.max_fee_per_gas, "max fee");
    assert_eq!(
        mine.max_priority_fee_per_gas, oracle.max_priority_fee_per_gas,
        "priority fee"
    );
}

fn check_result(span: json::RawSpan<'_>, oracle: &serde_json::Value, counts: &mut Counts) {
    let mine = rpc::value(span).expect("a result serde_json read");
    assert_eq!(mine.to_string(), oracle.to_string(), "result");
    let quantity = serde_json::from_value::<primitives::U256>(oracle.clone()).ok();
    assert_eq!(
        rpc::span_quantity(span).map(|q| q.to_be_bytes()),
        quantity.map(|q| q.to_be_bytes::<32>()),
        "quantity result"
    );
    assert_eq!(
        rpc::span_quantity(span).map(|q| q.to_be_bytes()),
        rpc::quantity(&mine).map(|q| q.to_be_bytes()),
        "quantity of the span and of the value"
    );
    let bytes = serde_json::from_value::<Bytes>(oracle.clone()).ok();
    match (rpc::data(span), bytes) {
        (Some(data), Some(oracle)) => assert_eq!(data, oracle.to_vec(), "data result"),
        (None, Some(_)) => {
            assert!(
                !mine.as_str().unwrap_or("").starts_with("0x"),
                "refused prefixed data"
            );
            counts.unprefixed_data += 1;
        }
        (Some(_), None) => panic!("read data alloy refused: {oracle}"),
        (None, None) => {}
    }
    assert_eq!(
        rpc::data(span),
        rpc::value_data(&mine),
        "data of the span and of the value"
    );
    check_fees(&mine, oracle, counts);
}

fn repeats_a_key(reply: &[u8]) -> bool {
    json::from_slice::<json::Value>(reply)
        .is_err_and(|error| error.to_string().starts_with("duplicate field"))
}

fn check_reply(reply: &[u8], counts: &mut Counts) {
    counts.replies += 1;
    if repeats_a_key(reply) {
        counts.repeated_key += 1;
        return;
    }
    match (rpc::result(reply), oracle_reply(reply)) {
        (Ok(mine), Ok(oracle)) => check_result(mine, &oracle, counts),
        (Err(mine), Err(oracle)) => assert_eq!(mine, oracle, "reply error"),
        (mine, oracle) => panic!("reply {mine:?} where serde_json read {oracle:?}"),
    }
}

fn lower(address: &Address) -> String {
    format!("0x{}", hex_digits(&address.0))
}

fn hex_digits(bytes: &[u8]) -> String {
    let mut out = String::new();
    hex::push(&mut out, bytes);
    out
}

fn oracle_body(method: &str, params: &serde_json::Value) -> String {
    serde_json::json!({ "id": 1, "jsonrpc": "2.0", "method": method, "params": params }).to_string()
}

fn check_bodies(input: &mut Input<'_>, counts: &mut Counts) {
    let to = Address(input.array());
    let from = Address(input.array());
    let create = input.byte() & 1 == 0;
    let len = usize::from(input.byte());
    let data = input.take(len);
    let data_hex = hex::prefixed(data);
    let mine = rpc::body("eth_call", rpc::call_params_len(data), |out| {
        rpc::push_call_params(out, DataKey::Data, &to, data, Block::Latest);
    });
    let params = serde_json::json!([{ "data": data_hex, "to": lower(&to) }, "latest"]);
    assert_eq!(mine, oracle_body("eth_call", &params), "eth_call body");
    let mine = rpc::body("eth_call", rpc::call_params_len(data), |out| {
        rpc::push_call_params(out, DataKey::Input, &to, data, Block::Pending);
    });
    let params = serde_json::json!([{ "input": data_hex, "to": lower(&to) }, "pending"]);
    assert_eq!(mine, oracle_body("eth_call", &params), "owner body");
    let target = (!create).then_some(&to);
    let mine = rpc::body("eth_estimateGas", rpc::estimate_params_len(data), |out| {
        rpc::push_estimate_params(out, &from, target, data);
    });
    let params = serde_json::json!([
        { "from": lower(&from), "input": data_hex, "to": target.map(lower) },
        "pending"
    ]);
    assert_eq!(
        mine,
        oracle_body("eth_estimateGas", &params),
        "estimate body"
    );
    let mine = rpc::body("eth_getTransactionCount", 64, |out| {
        rpc::push_address_params(out, &from, Block::Pending);
    });
    let params = serde_json::json!([lower(&from), "pending"]);
    assert_eq!(
        mine,
        oracle_body("eth_getTransactionCount", &params),
        "nonce body"
    );
    let mine = rpc::body("eth_sendRawTransaction", 8, |out| {
        rpc::push_data_params(out, data);
    });
    let params = serde_json::json!([data_hex]);
    assert_eq!(
        mine,
        oracle_body("eth_sendRawTransaction", &params),
        "raw body"
    );
    counts.bodies += 1;
}

pub fn check_rpc(data: &[u8], counts: &mut Counts) {
    counts.inputs += 1;
    let mut input = Input(data);
    if input.byte() & 1 == 0 {
        check_bodies(&mut input, counts);
    }
    check_reply(input.rest(), counts);
}

pub fn check_form(data: &[u8], counts: &mut Counts) {
    counts.inputs += 1;
    let text = String::from_utf8_lossy(data);
    let pairs: Vec<(&str, &str)> = text
        .split('\u{1}')
        .map(|pair| pair.split_once('\u{2}').unwrap_or((pair, "")))
        .collect();
    let oracle = url::form_urlencoded::Serializer::new(String::new())
        .extend_pairs(&pairs)
        .finish();
    let mine = form::encode(&pairs);
    assert_eq!(mine, oracle.as_bytes(), "form encoding");
    assert_eq!(form::encoded_len(&pairs), mine.len(), "form length");
    counts.forms += 1;
}
