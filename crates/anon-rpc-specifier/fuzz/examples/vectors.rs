use std::str::FromStr;

use alloy::{
    consensus::{SignableTransaction, Transaction, TxEnvelope, TxLegacy},
    eips::eip2718::{Decodable2718, Encodable2718},
    hex,
    primitives::{Address, B256, Bytes, TxKind, U256},
    signers::{SignerSync, local::PrivateKeySigner},
    sol_types::{SolCall, SolValue},
};
use anon_rpc_specifier_fuzz::{setWorkerCall, transferOwnershipCall};
use serde_json::{Value, json};

fn transaction(key: &str, raw: &[u8]) -> Value {
    let envelope = TxEnvelope::decode_2718(&mut &raw[..]).expect("a recorded transaction");
    let fees = match &envelope {
        TxEnvelope::Eip1559(tx) => json!({
            "maxFeePerGas": tx.tx().max_fee_per_gas.to_string(),
            "maxPriorityFeePerGas": tx.tx().max_priority_fee_per_gas.to_string(),
        }),
        TxEnvelope::Legacy(tx) => json!({ "gasPrice": tx.tx().gas_price.to_string() }),
        _ => unreachable!("the specifier sends EIP-1559 and legacy transactions"),
    };
    json!({
        "key": key,
        "chainId": envelope.chain_id(),
        "nonce": envelope.nonce(),
        "gasLimit": envelope.gas_limit(),
        "fees": fees,
        "to": envelope.to().map(|to| format!("{to:#x}")),
        "input": hex::encode_prefixed(envelope.input()),
        "raw": hex::encode_prefixed(raw),
        "hash": format!("{:#x}", envelope.tx_hash()),
    })
}

fn legacy(key: &str, chain_id: u64, to: Option<Address>, input: &[u8]) -> Value {
    let signer = PrivateKeySigner::from_str(key).expect("a key");
    let tx = TxLegacy {
        chain_id: Some(chain_id),
        nonce: chain_id % 7,
        gas_price: 1_000_000_007,
        gas_limit: 21_000 + chain_id,
        to: to.map_or(TxKind::Create, TxKind::Call),
        value: U256::ZERO,
        input: Bytes::copy_from_slice(input),
    };
    let signature = signer
        .sign_hash_sync(&tx.signature_hash())
        .expect("a signature");
    let raw = TxEnvelope::from(tx.into_signed(signature)).encoded_2718();
    transaction(key, &raw)
}

fn transactions() -> Vec<Value> {
    let recorded = include_str!("../recorded-transactions.txt");
    let mut vectors: Vec<Value> = recorded
        .lines()
        .map(|line| {
            let (key, raw) = line.split_once(' ').expect("a key and a transaction");
            transaction(key, &hex::decode(raw).expect("hex"))
        })
        .collect();
    let key = "0x59c6995e998f97a5a0044966f0945389dc9e86dae88c7a8412f4603b6b78690d";
    let to = Address::from([0x5f; 20]);
    vectors.push(legacy(key, 1, Some(to), &[0x71, 0x50, 0x18, 0xa6]));
    vectors.push(legacy(key, 31_337, None, &[0x60, 0x80]));
    vectors.push(legacy(key, u64::MAX, Some(to), &[]));
    vectors
}

fn abi() -> Vec<Value> {
    let sets: [&[&str]; 3] = [
        &[],
        &["https://raw.githubusercontent.com/o/r/keccak/ab/cdef"],
        &[
            "kps:x",
            "",
            "a resolver longer than one word of thirty-two bytes",
        ],
    ];
    let mut vectors = Vec::new();
    for (index, set) in sets.iter().enumerate() {
        let resolvers: Vec<String> = set.iter().map(|text| (*text).to_owned()).collect();
        let hash = B256::repeat_byte(u8::try_from(index).expect("a small index") + 0x30);
        let call = setWorkerCall {
            hash,
            resolvers: resolvers.clone(),
        };
        let bytecode = [0x60, 0x80, 0x60, 0x40];
        let mut deployment = bytecode.to_vec();
        deployment.extend((hash, resolvers.clone()).abi_encode_params());
        vectors.push(json!({
            "hash": format!("{hash:#x}"),
            "resolvers": resolvers,
            "bytecode": hex::encode_prefixed(bytecode),
            "setWorker": hex::encode_prefixed(call.abi_encode()),
            "deployment": hex::encode_prefixed(deployment),
            "returned": hex::encode_prefixed((resolvers,).abi_encode_params()),
        }));
    }
    let owner =
        Address::from_str("0x70997970C51812dc3A010C7d01b50e0d17dc79C8").expect("an address");
    vectors.push(json!({
        "owner": owner.to_checksum(None),
        "transferOwnership": hex::encode_prefixed(transferOwnershipCall { newOwner: owner }.abi_encode()),
    }));
    vectors
}

fn quantities() -> Vec<Value> {
    let texts = [
        "0",
        "0x0",
        "0x",
        "",
        "0x7a69",
        "31337",
        "0o17",
        "0b101",
        "1_000",
        "0X1F",
        "115792089237316195423570985008687907853269984665640564039457584007913129639935",
        "115792089237316195423570985008687907853269984665640564039457584007913129639936",
        "0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
        "0xg",
        "-1",
    ];
    texts
        .iter()
        .map(|text| {
            let value = U256::from_str(text).ok().map(|value| value.to_string());
            json!({ "text": text, "decimal": value })
        })
        .collect()
}

fn addresses() -> Vec<Value> {
    (0..8_u8)
        .map(|seed| {
            let bytes: Vec<u8> = (0..20_u8)
                .map(|i| i.wrapping_mul(37).wrapping_add(seed.wrapping_mul(101)))
                .collect();
            let address = Address::from_slice(&bytes);
            json!({ "lower": format!("{address:#x}"), "checksummed": address.to_checksum(None) })
        })
        .collect()
}

fn main() {
    let vectors = json!({
        "source": "alloy 2.7.0; the first four transactions are the ones the alloy build sent on anvil",
        "transactions": transactions(),
        "abi": abi(),
        "quantities": quantities(),
        "addresses": addresses(),
    });
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../vectors/codecs.json");
    let text = serde_json::to_string_pretty(&vectors).expect("JSON") + "\n";
    std::fs::write(path, text).expect("the vector file");
}
