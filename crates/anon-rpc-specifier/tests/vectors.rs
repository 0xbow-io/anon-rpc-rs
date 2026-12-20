use anon_rpc_specifier::{
    Address, abi, hex,
    tx::{self, Fees, Transaction},
    u256,
};
use serde_json::Value;

fn vectors(key: &str) -> Vec<Value> {
    let text = include_str!("../vectors/codecs.json");
    let all: Value = serde_json::from_str(text).unwrap();
    let cases = all[key].as_array().unwrap().clone();
    assert!(!cases.is_empty(), "{key} has vectors");
    cases
}

fn text(case: &Value, key: &str) -> String {
    case[key].as_str().unwrap().to_owned()
}

fn bytes(case: &Value, key: &str) -> Vec<u8> {
    hex::decode_prefixed(&text(case, key)).unwrap()
}

fn number(case: &Value, key: &str) -> u128 {
    text(case, key).parse().unwrap()
}

#[test]
fn transactions_sign_to_the_recorded_bytes() {
    for case in vectors("transactions") {
        let key = tx::parse_private_key(&text(&case, "key")).unwrap();
        let fees = &case["fees"];
        let fees = if fees.get("gasPrice").is_some() {
            Fees::Legacy {
                gas_price: number(fees, "gasPrice"),
            }
        } else {
            Fees::Eip1559 {
                max_fee_per_gas: number(fees, "maxFeePerGas"),
                max_priority_fee_per_gas: number(fees, "maxPriorityFeePerGas"),
            }
        };
        let input = bytes(&case, "input");
        let transaction = Transaction {
            chain_id: case["chainId"].as_u64().unwrap(),
            nonce: case["nonce"].as_u64().unwrap(),
            gas_limit: case["gasLimit"].as_u64().unwrap(),
            fees,
            to: case["to"].as_str().map(|to| Address::parse(to).unwrap()),
            input: &input,
        };
        let signed = transaction.sign(&key).unwrap();
        assert_eq!(hex::prefixed(&signed.raw), text(&case, "raw"));
        assert_eq!(hex::prefixed(&signed.hash), text(&case, "hash"));
    }
}

#[test]
fn abi_encodings_match_the_vectors() {
    for case in vectors("abi") {
        if let Some(owner) = case.get("owner") {
            let owner = Address::parse(owner.as_str().unwrap()).unwrap();
            let call = abi::address_call(abi::TRANSFER_OWNERSHIP, &owner);
            assert_eq!(call, bytes(&case, "transferOwnership"));
            continue;
        }
        let hash: [u8; 32] = bytes(&case, "hash").try_into().unwrap();
        let resolvers: Vec<String> = serde_json::from_value(case["resolvers"].clone()).unwrap();
        assert_eq!(
            abi::set_worker(&hash, &resolvers),
            bytes(&case, "setWorker")
        );
        let bytecode = bytes(&case, "bytecode");
        let deployment = abi::deployment(&bytecode, &hash, &resolvers);
        assert_eq!(deployment, bytes(&case, "deployment"));
        let returned = abi::decode_string_array(&bytes(&case, "returned")).unwrap();
        assert_eq!(returned, resolvers);
    }
}

#[test]
fn quantities_read_as_alloy_read_them() {
    for case in vectors("quantities") {
        let parsed = u256::parse_quantity(&text(&case, "text")).ok();
        let expected = case["decimal"].as_str().map(str::to_owned);
        assert_eq!(parsed.map(|value| value.to_string()), expected, "{case}");
    }
}

#[test]
fn addresses_print_with_their_eip55_checksum() {
    for case in vectors("addresses") {
        let address = Address::parse(&text(&case, "lower")).unwrap();
        assert_eq!(address.to_string(), text(&case, "checksummed"));
    }
}
