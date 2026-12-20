mod heap;

use std::{borrow::Cow, hint::black_box, time::Instant};

use alloy::{
    consensus::{SignableTransaction, TxEip1559, TxEnvelope},
    eips::{BlockId, eip2718::Encodable2718, eip2930::AccessList},
    primitives::{self, B256, Bytes, TxKind},
    rpc::{
        json_rpc::{Id, Request, Response, ResponsePayload},
        types::TransactionRequest,
    },
    signers::{SignerSync, local::PrivateKeySigner},
    sol,
    sol_types::{SolCall, SolValue},
};
use anon_rpc_specifier::{
    Address, abi,
    rpc::{self, Block, DataKey},
    tx::{Fees, Transaction},
};
use ecc_k256::SecretKey;
use serde_json::value::RawValue;

sol! {
    function owner() returns (address);
    function workerHash() returns (bytes32);
    function workerResolvers() returns (string[]);
}

const USAGE: &str = "usage: codecs [<read|sign|rpc> <ours|theirs> <count>]";
const KEY: [u8; 32] = [
    0xac, 0x09, 0x74, 0xbe, 0xc3, 0x9a, 0x17, 0xe3, 0x6b, 0xa4, 0xa6, 0xb4, 0xd2, 0x38, 0xff, 0x94,
    0x4b, 0xac, 0xb4, 0x78, 0xcb, 0xed, 0x5e, 0xfc, 0xae, 0x78, 0x4d, 0x7b, 0xf4, 0xf2, 0xff, 0x80,
];
const TO: [u8; 20] = [0x5f; 20];
const TIMED_RUNS: u32 = 2_000;
const TIMED_REPEATS: usize = 9;

struct Fixture {
    strings: Vec<u8>,
    hash: Vec<u8>,
    owner: Vec<u8>,
    input: Vec<u8>,
    reply: Vec<u8>,
    key: SecretKey,
    signer: PrivateKeySigner,
}

fn fixture() -> Fixture {
    let resolvers = vec![
        "https://raw.githubusercontent.com/0xbow-io/anon-rpc-bundles/keccak/3c/5f0e8a".to_owned(),
        "https://cdn.example.org/anon-rpc/worker-3c5f0e8a.js".to_owned(),
        "kps:3c5f0e8a1b2c3d4e5f60718293a4b5c6d7e8f90112233445566778899aabbcc".to_owned(),
    ];
    let strings = (resolvers.clone(),).abi_encode_params();
    let hash = B256::repeat_byte(0x3c);
    let input = abi::set_worker(&hash.0, &resolvers);
    let mut owner = vec![0; 12];
    owner.extend([0x70; 20]);
    let reply = format!(
        r#"{{"jsonrpc":"2.0","id":1,"result":"{}"}}"#,
        anon_rpc_specifier::hex::prefixed(&strings)
    );
    Fixture {
        strings,
        hash: hash.to_vec(),
        owner,
        input,
        reply: reply.into_bytes(),
        key: SecretKey::from_bytes(&KEY).expect("a key"),
        signer: PrivateKeySigner::from_slice(&KEY).expect("a key"),
    }
}

fn ours_read(f: &Fixture) -> usize {
    let hash = abi::decode_bytes32(&f.hash).expect("bytes32");
    let resolvers = abi::decode_string_array(&f.strings).expect("string[]");
    let owner = abi::decode_address(&f.owner).expect("address");
    usize::from(hash[0]) + resolvers.len() + usize::from(owner.0[0])
}

fn theirs_read(f: &Fixture) -> usize {
    let hash = workerHashCall::abi_decode_returns(&f.hash).expect("bytes32");
    let resolvers = workerResolversCall::abi_decode_returns(&f.strings).expect("string[]");
    let owner = ownerCall::abi_decode_returns(&f.owner).expect("address");
    usize::from(hash[0]) + resolvers.len() + usize::from(owner.0[0])
}

fn ours_sign(f: &Fixture) -> usize {
    let transaction = Transaction {
        chain_id: 31_337,
        nonce: 1,
        gas_limit: 43_040,
        fees: Fees::Eip1559 {
            max_fee_per_gas: 2_000_000_001,
            max_priority_fee_per_gas: 1,
        },
        to: Some(Address(TO)),
        input: &f.input,
    };
    transaction.sign(&f.key).expect("a signature").raw.len()
}

fn theirs_sign(f: &Fixture) -> usize {
    let tx = TxEip1559 {
        chain_id: 31_337,
        nonce: 1,
        gas_limit: 43_040,
        max_fee_per_gas: 2_000_000_001,
        max_priority_fee_per_gas: 1,
        to: TxKind::Call(primitives::Address::from(TO)),
        value: primitives::U256::ZERO,
        access_list: AccessList::default(),
        input: Bytes::copy_from_slice(&f.input),
    };
    let signature = f
        .signer
        .sign_hash_sync(&tx.signature_hash())
        .expect("a signature");
    TxEnvelope::from(tx.into_signed(signature))
        .encoded_2718()
        .len()
}

fn ours_rpc(f: &Fixture) -> usize {
    let body = rpc::body("eth_call", rpc::call_params_len(&abi::OWNER), |out| {
        rpc::push_call_params(
            out,
            DataKey::Input,
            &Address(TO),
            &abi::OWNER,
            Block::Pending,
        );
    });
    let result = rpc::result(&f.reply).expect("a result");
    body.len() + rpc::data(result).expect("hex data").len()
}

fn theirs_rpc(f: &Fixture) -> usize {
    let call = TransactionRequest::default()
        .to(primitives::Address::from(TO))
        .input(Bytes::copy_from_slice(&abi::OWNER).into());
    let request = Request::new(
        Cow::Borrowed("eth_call"),
        Id::Number(1),
        (call, BlockId::pending()),
    );
    let body = request.serialize().expect("a request").take_request();
    let response: Response<Box<RawValue>> = serde_json::from_slice(&f.reply).expect("a reply");
    let ResponsePayload::Success(raw) = response.payload else {
        panic!("an error reply");
    };
    let data: Bytes = serde_json::from_str(raw.get()).expect("hex data");
    body.get().len() + data.len()
}

type Run = fn(&Fixture) -> usize;

fn run_of(workload: &str, side: &str) -> Run {
    match (workload, side) {
        ("read", "ours") => ours_read,
        ("read", "theirs") => theirs_read,
        ("sign", "ours") => ours_sign,
        ("sign", "theirs") => theirs_sign,
        ("rpc", "ours") => ours_rpc,
        ("rpc", "theirs") => theirs_rpc,
        _ => panic!("{USAGE}"),
    }
}

fn nanos_per_run(run: Run, f: &Fixture) -> f64 {
    let mut samples: Vec<f64> = (0..TIMED_REPEATS)
        .map(|_| {
            let start = Instant::now();
            for _ in 0..TIMED_RUNS {
                black_box(run(black_box(f)));
            }
            start.elapsed().as_secs_f64() * 1e9 / f64::from(TIMED_RUNS)
        })
        .collect();
    samples.sort_by(f64::total_cmp);
    samples[TIMED_REPEATS / 2]
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let f = fixture();
    assert_eq!(ours_read(&f), theirs_read(&f), "the read workloads agree");
    assert_eq!(ours_sign(&f), theirs_sign(&f), "the sign workloads agree");
    if let [workload, side, count] = args.as_slice() {
        let run = run_of(workload, side);
        let count: u64 = count.parse().expect(USAGE);
        for _ in 0..count {
            black_box(run(black_box(&f)));
        }
        return;
    }
    assert!(args.is_empty(), "{USAGE}");
    println!("| Workload | Side | Allocations | Peak heap bytes | ns per run |");
    println!("| --- | --- | --- | --- | --- |");
    for workload in ["read", "sign", "rpc"] {
        for side in ["ours", "theirs"] {
            let run = run_of(workload, side);
            let (_, usage) = heap::usage_of(|| black_box(run(&f)));
            let nanos = nanos_per_run(run, &f);
            println!(
                "| {workload} | {side} | {} | {} | {nanos:.0} |",
                usage.allocations, usage.peak_bytes
            );
        }
    }
}
