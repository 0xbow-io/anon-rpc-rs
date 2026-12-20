use alloy::sol_types::SolValue;

fn write(target: &str, name: &str, bytes: &[u8]) {
    let dir = format!("{}/corpus/{target}", env!("CARGO_MANIFEST_DIR"));
    std::fs::create_dir_all(&dir).expect("a corpus directory");
    std::fs::write(format!("{dir}/{name}"), bytes).expect("a corpus file");
}

fn abi() {
    let sets: [&[&str]; 4] = [
        &[],
        &["https://example.com/bundle"],
        &["https://a.example/x", "kps:abc", ""],
        &[
            "\u{e9}t\u{e9}",
            "a much longer resolver URL that spans more than one ABI word of thirty-two bytes",
        ],
    ];
    for (index, set) in sets.iter().enumerate() {
        let strings: Vec<String> = set.iter().map(|text| (*text).to_owned()).collect();
        let mut input = vec![1];
        input.extend((strings,).abi_encode_params());
        write("abi", &format!("strings-{index}"), &input);
    }
    let mut invalid = vec![1];
    invalid.extend((vec![String::from("ab")],).abi_encode_params());
    let last = invalid.len() - 31;
    invalid[last] = 0xff;
    write("abi", "strings-invalid-utf8", &invalid);
    let mut word = vec![1];
    word.extend([0xab; 12]);
    word.extend([0x11; 20]);
    write("abi", "address-dirty", &word);
    let mut structured = vec![0];
    structured.extend([0x5a; 32]);
    structured.extend([2, 3, b'a', b'b', b'c', 1, b'z']);
    structured.extend([0x77; 20]);
    structured.extend([4, 0x60, 0x80, 0x60, 0x40]);
    write("abi", "encode", &structured);
}

fn tx() {
    let keys: [[u8; 32]; 3] = [
        {
            let mut key = [0; 32];
            key[31] = 1;
            key
        },
        [0xac; 32],
        [
            0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
            0xff, 0xfe, 0xba, 0xae, 0xdc, 0xe6, 0xaf, 0x48, 0xa0, 0x3b, 0xbf, 0xd2, 0x5e, 0x8c,
            0xd0, 0x36, 0x41, 0x40,
        ],
    ];
    for (index, key) in keys.iter().enumerate() {
        for shape in 0..4_u8 {
            let mut input = key.to_vec();
            input.push(shape);
            input.extend(31_337_u64.to_le_bytes());
            input.extend((index as u64).to_le_bytes());
            input.extend(1_000_000_u64.to_le_bytes());
            input.extend(2_000_000_001_u128.to_le_bytes());
            input.extend(1_u128.to_le_bytes());
            input.extend([0x5f; 20]);
            input.extend([0x60, 0x80, 0x60, 0x40, 0x52]);
            write("tx", &format!("key-{index}-shape-{shape}"), &input);
        }
    }
}

fn text() {
    let inputs = [
        "0x5FbDB2315678afecb367f032d93F642f64180aa3",
        "5fbdb2315678afecb367f032d93f642f64180aa3",
        "0X5FBDB2315678AFECB367F032D93F642F64180AA3",
        "0x5FbDB2315678afecb367f032d93F642f64180aa",
        "0xac0974bec39a17e36ba4a6b4d238ff944bacb478cbed5efcae784d7bf4f2ff80",
        "ac0974bec39a17e36ba4a6b4d238ff944bacb478cbed5efcae784d7bf4f2ff80",
        "0x0000000000000000000000000000000000000000000000000000000000000000",
        "0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141",
        "0x",
        "",
        "0",
        "0x0",
        "0x01",
        "0o17",
        "0O17",
        "0b101",
        "0B101",
        "1_000_000",
        "_",
        "0x_",
        "115792089237316195423570985008687907853269984665640564039457584007913129639935",
        "115792089237316195423570985008687907853269984665640564039457584007913129639936",
        "0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
        "0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
        " 1",
        "+1",
        "-1",
        "0xg",
        "1e3",
    ];
    for (index, input) in inputs.iter().enumerate() {
        write("text", &format!("{index:02}"), input.as_bytes());
    }
}

fn rpc() {
    let replies = [
        r#"{"jsonrpc":"2.0","id":1,"result":"0x7a69"}"#,
        r#"{"jsonrpc":"2.0","id":1,"result":"0x"}"#,
        r#"{"jsonrpc":"2.0","id":1,"result":"8da5cb5b"}"#,
        r#"{"jsonrpc":"2.0","id":1,"result":null}"#,
        r#"{"jsonrpc":"2.0","id":1,"result":12}"#,
        r#"{"jsonrpc":"2.0","id":1,"result":1.5}"#,
        r#"{"jsonrpc":"2.0","id":1,"result":18446744073709551616}"#,
        r#"{"jsonrpc":"2.0","id":1,"error":{"code":-32000,"message":"execution reverted"}}"#,
        r#"{"jsonrpc":"2.0","id":1,"error":{"code":3.0,"message":7}}"#,
        r#"{"jsonrpc":"2.0","id":1,"error":null,"result":"0x1"}"#,
        r#"{"jsonrpc":"2.0","id":1}"#,
        "[1,2]",
        r#"{"result":"0x1","result":"0x2"}"#,
        r#"{"result":"\u00e9\ud83d\ude00"}"#,
        r#"{"jsonrpc":"2.0","id":1,"result":{"oldestBlock":"0x1","baseFeePerGas":["0x3b9aca00","0x342770c0","0x2da282a8"],"gasUsedRatio":[0.0,0.5],"reward":[["0x0"],["0x3b9aca00"]]}}"#,
        r#"{"jsonrpc":"2.0","id":1,"result":{"baseFeePerGas":["0x1","0x0"],"gasUsedRatio":null}}"#,
        r#"{"jsonrpc":"2.0","id":1,"result":{"baseFeePerGas":["0x1"],"reward":[["0x5","0x9"],["0x7"],[]]}}"#,
        r#"{"jsonrpc":"2.0","id":1,"result":{"baseFeePerGas":["0xffffffffffffffffffffffffffffffff","0xffffffffffffffffffffffffffffffff"],"gasUsedRatio":[1],"reward":[["0xffffffffffffffffffffffffffffffff"],["0xfffffffffffffffffffffffffffffffe"]]}}"#,
        r#"{"jsonrpc":"2.0","id":1,"result":{"baseFeePerGas":[12,"0xa"],"gasUsedRatio":[],"blobGasUsedRatio":[0.1],"baseFeePerBlobGas":["0x1"]}}"#,
    ];
    for (index, reply) in replies.iter().enumerate() {
        let mut input = vec![1];
        input.extend(reply.as_bytes());
        write("rpc", &format!("reply-{index:02}"), &input);
    }
    let mut body = vec![0];
    body.extend([0x11; 20]);
    body.extend([0x22; 20]);
    body.extend([1, 4, 0x8d, 0xa5, 0xcb, 0x5b]);
    body.extend(br#"{"jsonrpc":"2.0","id":1,"result":"0x1"}"#);
    write("rpc", "bodies", &body);
}

fn form() {
    let inputs = [
        "module\u{2}contract\u{1}action\u{2}verifysourcecode\u{1}codeformat\u{2}solidity-standard-json-input",
        "sourceCode\u{2}{\"language\":\"Solidity\",\"sources\":{\"a.sol\":{\"content\":\"x = 1 & y;\"}}}",
        "apikey\u{2}ABC DEF+/=?&\u{1}k\u{e9}y\u{2}\u{1f600}",
        "",
        "\u{1}\u{2}",
    ];
    for (index, input) in inputs.iter().enumerate() {
        write("form", &format!("{index}"), input.as_bytes());
    }
}

fn main() {
    abi();
    tx();
    text();
    rpc();
    form();
    let mut max = vec![0xff; 64];
    max.extend([0xff; 24]);
    write("u256", "max", &max);
    write("u256", "zero", &[0; 88]);
}
