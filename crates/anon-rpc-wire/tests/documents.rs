use anon_rpc_wire::{
    BufferedRequest, BufferedResponse, Failure, HttpProviderInit, LogEntry, LogLevel, PoolGroup,
    PoolInit, ProviderRequest, ProviderResponse, Redirect, ReplacingInit, RequestHead,
    ResponseHead, RpcCall, SpecifierInit, TorInit, WorkerSettings, WorkerStart,
};
use json::{Decode, Value};

fn outcome<T: Decode + anon_rpc_wire::Document>(document: &str) -> Result<String, String> {
    let parsed = anon_rpc_wire::parse::<T>(document.as_bytes(), "case")
        .map_err(|error| error.message().to_owned())?;
    Ok(String::from_utf8(anon_rpc_wire::render(&parsed)).unwrap())
}

fn read(name: &str, document: &str) -> Result<String, String> {
    match name {
        "Redirect" => outcome::<Redirect>(document),
        "LogLevel" => outcome::<LogLevel>(document),
        "LogEntry" => outcome::<LogEntry>(document),
        "TorInit" => outcome::<TorInit>(document),
        "WorkerSettings" => outcome::<WorkerSettings>(document),
        "SpecifierInit" => outcome::<SpecifierInit>(document),
        "WorkerStart" => outcome::<WorkerStart>(document),
        "ReplacingInit" => outcome::<ReplacingInit>(document),
        "PoolInit" => outcome::<PoolInit>(document),
        "PoolGroup" => outcome::<PoolGroup>(document),
        "RequestHead" => outcome::<RequestHead>(document),
        "ResponseHead" => outcome::<ResponseHead>(document),
        "BufferedRequest" => outcome::<BufferedRequest>(document),
        "BufferedResponse" => outcome::<BufferedResponse>(document),
        "ProviderRequest" => outcome::<ProviderRequest>(document),
        "ProviderResponse" => outcome::<ProviderResponse>(document),
        "HttpProviderInit" => outcome::<HttpProviderInit>(document),
        "RpcCall" => outcome::<RpcCall>(document),
        "Failure" => outcome::<Failure>(document),
        _ => panic!("no codec for {name}"),
    }
}

#[test]
fn documents_read_and_render_as_the_serde_codec_did() {
    let vectors: Value = json::from_str(include_str!("../vectors/documents.json")).unwrap();
    let cases = vectors["cases"].as_array().unwrap();
    assert!(
        cases.len() > 400,
        "the vector file holds {} cases",
        cases.len()
    );
    for case in cases {
        let name = case["type"].as_str().unwrap();
        let document = case["document"].as_str().unwrap();
        let expected = match (case["rendered"].as_str(), case["error"].as_str()) {
            (Some(rendered), None) => Ok(rendered.to_owned()),
            (None, Some(error)) => Err(error.to_owned()),
            _ => panic!("{name}: {document}: a case renders or fails"),
        };
        assert_eq!(read(name, document), expected, "{name}: {document}");
    }
}
