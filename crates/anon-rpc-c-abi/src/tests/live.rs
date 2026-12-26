use super::{
    ANON_RPC_STATUS_OK, anon_rpc_body_free, anon_rpc_operation_free, anon_rpc_worker_free,
    anon_rpc_worker_tor, empty, fetch, json, read, ready, response_body,
};

const CHECK: &str = "https://check.torproject.org/api/ip";
const BODY_READS_MAX: usize = 64;

#[test]
#[ignore = "uses the live Tor network"]
fn a_tor_worker_fetches_over_tor_through_the_c_abi() {
    let root = std::env::temp_dir().join(format!("anon-rpc-c-abi-live-{}", std::process::id()));
    let init = format!(
        r#"{{"state_dir":{:?},"cache_dir":{:?}}}"#,
        root.join("state").display().to_string(),
        root.join("cache").display().to_string()
    );
    let (mut worker, mut error) = (0, empty());
    let status =
        unsafe { anon_rpc_worker_tor(init.as_ptr(), init.len(), &raw mut worker, &raw mut error) };
    assert_eq!(status, ANON_RPC_STATUS_OK, "{}", json(error));
    ready(worker);

    let operation = fetch(worker, CHECK);
    let body = response_body(operation);
    let mut text = Vec::new();
    for _ in 0..BODY_READS_MAX {
        let (status, bytes, error) = read(body);
        assert_eq!(status, ANON_RPC_STATUS_OK, "{error}");
        if bytes.is_empty() {
            break;
        }
        text.extend(bytes);
    }
    let text = String::from_utf8_lossy(&text);
    assert!(text.contains("\"IsTor\":true"), "{text}");

    anon_rpc_body_free(body);
    anon_rpc_operation_free(operation);
    anon_rpc_worker_free(worker);
    let _ = std::fs::remove_dir_all(root);
}
