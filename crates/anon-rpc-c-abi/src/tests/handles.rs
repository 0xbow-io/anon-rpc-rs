//! Statuses, handles and the panic boundary.

#[allow(clippy::wildcard_imports)]
use super::*;

#[test]
fn statuses_follow_the_specification_codes() {
    let spec =
        std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/../../SPEC.md")).unwrap();
    let union = spec
        .split_once("export type KpsErrorCode =")
        .and_then(|(_, rest)| rest.split_once(';'))
        .unwrap()
        .0;
    let expected: Vec<&str> = union.split('"').skip(1).step_by(2).collect();
    assert_eq!(ERROR_CODES, &expected[..]);

    let codes = [
        ErrorCode::Cancelled,
        ErrorCode::Closed,
        ErrorCode::Reset,
        ErrorCode::Timeout,
        ErrorCode::NetworkError,
        ErrorCode::ProtocolError,
        ErrorCode::Unsupported,
        ErrorCode::TooLarge,
        ErrorCode::QueueFull,
        ErrorCode::PermissionDenied,
        ErrorCode::InternalError,
    ];
    let spellings: Vec<&str> = codes.iter().map(|code| code.as_str()).collect();
    assert_eq!(ERROR_CODES, &spellings[..]);

    for (i, code) in codes.iter().enumerate() {
        assert_eq!(status(*code), i as AnonRpcStatus + 1);
    }
    assert_eq!(status(ErrorCode::Cancelled), ANON_RPC_STATUS_CANCELLED);
    assert_eq!(status(ErrorCode::Unsupported), ANON_RPC_STATUS_UNSUPPORTED);
    assert_eq!(
        status(ErrorCode::InternalError),
        ANON_RPC_STATUS_INTERNAL_ERROR
    );
}

#[test]
fn unknown_freed_and_mistyped_handles_are_invalid() {
    assert_eq!(anon_rpc_worker_close(0), ANON_RPC_STATUS_INVALID_HANDLE);
    assert_eq!(
        anon_rpc_operation_cancel(u64::MAX),
        ANON_RPC_STATUS_INVALID_HANDLE
    );

    let worker = direct_worker();
    assert_eq!(anon_rpc_body_free(worker), ANON_RPC_STATUS_INVALID_HANDLE);
    assert_eq!(anon_rpc_worker_free(worker), ANON_RPC_STATUS_OK);
    assert_eq!(anon_rpc_worker_free(worker), ANON_RPC_STATUS_INVALID_HANDLE);
    let mut operation = 0;
    assert_eq!(
        unsafe { anon_rpc_worker_ready(worker, &mut operation) },
        ANON_RPC_STATUS_INVALID_HANDLE
    );
}

#[test]
fn a_panic_inside_an_export_returns_internal_error() {
    let worker = direct_worker();
    let mut operation = 0;
    unsafe { anon_rpc_worker_ready(worker, &mut operation) };

    // A blocking wait on a thread that runs a Tokio runtime panics inside
    // the library.
    let mut out = empty();
    let status = tokio::runtime::Builder::new_current_thread()
        .build()
        .unwrap()
        .block_on(async { unsafe { anon_rpc_operation_wait(operation, &mut out) } });
    assert_eq!(status, ANON_RPC_STATUS_INTERNAL_ERROR);
    assert_eq!(json(out)["code"], "internal-error");

    assert_eq!(wait(operation).0, ANON_RPC_STATUS_OK);
    anon_rpc_operation_free(operation);
    anon_rpc_worker_free(worker);
}
