//! The guest's KPS capability, through the test worker's echo route.

use http::{Request, StatusCode};

use super::{TEST_WORKER, guest, promptly};
use crate::{
    Body,
    tests::{
        kps::{echo, kps_server},
        read_text,
    },
};

/// Rewrites a call to `http://kps-echo.invalid/` into test-worker's
/// `kps+echo://<x-kps-addr>`, a URL `http::Uri` cannot hold, because a KPS
/// address carries two colons.
const KPS_ECHO_URL: &str = r#"
const acceptCall = anonRpcWorker.acceptCall.bind(anonRpcWorker);
anonRpcWorker.acceptCall = async (opts) => {
  const call = await acceptCall(opts);
  const addr = call.requestInit.headers.find(([k]) => k === "x-kps-addr")?.[1];
  return addr ? Object.assign(Object.create(call), { url: `kps+echo://${addr}` }) : call;
};
"#;

#[tokio::test]
async fn round_trips_kps_echo_through_the_test_worker() {
    let echo = kps_server(echo);
    let guest = guest(&format!("{KPS_ECHO_URL}\n{TEST_WORKER}"));
    for (via, count) in [("open", "1"), ("dial", "2")] {
        let request = Request::post("http://kps-echo.invalid/")
            .header("x-kps-addr", &echo.addr)
            .header("x-kps-via", via)
            .body(Body::from("ping over kps"))
            .unwrap();
        let response = promptly(guest.worker.fetch(request)).await.unwrap();
        assert_eq!(response.status(), StatusCode::OK);
        assert_eq!(response.headers()["x-anon-rpc-call-count"], count);
        assert_eq!(
            response.headers().contains_key("x-kps-remote"),
            via == "dial"
        );
        assert_eq!(read_text(response).await, "ping over kps");
    }
}
