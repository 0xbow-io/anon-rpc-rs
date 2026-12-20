use anon_rpc::{Body, ErrorCode, Redirect, Request};
use http_body_util::BodyExt as _;
use hyper::{
    StatusCode,
    body::Incoming,
    header::{AUTHORIZATION, CONTENT_TYPE, LOCATION},
};

use super::{Fake, HttpResponse, Server, get, read_text, serve, text};

async fn handle(request: hyper::Request<Incoming>) -> HttpResponse {
    let path = request.uri().path().to_owned();
    if let Some(status) = path.strip_prefix("/go/") {
        let status = StatusCode::from_bytes(status.as_bytes()).unwrap();
        let target = request.uri().query().unwrap().to_owned();
        let mut response = text(status, "");
        response
            .headers_mut()
            .insert(LOCATION, target.parse().unwrap());
        return response;
    }
    if let Some(n) = path.strip_prefix("/hops/") {
        let n: u32 = n.parse().unwrap();
        if n == 0 {
            return text(StatusCode::OK, "done");
        }
        let mut response = text(StatusCode::FOUND, "");
        let target = format!("/hops/{}", n - 1);
        response
            .headers_mut()
            .insert(LOCATION, target.parse().unwrap());
        return response;
    }
    if path == "/early" {
        return text(StatusCode::PAYLOAD_TOO_LARGE, "too large");
    }
    if path == "/auth" {
        let auth = request
            .headers()
            .get(AUTHORIZATION)
            .map_or("none".to_owned(), |v| v.to_str().unwrap().to_owned());
        return text(StatusCode::OK, auth);
    }
    let method = request.method().clone();
    let content_type = request
        .headers()
        .get(CONTENT_TYPE)
        .map_or(String::new(), |v| v.to_str().unwrap().to_owned());
    let body = request.into_body().collect().await.unwrap().to_bytes();
    let body = String::from_utf8(body.to_vec()).unwrap();
    text(StatusCode::OK, format!("{method}|{body}|{content_type}"))
}

async fn server() -> Server {
    serve(handle).await
}

fn post(url: &str, body: Body) -> Request {
    Request::post(url)
        .header("content-type", "text/plain")
        .unwrap()
        .with_body(body)
}

#[tokio::test]
async fn follows_a_redirect() {
    let server = server().await;
    let worker = Fake::ready().worker();

    let response = worker
        .fetch(get(&server.url("/go/302?/echo")))
        .await
        .unwrap();

    assert_eq!(response.status(), 200);
    assert_eq!(response.url(), server.url("/echo"));
    assert_eq!(read_text(response).await, "GET||");
}

#[tokio::test]
async fn a_303_turns_a_post_into_a_bodyless_get() {
    let server = server().await;
    let worker = Fake::ready().worker();

    let response = worker
        .fetch(post(&server.url("/go/303?/echo"), Body::from("data")))
        .await
        .unwrap();

    assert_eq!(read_text(response).await, "GET||");
}

#[tokio::test]
async fn a_307_resends_the_body() {
    let server = server().await;
    let worker = Fake::ready().worker();

    let response = worker
        .fetch(post(&server.url("/go/307?/echo"), Body::from("data")))
        .await
        .unwrap();

    assert_eq!(read_text(response).await, "POST|data|text/plain");
}

struct Chunks(std::vec::IntoIter<Vec<u8>>);

impl anon_rpc::Stream for Chunks {
    type Item = Result<Vec<u8>, anon_rpc::Error>;

    fn poll_next(
        self: std::pin::Pin<&mut Self>,
        _cx: &mut std::task::Context<'_>,
    ) -> std::task::Poll<Option<Self::Item>> {
        std::task::Poll::Ready(self.get_mut().0.next().map(Ok))
    }
}

#[tokio::test]
async fn sends_a_streamed_body_chunked() {
    let server = server().await;
    let worker = Fake::ready().worker();
    let chunks = Chunks(vec![b"da".to_vec(), b"ta".to_vec()].into_iter());

    let response = worker
        .fetch(post(&server.url("/echo"), Body::from_stream(chunks)))
        .await
        .unwrap();

    assert_eq!(read_text(response).await, "POST|data|text/plain");
}

struct Stalled(Option<Vec<u8>>);

impl anon_rpc::Stream for Stalled {
    type Item = Result<Vec<u8>, anon_rpc::Error>;

    fn poll_next(
        self: std::pin::Pin<&mut Self>,
        _cx: &mut std::task::Context<'_>,
    ) -> std::task::Poll<Option<Self::Item>> {
        match self.get_mut().0.take() {
            Some(chunk) => std::task::Poll::Ready(Some(Ok(chunk))),
            None => std::task::Poll::Pending,
        }
    }
}

#[tokio::test]
async fn reads_an_answer_sent_before_the_streamed_body_ends() {
    let server = server().await;
    let worker = Fake::ready().worker();
    let body = Body::from_stream(Stalled(Some(b"partial".to_vec())));

    let fetched = tokio::time::timeout(
        std::time::Duration::from_secs(5),
        worker.fetch(post(&server.url("/early"), body)),
    )
    .await
    .expect("the answer arrives while the body stalls")
    .unwrap();

    assert_eq!(fetched.status(), 413);
    assert_eq!(read_text(fetched).await, "too large");
}

#[tokio::test]
async fn a_307_cannot_resend_a_stream() {
    let server = server().await;
    let worker = Fake::ready().worker();
    let chunks = Chunks(vec![b"data".to_vec()].into_iter());

    let error = worker
        .fetch(post(
            &server.url("/go/307?/echo"),
            Body::from_stream(chunks),
        ))
        .await
        .unwrap_err();

    assert_eq!(error.code(), ErrorCode::Unsupported);
}

#[tokio::test]
async fn manual_mode_returns_the_redirect() {
    let server = server().await;
    let worker = Fake::ready().worker();
    let url = server.url("/go/302?/echo");

    let response = worker
        .fetch(get(&url).with_redirect(Redirect::Manual))
        .await
        .unwrap();

    assert_eq!(response.status(), 302);
    assert_eq!(response.headers().get("location"), Some(&b"/echo"[..]));
    assert_eq!(response.url(), url);
}

#[tokio::test]
async fn error_mode_fails_on_a_redirect() {
    let server = server().await;
    let worker = Fake::ready().worker();

    let error = worker
        .fetch(get(&server.url("/go/302?/echo")).with_redirect(Redirect::Error))
        .await
        .unwrap_err();

    assert_eq!(error.code(), ErrorCode::NetworkError);
}

#[tokio::test]
async fn follows_twenty_redirects_and_fails_on_the_twenty_first() {
    let server = server().await;
    let worker = Fake::ready().worker();

    let response = worker.fetch(get(&server.url("/hops/20"))).await.unwrap();
    assert_eq!(read_text(response).await, "done");

    let error = worker
        .fetch(get(&server.url("/hops/21")))
        .await
        .unwrap_err();
    assert_eq!(error.code(), ErrorCode::NetworkError);
}

#[tokio::test]
async fn a_cross_origin_redirect_drops_authorization() {
    let server = server().await;
    let other = self::server().await;
    let worker = Fake::ready().worker();
    let with_auth = |url: String| {
        Request::get(url)
            .header("authorization", "Bearer secret")
            .unwrap()
    };

    let same = worker
        .fetch(with_auth(server.url("/go/302?/auth")))
        .await
        .unwrap();
    assert_eq!(read_text(same).await, "Bearer secret");

    let cross = format!("/go/302?{}", other.url("/auth"));
    let cross = worker.fetch(with_auth(server.url(&cross))).await.unwrap();
    assert_eq!(read_text(cross).await, "none");
}
