use std::convert::Infallible;

use bytes::Bytes;
use http::{
    Request, Response, StatusCode,
    header::{AUTHORIZATION, CONTENT_TYPE, LOCATION},
};
use http_body_util::BodyExt as _;
use hyper::body::Incoming;

use super::{Fake, Server, TestBody, get, read_text, serve, text};
use crate::{Body, ErrorCode, Redirect, ResponseUrl};

/// `/go/<status>?<target>` redirects to `<target>` with `<status>`;
/// `/hops/<n>` redirects to `/hops/<n - 1>` until `/hops/0`; `/echo` answers
/// `<method>|<body>|<content-type>`; `/auth` answers the `Authorization`
/// header or `none`.
async fn handle(request: Request<Incoming>) -> Response<TestBody> {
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

fn post(url: &str, body: Body) -> Request<Body> {
    Request::post(url)
        .header(CONTENT_TYPE, "text/plain")
        .body(body)
        .unwrap()
}

fn with_mode(mut request: Request<Body>, mode: Redirect) -> Request<Body> {
    request.extensions_mut().insert(mode);
    request
}

#[tokio::test]
async fn follows_a_redirect() {
    let server = server().await;
    let worker = Fake::ready().worker();

    let response = worker
        .fetch(get(&server.url("/go/302?/echo")))
        .await
        .unwrap();

    assert_eq!(response.status(), StatusCode::OK);
    let url = &response.extensions().get::<ResponseUrl>().unwrap().0;
    assert_eq!(url.to_string(), server.url("/echo"));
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

#[tokio::test]
async fn a_307_cannot_resend_a_stream() {
    let server = server().await;
    let worker = Fake::ready().worker();
    let chunks = futures_util::stream::iter([Ok::<_, Infallible>(Bytes::from("data"))]);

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
        .fetch(with_mode(get(&url), Redirect::Manual))
        .await
        .unwrap();

    assert_eq!(response.status(), StatusCode::FOUND);
    assert_eq!(response.headers()[LOCATION], "/echo");
    assert_eq!(
        response
            .extensions()
            .get::<ResponseUrl>()
            .unwrap()
            .0
            .to_string(),
        url
    );
}

#[tokio::test]
async fn error_mode_fails_on_a_redirect() {
    let server = server().await;
    let worker = Fake::ready().worker();

    let error = worker
        .fetch(with_mode(
            get(&server.url("/go/302?/echo")),
            Redirect::Error,
        ))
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
            .header(AUTHORIZATION, "Bearer secret")
            .body(Body::empty())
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
