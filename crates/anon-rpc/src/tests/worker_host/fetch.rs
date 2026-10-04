//! The guest's `fetch` and the bodies it streams in both directions.

use std::{
    convert::Infallible,
    sync::{Arc, Mutex},
};

use bytes::Bytes;
use http::{Request, StatusCode};
use http_body_util::BodyExt as _;
use tokio::sync::{mpsc, oneshot};

use super::{STREAMING, ask, guest, guest_with, promptly, serving};
use crate::{
    Body,
    tests::{get, read_text, serve, streaming, text},
};

fn stream_of(mut chunks: mpsc::Receiver<Bytes>) -> Body {
    Body::from_stream(futures_util::stream::poll_fn(move |cx| {
        chunks
            .poll_recv(cx)
            .map(|chunk| chunk.map(Ok::<_, Infallible>))
    }))
}

#[tokio::test]
async fn streams_a_response_body_before_the_server_ends_it() {
    let (chunks, receiver) = mpsc::channel(1);
    let receiver = Arc::new(Mutex::new(Some(receiver)));
    let server = serve(move |_: Request<hyper::body::Incoming>| {
        let receiver = receiver.lock().unwrap().take().unwrap();
        async move { streaming(receiver) }
    })
    .await;
    let guest = guest(STREAMING);
    chunks.send(Bytes::from_static(b"first")).await.unwrap();

    let response = promptly(guest.worker.fetch(get(&server.url("/"))))
        .await
        .unwrap();
    let mut body = response.into_body();
    let first = promptly(body.frame()).await.unwrap().unwrap();
    assert_eq!(first.into_data().unwrap(), "first");
    chunks.send(Bytes::from_static(b"second")).await.unwrap();
    drop(chunks);
    assert_eq!(promptly(body.collect()).await.unwrap().to_bytes(), "second");
}

#[tokio::test]
async fn streams_an_upload_to_the_server_before_its_producer_finishes() {
    let (seen, first) = oneshot::channel::<Bytes>();
    let seen = Arc::new(Mutex::new(Some(seen)));
    let server = serve(move |request: Request<hyper::body::Incoming>| {
        let seen = seen.lock().unwrap().take();
        async move {
            let mut body = request.into_body();
            let first = body.frame().await.unwrap().unwrap().into_data().unwrap();
            seen.unwrap().send(first.clone()).unwrap();
            let rest = body.collect().await.unwrap().to_bytes();
            text(StatusCode::OK, [first, rest].concat())
        }
    })
    .await;
    let guest = guest(STREAMING);
    let (producer, chunks) = mpsc::channel(1);
    let request = Request::post(server.url("/upload"))
        .body(stream_of(chunks))
        .unwrap();
    let worker = guest.worker.clone();
    let response = tokio::spawn(async move { worker.fetch(request).await });

    producer.send(Bytes::from_static(b"first")).await.unwrap();
    assert_eq!(promptly(first).await.unwrap(), "first");
    producer.send(Bytes::from_static(b" second")).await.unwrap();
    drop(producer);
    let response = promptly(response).await.unwrap().unwrap();
    assert_eq!(read_text(response).await, "first second");
}

#[tokio::test]
async fn guest_fetch_refuses_private_networks_unless_allowed() {
    let server =
        serve(|_: Request<hyper::body::Incoming>| async { text(StatusCode::OK, "reached") }).await;
    let probe = serving(&format!(
        r#"async () => {{
  const out = [];
  for (const url of [{loopback:?}, {localhost:?}]) {{
    try {{ out.push(await (await fetch(url)).text()); }} catch (e) {{ out.push(e.code); }}
  }}
  return out.join(",");
}}"#,
        loopback = server.url("/").replace("localhost", "127.0.0.1"),
        localhost = server.url("/"),
    ));
    let refused = guest_with(&probe, |init| init.allow_private_networks = false);
    assert_eq!(
        ask(&refused.worker, "http://x.invalid/").await,
        "permission-denied,permission-denied"
    );
    let allowed = guest(&probe);
    assert_eq!(
        ask(&allowed.worker, "http://x.invalid/").await,
        "reached,reached"
    );
}
