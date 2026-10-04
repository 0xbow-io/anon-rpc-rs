//! The guest's `fetch`, over the plain network under the address policy.

use bytes::Bytes;
use http::{HeaderName, HeaderValue, Method, Request, Uri};
use serde_json::{Value as Json, json};

use super::{
    GuestFetch, Host, Keep, Reply, aborted, header_list, id_of, read_body, text, unknown,
    unsupported,
};
use crate::{Body, Error, ErrorCode, Redirect, ResponseUrl, host::pipe};

impl Host {
    /// The guest's requests to start a fetch and to stream its bodies.
    pub(super) fn fetch(&self, id: u64, method: &str, args: &Json, bytes: Option<Bytes>) {
        match method {
            "fetch" => self.start_fetch(id, args, bytes),
            "fetch.write" => {
                let upload = self
                    .state
                    .borrow()
                    .fetches
                    .get(&id_of(args, "id"))
                    .and_then(|fetch| fetch.upload.clone());
                match upload {
                    Some(upload) => drop(self.spawn(id, async move {
                        upload.write(bytes.unwrap_or_default()).await?;
                        Ok(Reply::default())
                    })),
                    None => self.settle_soon(id, Err(unknown("fetch upload"))),
                }
            }
            "fetch.read" => {
                let fetch = self
                    .state
                    .borrow()
                    .fetches
                    .get(&id_of(args, "id"))
                    .and_then(|fetch| Some((fetch.body.clone()?, fetch.cancel.clone())));
                match fetch {
                    Some((body, cancel)) => drop(self.spawn(id, async move {
                        tokio::select! {
                            () = cancel.cancelled() => Err(aborted()),
                            read = read_body(body) => read,
                        }
                    })),
                    None => self.settle_soon(id, Err(unknown("fetch body"))),
                }
            }
            _ => self.settle_soon(id, Err(unsupported(method))),
        }
    }

    /// The guest's events that end a fetch's upload or abort the fetch.
    pub(super) fn fetch_event(&self, method: &str, args: &Json) {
        match method {
            "fetch.end" => {
                let upload = self
                    .state
                    .borrow_mut()
                    .fetches
                    .get_mut(&id_of(args, "id"))
                    .and_then(|fetch| fetch.upload.take());
                if let Some(upload) = upload {
                    upload.finish();
                }
            }
            "fetch.abort" | "fetch.cancel" => {
                let fetch = self.state.borrow_mut().fetches.remove(&id_of(args, "id"));
                if let Some(fetch) = fetch {
                    fetch.cancel.cancel();
                    if let Some(upload) = fetch.upload {
                        upload.fail(aborted());
                    }
                }
            }
            _ => {}
        }
    }

    /// The guest's `fetch`, over the plain network under the address policy.
    fn start_fetch(&self, id: u64, args: &Json, bytes: Option<Bytes>) {
        let fetch = id_of(args, "id");
        let request = guest_request(args, bytes);
        let mut entry = GuestFetch::default();
        let request = request.map(|mut request| {
            if args.get("body").and_then(Json::as_str) == Some("stream") {
                let (writer, body, _) = pipe::pipe(self.shared.termination());
                entry.upload = Some(writer);
                *request.body_mut() = body;
            }
            request
        });
        let request = match request {
            Ok(request) => request,
            Err(error) => return self.settle_soon(id, Err(error)),
        };
        let cancel = entry.cancel.clone();
        self.state.borrow_mut().fetches.insert(fetch, entry);
        let network = self.network.clone();
        self.spawn(id, async move {
            let response = tokio::select! {
                () = cancel.cancelled() => return Err(aborted()),
                response = network.fetch(request) => response?,
            };
            let url = response
                .extensions()
                .get::<ResponseUrl>()
                .map(|url| url.0.to_string())
                .unwrap_or_default();
            let headers: Vec<Json> = response
                .headers()
                .iter()
                .map(|(name, value)| {
                    json!([name.as_str(), String::from_utf8_lossy(value.as_bytes())])
                })
                .collect();
            let status = response.status();
            Ok(Reply {
                value: Some(json!({
                    "status": status.as_u16(),
                    "statusText": status.canonical_reason().unwrap_or_default(),
                    "headers": headers,
                    "url": url,
                    "body": "stream",
                })),
                bytes: None,
                keep: Some(Keep::FetchBody(fetch, response.into_body())),
            })
        });
    }
}

/// The request a guest's `fetch` describes.
fn guest_request(args: &Json, bytes: Option<Bytes>) -> Result<Request<Body>, Error> {
    let invalid = |what: &str| Error::new(ErrorCode::Unsupported, format!("fetch: invalid {what}"));
    let method =
        Method::from_bytes(text(args, "method").as_bytes()).map_err(|_| invalid("method"))?;
    let uri: Uri = text(args, "url").parse().map_err(|_| invalid("URL"))?;
    let mut request = Request::new(Body::from(bytes.unwrap_or_default()));
    *request.method_mut() = method;
    *request.uri_mut() = uri;
    for (name, value) in header_list(&args["headers"]) {
        let name = HeaderName::try_from(name).map_err(|_| invalid("header"))?;
        let value = HeaderValue::try_from(value).map_err(|_| invalid("header"))?;
        request.headers_mut().append(name, value);
    }
    if let Some(redirect) = args
        .get("redirect")
        .and_then(Json::as_str)
        .and_then(redirect_of)
    {
        request.extensions_mut().insert(redirect);
    }
    Ok(request)
}

fn redirect_of(name: &str) -> Option<Redirect> {
    match name {
        "follow" => Some(Redirect::Follow),
        "manual" => Some(Redirect::Manual),
        "error" => Some(Redirect::Error),
        _ => None,
    }
}
