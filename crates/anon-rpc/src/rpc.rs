use std::{future::Future, pin::Pin};

use json::{Value, Writer};

use crate::{AnonRpcWorker, Body, Error, ErrorCode, Request};

const REQUEST_ROOM: usize = 128;

pub type BoxFuture<'a, T> = Pin<Box<dyn Future<Output = T> + Send + 'a>>;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Address([u8; 20]);

impl Address {
    pub fn as_bytes(&self) -> &[u8; 20] {
        &self.0
    }
}

impl From<[u8; 20]> for Address {
    fn from(bytes: [u8; 20]) -> Self {
        Self(bytes)
    }
}

impl std::str::FromStr for Address {
    type Err = Error;

    fn from_str(text: &str) -> Result<Self, Error> {
        let invalid = || {
            Error::new(
                ErrorCode::Unsupported,
                "an address is 0x followed by 40 hexadecimal digits",
            )
        };
        let digits = text.strip_prefix("0x").ok_or_else(invalid)?;
        let bytes = crate::specifier::hex(digits).ok_or_else(invalid)?;
        Ok(Self(bytes.try_into().map_err(|_| invalid())?))
    }
}

impl std::fmt::Display for Address {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "0x{}", crate::specifier::to_hex(&self.0))
    }
}

impl std::fmt::Debug for Address {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "Address({self})")
    }
}

fn request_body(method: &str, params: &Value) -> String {
    let mut writer = Writer::with_capacity(REQUEST_ROOM + method.len());
    writer.raw(r#"{"id":1,"jsonrpc":"2.0","method":"#);
    writer.str(method);
    writer.raw(r#","params":"#);
    json::Encode::encode(params, &mut writer);
    writer.raw("}");
    writer.into_string()
}

pub trait RpcProvider: Send + Sync {
    fn request<'a>(&'a self, method: &'a str, params: Value)
    -> BoxFuture<'a, Result<Value, Error>>;
}

pub struct HttpRpcProvider {
    url: String,
    network: AnonRpcWorker,
}

impl HttpRpcProvider {
    pub fn new(url: impl Into<String>) -> Self {
        Self {
            url: url.into(),
            network: AnonRpcWorker::plain(true),
        }
    }
}

impl std::fmt::Debug for HttpRpcProvider {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("HttpRpcProvider")
            .field("url", &self.url)
            .finish_non_exhaustive()
    }
}

impl RpcProvider for HttpRpcProvider {
    fn request<'a>(
        &'a self,
        method: &'a str,
        params: Value,
    ) -> BoxFuture<'a, Result<Value, Error>> {
        Box::pin(async move {
            let request = Request::post(self.url.as_str())
                .header("content-type", "application/json")
                .map_err(|_| Error::provider("invalid RPC provider URL"))?
                .with_body(Body::from(request_body(method, &params)));
            let response = self.network.fetch(request).await?;
            let status = response.status();
            if !(200..300).contains(&status) {
                return Err(Error::provider(format!(
                    "RPC provider answered HTTP {status}"
                )));
            }
            let bytes = response.into_body().bytes().await?;
            let mut reply: Value = json::from_slice(&bytes)
                .map_err(|_| Error::provider("RPC provider answered with invalid JSON"))?;
            if let Some(error) = reply.get("error") {
                let code = error.get("code").and_then(Value::as_i64).unwrap_or(0);
                let message = error.get("message").and_then(Value::as_str).unwrap_or("");
                return Err(Error::provider(format!("RPC error {code}: {message}")));
            }
            reply
                .get_mut("result")
                .map(Value::take)
                .ok_or_else(|| Error::provider("RPC provider answered without a result"))
        })
    }
}
