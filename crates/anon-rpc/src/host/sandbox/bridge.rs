//! The bridge between the guest and the host: the raw functions the host
//! installs, the JavaScript that wraps them, and the values that cross it.

use std::rc::Rc;

use bytes::Bytes;
use rquickjs::{
    Array, ArrayBuffer, Ctx, Exception, Function, Object, Persistent, Promise, TypedArray,
    function::Opt,
};
use serde_json::{Value as Json, json};

use super::Host;
use crate::host::Value;

/// Hands the bridge's bytes to the host as strings of one character per
/// byte, which the host reads without touching guest memory, and installs
/// `__host_send` and `__host_request` over the raw functions.
const BRIDGE: &str = r#"
(function (send, request) {
  "use strict";
  const U8 = Uint8Array;
  const fromCharCode = String.fromCharCode;
  const apply = Reflect.apply;
  const latin1 = (buffer) => {
    if (buffer === null || buffer === undefined) return null;
    const bytes = new U8(buffer);
    let text = "";
    for (let i = 0; i < bytes.length; i += 8192) {
      text += apply(fromCharCode, null, bytes.subarray(i, i + 8192));
    }
    return text;
  };
  globalThis.__host_send = (method, args, bytes) => send(method, args, latin1(bytes));
  globalThis.__host_request = (method, args, bytes) => request(method, args, latin1(bytes));
})(globalThis.__host_send_raw, globalThis.__host_request_raw);
delete globalThis.__host_send_raw;
delete globalThis.__host_request_raw;
"#;

/// Install the host functions and the capabilities the prelude reads.
pub(super) fn install<'js>(
    ctx: &Ctx<'js>,
    host: &Rc<Host>,
    config: Option<&Value>,
) -> rquickjs::Result<()> {
    let globals = ctx.globals();
    let h = host.clone();
    globals.set(
        "__host_send_raw",
        Function::new(
            ctx.clone(),
            move |method: String, args: String, bytes: Opt<Option<String>>| {
                h.event(&method, parse(&args), bytes.0.flatten().map(latin1));
            },
        )?,
    )?;
    let h = host.clone();
    globals.set(
        "__host_request_raw",
        Function::new(
            ctx.clone(),
            move |ctx: Ctx<'js>,
                  method: String,
                  args: String,
                  bytes: Opt<Option<String>>|
                  -> rquickjs::Result<Promise<'js>> {
                let (promise, resolve, reject) = ctx.promise()?;
                let id = {
                    let mut state = h.state.borrow_mut();
                    state.next_id += 1;
                    let id = state.next_id;
                    state.pending.insert(
                        id,
                        (
                            Persistent::save(&ctx, resolve),
                            Persistent::save(&ctx, reject),
                        ),
                    );
                    id
                };
                h.request(id, &method, parse(&args), bytes.0.flatten().map(latin1));
                Ok(promise)
            },
        )?,
    )?;
    ctx.eval::<(), _>(BRIDGE)?;
    globals.set(
        "__host_random",
        Function::new(
            ctx.clone(),
            |ctx: Ctx<'js>, n: f64| -> rquickjs::Result<ArrayBuffer<'js>> {
                let mut bytes = vec![0; n.clamp(0.0, 65536.0) as usize];
                getrandom::fill(&mut bytes)
                    .map_err(|_| Exception::throw_internal(&ctx, "no entropy available"))?;
                ArrayBuffer::new(ctx, bytes)
            },
        )?,
    )?;
    globals.set(
        "__host_url",
        Function::new(ctx.clone(), |input: String, base: Opt<Option<String>>| {
            parse_url(&input, base.0.flatten().as_deref())
        })?,
    )?;
    let capabilities = Object::new(ctx.clone())?;
    capabilities.set("fetch", true)?;
    if let Some(config) = config {
        capabilities.set("config", to_js(ctx, config)?)?;
    }
    globals.set("__host_capabilities", capabilities)?;
    Ok(())
}

fn parse(args: &str) -> Json {
    serde_json::from_str(args).unwrap_or(Json::Null)
}

/// The bytes a bridge string carries, one per character.
fn latin1(text: String) -> Bytes {
    text.chars().map(|c| c as u8).collect()
}

/// A WHATWG URL's parts as the prelude's `URL` reads them, or `None` when
/// `input` does not parse.
fn parse_url(input: &str, base: Option<&str>) -> Option<String> {
    let url = match base {
        Some(base) => url::Url::parse(base).ok()?.join(input).ok()?,
        None => url::Url::parse(input).ok()?,
    };
    let host = url.host_str().unwrap_or_default();
    let port = url.port().map(|p| p.to_string()).unwrap_or_default();
    let query = url.query().map(|q| format!("?{q}")).unwrap_or_default();
    let fragment = url.fragment().map(|f| format!("#{f}")).unwrap_or_default();
    Some(
        json!({
            "href": url.as_str(),
            "protocol": format!("{}:", url.scheme()),
            "username": url.username(),
            "password": url.password().unwrap_or_default(),
            "host": if port.is_empty() { host.to_owned() } else { format!("{host}:{port}") },
            "hostname": host,
            "port": port,
            "pathname": url.path(),
            "search": if query == "?" { String::new() } else { query },
            "hash": if fragment == "#" { String::new() } else { fragment },
            "origin": url.origin().ascii_serialization(),
        })
        .to_string(),
    )
}

/// `value` as the guest receives it.
fn to_js<'js>(ctx: &Ctx<'js>, value: &Value) -> rquickjs::Result<rquickjs::Value<'js>> {
    use rquickjs::IntoJs as _;
    match value {
        Value::Undefined => Ok(rquickjs::Value::new_undefined(ctx.clone())),
        Value::Null => Ok(rquickjs::Value::new_null(ctx.clone())),
        Value::Bool(b) => b.into_js(ctx),
        Value::Number(n) => n.into_js(ctx),
        Value::String(s) => s.as_str().into_js(ctx),
        Value::Bytes(bytes) => Ok(TypedArray::<u8>::new(ctx.clone(), bytes.clone())?.into_value()),
        Value::ArrayBuffer(bytes) => Ok(ArrayBuffer::new(ctx.clone(), bytes.clone())?.into_value()),
        Value::Array(items) => {
            let array = Array::new(ctx.clone())?;
            for (i, item) in items.iter().enumerate() {
                array.set(i, to_js(ctx, item)?)?;
            }
            Ok(array.into_value())
        }
        Value::Map(entries) => {
            let object = Object::new(ctx.clone())?;
            // Defined, not assigned (§9.4), so a `__proto__` entry is an own
            // property and not the prototype.
            for (key, item) in entries {
                let item = rquickjs::object::Property::from(to_js(ctx, item)?)
                    .writable()
                    .enumerable()
                    .configurable();
                object.prop(key.as_str(), item)?;
            }
            Ok(object.into_value())
        }
    }
}
