//! Values that cross the bridge: config into the guest, logs out of it.

use super::{ask, guest, guest_with, promptly, serving};
use crate::{LogArg, LogLevel, Value};

#[tokio::test]
async fn delivers_config_values_intact() {
    let probe = serving(
        r#"() => JSON.stringify({
  type: typeof anonRpcWorker.config,
  bytes: anonRpcWorker.config && anonRpcWorker.config.bytes instanceof Uint8Array
    ? [...anonRpcWorker.config.bytes] : null,
  keys: anonRpcWorker.config ? Object.keys(anonRpcWorker.config) : null,
  plain: anonRpcWorker.config ? Object.getPrototypeOf(anonRpcWorker.config) === Object.prototype : null,
  config: anonRpcWorker.config,
})"#,
    );
    let config = Value::Map(vec![
        ("bytes".into(), Value::Bytes(vec![1, 2, 255])),
        (
            "list".into(),
            Value::Array(vec![
                Value::Number(1.5),
                Value::String("two".into()),
                Value::Null,
                Value::Bool(true),
            ]),
        ),
        (
            "nested".into(),
            Value::Map(vec![("$bytes".into(), Value::String("AQI=".into()))]),
        ),
        (
            "__proto__".into(),
            Value::Map(vec![("inherited".into(), Value::Bool(true))]),
        ),
    ]);
    let configured = guest_with(&probe, |init| init.config = Some(config));
    let report: serde_json::Value =
        serde_json::from_str(&ask(&configured.worker, "http://x.invalid/").await).unwrap();
    assert_eq!(report["type"], "object");
    assert_eq!(report["bytes"], serde_json::json!([1, 2, 255]));
    assert_eq!(
        report["config"]["list"],
        serde_json::json!([1.5, "two", null, true])
    );
    assert_eq!(
        report["config"]["nested"],
        serde_json::json!({"$bytes": "AQI="})
    );
    // Each entry is an own property, as structured clone makes it, so a
    // `__proto__` key never reaches the prototype setter.
    assert_eq!(
        report["keys"],
        serde_json::json!(["bytes", "list", "nested", "__proto__"])
    );
    assert_eq!(report["plain"], true);
    assert_eq!(
        report["config"]["__proto__"],
        serde_json::json!({"inherited": true})
    );

    let bare = guest(&probe);
    let report: serde_json::Value =
        serde_json::from_str(&ask(&bare.worker, "http://x.invalid/").await).unwrap();
    assert_eq!(report["type"], "undefined");

    // §9.4: what JSON cannot carry arrives exactly.
    let exact = guest_with(
        &serving(
            r#"() => {
  const c = anonRpcWorker.config;
  return JSON.stringify([Object.hasOwn(c, "u") && c.u === undefined, Number.isNaN(c.nan), c.inf === Infinity, Object.is(c.zero, -0), c.buffer instanceof ArrayBuffer && [...new Uint8Array(c.buffer)]]);
}"#,
        ),
        |init| {
            init.config = Some(Value::Map(vec![
                ("u".into(), Value::Undefined),
                ("nan".into(), Value::Number(f64::NAN)),
                ("inf".into(), Value::Number(f64::INFINITY)),
                ("zero".into(), Value::Number(-0.0)),
                ("buffer".into(), Value::ArrayBuffer(vec![7, 8])),
            ]))
        },
    );
    assert_eq!(
        ask(&exact.worker, "http://x.invalid/").await,
        "[true,true,true,true,[7,8]]"
    );
}

#[tokio::test]
async fn structured_clone_keeps_a_proto_key_as_its_own() {
    let guest = guest(&serving(
        r#"() => {
  const copy = structuredClone(JSON.parse('{"__proto__": {"inherited": true}}'));
  return JSON.stringify([Object.keys(copy), Object.getPrototypeOf(copy) === Object.prototype]);
}"#,
    ));
    assert_eq!(
        ask(&guest.worker, "http://x.invalid/").await,
        r#"[["__proto__"],true]"#
    );
}

#[tokio::test]
async fn logs_carry_every_log_arg() {
    let guest = guest(
        r#"
anonRpcWorker.log.warn("text", 1.5, true, null, undefined, new Uint8Array([1, 2]), [1, "a"], { k: "v", n: { d: 2 } }, NaN);
anonRpcWorker.signalReady();
"#,
    );
    let entry = promptly(guest.worker.accept_log()).await.unwrap();
    assert_eq!(entry.level, LogLevel::Warn);
    let (last, args) = entry.args.split_last().unwrap();
    assert!(matches!(last, LogArg::Number(n) if n.is_nan()));
    assert_eq!(
        args,
        [
            LogArg::String("text".into()),
            LogArg::Number(1.5),
            LogArg::Bool(true),
            LogArg::Null,
            LogArg::Undefined,
            LogArg::Bytes(vec![1, 2]),
            LogArg::Array(vec![LogArg::Number(1.0), LogArg::String("a".into())]),
            LogArg::Object(vec![
                ("k".into(), LogArg::String("v".into())),
                (
                    "n".into(),
                    LogArg::Object(vec![("d".into(), LogArg::Number(2.0))])
                ),
            ]),
        ]
    );
}

#[tokio::test]
async fn get_random_values_refuses_more_than_web_crypto_allows() {
    let probe = serving(
        r#"() => {
  const most = crypto.getRandomValues(new Uint8Array(65536));
  const filled = [0, 32768, 65536 - 64].every((at) => most.subarray(at, at + 64).some((b) => b !== 0));
  try {
    crypto.getRandomValues(new Uint32Array(16385));
    return "accepted";
  } catch (e) {
    return `${filled} ${e.name}`;
  }
}"#,
    );
    let worker = guest(&probe);
    assert_eq!(
        ask(&worker.worker, "http://x.invalid/").await,
        "true QuotaExceededError"
    );
}
