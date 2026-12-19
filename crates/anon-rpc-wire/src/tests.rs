use std::collections::HashSet;

use anon_rpc_catalog::wire::{CATALOG, Def, Form, Ty};
use serde::{
    Deserialize,
    de::{self, Deserializer, Visitor},
    forward_to_deserialize_any,
};
use serde_json::Value;

use crate::{
    BufferedRequest, BufferedResponse, Failure, HttpProviderInit, LogEntry, LogLevel, PoolGroup,
    PoolInit, ProviderRequest, ProviderResponse, Redirect, ReplacingInit, RequestHead,
    ResponseHead, RpcCall, SpecifierInit, TorInit, WireError, WorkerSettings, WorkerStart, log_arg,
    log_arg_json, value, value_json,
};

/// Captures the field or variant names a derived `Deserialize` declares.
struct Introspect(Option<&'static [&'static str]>);

impl<'de> Deserializer<'de> for &mut Introspect {
    type Error = de::value::Error;

    fn deserialize_any<V: Visitor<'de>>(self, _: V) -> Result<V::Value, Self::Error> {
        Err(de::Error::custom("not a struct or an enum"))
    }

    fn deserialize_struct<V: Visitor<'de>>(
        self,
        _: &'static str,
        fields: &'static [&'static str],
        _: V,
    ) -> Result<V::Value, Self::Error> {
        self.0 = Some(fields);
        Err(de::Error::custom("introspected"))
    }

    fn deserialize_enum<V: Visitor<'de>>(
        self,
        _: &'static str,
        variants: &'static [&'static str],
        _: V,
    ) -> Result<V::Value, Self::Error> {
        self.0 = Some(variants);
        Err(de::Error::custom("introspected"))
    }

    forward_to_deserialize_any! {
        bool i8 i16 i32 i64 i128 u8 u16 u32 u64 u128 f32 f64 char str string bytes
        byte_buf option unit unit_struct newtype_struct seq tuple tuple_struct map
        identifier ignored_any
    }
}

fn names<T: for<'de> Deserialize<'de>>() -> Vec<&'static str> {
    let mut introspect = Introspect(None);
    let _ = T::deserialize(&mut introspect);
    introspect.0.expect("a derived struct or enum").to_vec()
}

/// The field or variant names of the serde type that implements `name`.
fn serde_names(name: &str) -> Option<Vec<&'static str>> {
    Some(match name {
        "Redirect" => names::<Redirect>(),
        "LogLevel" => names::<LogLevel>(),
        "LogEntry" => names::<LogEntry>(),
        "TorInit" => names::<TorInit>(),
        "WorkerSettings" => names::<WorkerSettings>(),
        "SpecifierInit" => names::<SpecifierInit>(),
        "WorkerStart" => names::<WorkerStart>(),
        "ReplacingInit" => names::<ReplacingInit>(),
        "PoolInit" => names::<PoolInit>(),
        "PoolGroup" => names::<PoolGroup>(),
        "RequestHead" => names::<RequestHead>(),
        "ResponseHead" => names::<ResponseHead>(),
        "BufferedRequest" => names::<BufferedRequest>(),
        "BufferedResponse" => names::<BufferedResponse>(),
        "ProviderRequest" => names::<ProviderRequest>(),
        "ProviderResponse" => names::<ProviderResponse>(),
        "HttpProviderInit" => names::<HttpProviderInit>(),
        "RpcCall" => names::<RpcCall>(),
        "Failure" => names::<Failure>(),
        _ => return None,
    })
}

#[test]
fn the_serde_types_declare_the_catalog_fields_and_variants() {
    for def in CATALOG {
        let catalog: Vec<&str> = match def {
            Def::Record(record) => record.fields.iter().map(|field| field.name).collect(),
            Def::Enum(enumeration) => enumeration.variants.iter().map(|v| v.name).collect(),
            Def::Union(union) if union.name == "ProviderResponse" => {
                union.variants.iter().map(|v| v.name).collect()
            }
            // The tagged unions have hand-written codecs, held to the catalog
            // by the conformance cases.
            Def::Union(_) => continue,
        };
        assert_eq!(
            serde_names(def.name()).unwrap_or_else(|| panic!("no serde type for {}", def.name())),
            catalog,
            "{}",
            def.name()
        );
    }
}

#[test]
fn every_named_type_is_defined_once_before_its_use() {
    let mut defined = HashSet::new();
    for def in CATALOG {
        if let Def::Record(record) = def {
            for field in record.fields {
                if let Ty::Named(name) | Ty::List(name) = field.ty {
                    assert!(
                        defined.contains(name),
                        "{}.{} names {name}",
                        record.name,
                        field.name
                    );
                }
            }
        }
        if let Def::Union(union) = def {
            let tags: Vec<_> = union.variants.iter().filter_map(|v| v.form.tag()).collect();
            assert_eq!(
                tags.len(),
                tags.iter().collect::<HashSet<_>>().len(),
                "{}",
                union.name
            );
            assert!(
                union
                    .variants
                    .iter()
                    .filter(|v| v.form == Form::List)
                    .count()
                    <= 1,
                "{}",
                union.name
            );
        }
        assert!(
            defined.insert(def.name()),
            "{} is defined twice",
            def.name()
        );
    }
}

/// Whether `a` and `b` are the same JSON, numbers compared by value and
/// objects without regard to field order.
fn same(a: &Value, b: &Value) -> bool {
    match (a, b) {
        (Value::Number(a), Value::Number(b)) => a.as_f64() == b.as_f64(),
        (Value::Array(a), Value::Array(b)) => {
            a.len() == b.len() && a.iter().zip(b).all(|(a, b)| same(a, b))
        }
        (Value::Object(a), Value::Object(b)) => {
            a.len() == b.len() && a.iter().all(|(k, v)| b.get(k).is_some_and(|w| same(v, w)))
        }
        _ => a == b,
    }
}

fn serde_round_trip<T>(json: &Value) -> Result<Value, WireError>
where
    T: for<'de> Deserialize<'de> + serde::Serialize,
{
    let parsed: T = crate::parse(json.to_string().as_bytes(), "case")?;
    Ok(serde_json::to_value(&parsed).unwrap())
}

/// Decode `json` as the catalog type `name` with the reference codec, and
/// encode the result.
fn round_trip(name: &str, json: &Value) -> Result<Value, WireError> {
    match name {
        "AnonRpcValue" => Ok(value_json(&value(json)?)),
        "LogArg" => Ok(log_arg_json(&log_arg(json)?)),
        "LogEntry" => {
            let entry: LogEntry = crate::parse(json.to_string().as_bytes(), "case")?;
            for arg in &entry.args {
                log_arg(arg)?;
            }
            Ok(serde_json::to_value(&entry).unwrap())
        }
        "WorkerSettings" => {
            let settings: WorkerSettings = crate::parse(json.to_string().as_bytes(), "case")?;
            settings.config.as_ref().map(value).transpose()?;
            Ok(serde_json::to_value(&settings).unwrap())
        }
        "SpecifierInit" => {
            let init: SpecifierInit = crate::parse(json.to_string().as_bytes(), "case")?;
            init.config.as_ref().map(value).transpose()?;
            Ok(serde_json::to_value(&init).unwrap())
        }
        "WorkerStart" => {
            let start: WorkerStart = crate::parse(json.to_string().as_bytes(), "case")?;
            check_start(&start)?;
            Ok(serde_json::to_value(&start).unwrap())
        }
        "ReplacingInit" => {
            let init: ReplacingInit = crate::parse(json.to_string().as_bytes(), "case")?;
            check_start(&init.start)?;
            Ok(serde_json::to_value(&init).unwrap())
        }
        "PoolInit" => {
            let init: PoolInit = crate::parse(json.to_string().as_bytes(), "case")?;
            check_start(&init.start)?;
            Ok(serde_json::to_value(&init).unwrap())
        }
        "PoolGroup" => serde_round_trip::<PoolGroup>(json),
        "Redirect" => serde_round_trip::<Redirect>(json),
        "LogLevel" => serde_round_trip::<LogLevel>(json),
        "TorInit" => serde_round_trip::<TorInit>(json),
        "RequestHead" => {
            let head: RequestHead = crate::parse(json.to_string().as_bytes(), "case")?;
            if let Some(fields) = &head.fields {
                value(fields)?;
            }
            Ok(serde_json::to_value(&head).unwrap())
        }
        "ResponseHead" => serde_round_trip::<ResponseHead>(json),
        "BufferedRequest" => serde_round_trip::<BufferedRequest>(json),
        "BufferedResponse" => serde_round_trip::<BufferedResponse>(json),
        "ProviderRequest" => serde_round_trip::<ProviderRequest>(json),
        "ProviderResponse" => serde_round_trip::<ProviderResponse>(json),
        "HttpProviderInit" => serde_round_trip::<HttpProviderInit>(json),
        "RpcCall" => serde_round_trip::<RpcCall>(json),
        "Failure" => serde_round_trip::<Failure>(json),
        _ => panic!("no reference codec for {name}"),
    }
}

/// Decode the config values a start carries, as the codecs do.
fn check_start(start: &WorkerStart) -> Result<(), WireError> {
    let specifier = start
        .specifier
        .as_ref()
        .and_then(|init| init.config.as_ref());
    let bundle = start
        .bundle
        .as_ref()
        .and_then(|settings| settings.config.as_ref());
    for config in specifier.into_iter().chain(bundle) {
        value(config)?;
    }
    Ok(())
}

#[test]
fn the_reference_codec_passes_the_conformance_cases() {
    let cases: Value = serde_json::from_str(include_str!("../conformance/wire.json")).unwrap();
    let types = cases["types"].as_object().unwrap();
    for def in CATALOG {
        assert!(
            types[def.name()]["valid"]
                .as_array()
                .is_some_and(|valid| !valid.is_empty()),
            "{} has no valid cases",
            def.name()
        );
    }
    for (name, cases) in types {
        assert!(
            CATALOG.iter().any(|def| def.name() == name),
            "{name} is not in the catalog"
        );
        for case in cases["valid"].as_array().unwrap() {
            let encoded = round_trip(name, &case["json"])
                .unwrap_or_else(|e| panic!("{name}: {}: {e}", case["name"]));
            assert!(
                same(&encoded, &case["json"]),
                "{name}: {}: {encoded}",
                case["name"]
            );
        }
        for case in cases["invalid"].as_array().into_iter().flatten() {
            assert!(
                round_trip(name, &case["json"]).is_err(),
                "{name}: {} was accepted",
                case["name"]
            );
        }
    }
}

#[test]
fn a_malformed_document_names_the_position_and_not_the_content() {
    let error =
        crate::parse::<RequestHead>(br#"{"url": "https://secret.example/""#, "request head")
            .unwrap_err();
    assert_eq!(error.code(), anon_rpc::ErrorCode::Unsupported);
    assert!(
        error
            .message()
            .starts_with("invalid request head JSON at line 1")
    );
    assert!(!error.message().contains("secret"));
}

#[test]
fn request_fields_become_a_request_extension_and_must_be_a_map() {
    let head: RequestHead = serde_json::from_value(serde_json::json!({
        "url": "https://rpc.example/",
        "fields": {"map": [["isolationKey", "account-1"], ["bytes", {"bytes": "AQ=="}]]},
    }))
    .unwrap();
    let request = head.request(anon_rpc::Body::empty()).unwrap();
    assert_eq!(
        request.extensions().get::<anon_rpc::RequestFields>(),
        Some(&anon_rpc::RequestFields(vec![
            (
                "isolationKey".into(),
                anon_rpc::Value::String("account-1".into())
            ),
            ("bytes".into(), anon_rpc::Value::Bytes(vec![1])),
        ]))
    );
    let none: RequestHead =
        serde_json::from_value(serde_json::json!({"url": "https://rpc.example/"})).unwrap();
    let request = none.request(anon_rpc::Body::empty()).unwrap();
    assert!(
        request
            .extensions()
            .get::<anon_rpc::RequestFields>()
            .is_none()
    );
    let list: RequestHead = serde_json::from_value(
        serde_json::json!({"url": "https://rpc.example/", "fields": ["isolationKey"]}),
    )
    .unwrap();
    let error = list.request(anon_rpc::Body::empty()).unwrap_err();
    assert_eq!(error.code(), anon_rpc::ErrorCode::Unsupported);
}

#[test]
fn fetch_methods_are_normalized_and_forbidden_ones_refused() {
    let request = |method: &str| {
        let head: RequestHead = serde_json::from_value(
            serde_json::json!({"url": "https://rpc.example/", "method": method}),
        )
        .unwrap();
        head.request(anon_rpc::Body::empty())
    };
    for (sent, delivered) in [
        ("post", "POST"),
        ("Get", "GET"),
        ("patch", "patch"),
        ("PATCH", "PATCH"),
    ] {
        assert_eq!(
            request(sent).unwrap().method().as_str(),
            delivered,
            "{sent}"
        );
    }
    for forbidden in ["CONNECT", "trace", "Track"] {
        let error = request(forbidden).unwrap_err();
        assert_eq!(
            error.code(),
            anon_rpc::ErrorCode::Unsupported,
            "{forbidden}"
        );
    }
}

#[test]
fn a_buffered_request_decodes_its_body_and_keeps_its_fields() {
    let buffered: BufferedRequest = serde_json::from_value(serde_json::json!({
        "head": {"method": "post", "url": "https://rpc.example/", "fields": {"map": [["k", "v"]]}},
        "body": "e30=",
    }))
    .unwrap();
    let request = buffered.request().unwrap();
    assert_eq!(request.method(), http::Method::POST);
    assert!(
        request
            .extensions()
            .get::<anon_rpc::RequestFields>()
            .is_some()
    );
    let bad: BufferedRequest = serde_json::from_value(
        serde_json::json!({"head": {"url": "https://rpc.example/"}, "body": "***"}),
    )
    .unwrap();
    assert_eq!(
        bad.request().unwrap_err().code(),
        anon_rpc::ErrorCode::Unsupported
    );
}

#[test]
fn deadlines_and_counts_are_checked_once_here() {
    let pool = |json: serde_json::Value| {
        let mut init = serde_json::json!({"start": {"tor": {}}, "max_workers": 2});
        init.as_object_mut()
            .unwrap()
            .extend(json.as_object().unwrap().clone());
        serde_json::from_value::<PoolInit>(init).unwrap().options()
    };
    let options = pool(serde_json::json!({"call_timeout_ms": 1.5, "spare": 2})).unwrap();
    assert_eq!(
        options.call_timeout,
        Some(std::time::Duration::from_micros(1500))
    );
    assert_eq!(options.spare, 2);
    assert_eq!(options.max_workers, 2);
    for (json, message) in [
        (
            serde_json::json!({"max_workers": 0}),
            "max_workers must be a whole number of at least 1",
        ),
        (
            serde_json::json!({"max_workers": 1.5}),
            "max_workers must be a whole number of at least 1",
        ),
        (
            serde_json::json!({"spare": -1}),
            "spare must be a whole number of at least 0",
        ),
        (
            serde_json::json!({"idle_close_ms": -1}),
            "idle_close_ms must be a number of milliseconds, not negative",
        ),
        (
            serde_json::json!({"ready_timeout_ms": -0.5}),
            "ready_timeout_ms must be a number of milliseconds, not negative",
        ),
    ] {
        let error = pool(json.clone()).unwrap_err();
        assert_eq!(error.code(), anon_rpc::ErrorCode::Unsupported, "{json}");
        assert_eq!(error.message(), message, "{json}");
    }
    let replacing: ReplacingInit =
        serde_json::from_value(serde_json::json!({"start": {"tor": {}}, "call_timeout_ms": -1}))
            .unwrap();
    assert_eq!(
        replacing.options().unwrap_err().code(),
        anon_rpc::ErrorCode::Unsupported
    );
    let group: PoolGroup =
        serde_json::from_value(serde_json::json!({"key": "a", "idle_close_ms": -1})).unwrap();
    assert_eq!(
        group.idle_close().unwrap_err().code(),
        anon_rpc::ErrorCode::Unsupported
    );
}

#[test]
fn directories_left_out_go_under_their_roots() {
    let tor: TorInit = serde_json::from_value(
        serde_json::json!({"data_root": "/data", "cache_root": "/cache", "state_dir": "/own"}),
    )
    .unwrap();
    let config = tor.config();
    assert_eq!(config.state_dir, std::path::Path::new("/own"));
    assert_eq!(
        config.cache_dir,
        std::path::Path::new("/cache/anon-rpc/tor-cache")
    );
}

#[test]
fn a_specifier_or_bundle_start_is_refused() {
    for start in [
        serde_json::json!({"specifier": {"address": "0x4fd77be300f31c5fe6ab266d35d27750a3478d27"}}),
        serde_json::json!({"bundle": {}}),
    ] {
        let start: crate::WorkerStart = serde_json::from_value(start).unwrap();
        let error = start.starter(Vec::new(), None).err().unwrap();
        assert_eq!(error.code(), anon_rpc::ErrorCode::Unsupported);
        assert_eq!(error.message(), crate::NO_BUNDLE_HOST);
    }
}
