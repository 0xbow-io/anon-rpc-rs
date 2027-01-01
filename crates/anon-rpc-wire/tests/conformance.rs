use std::collections::HashSet;

use anon_rpc_catalog::wire::{CATALOG, Def, Form, Ty};
use anon_rpc_wire::{
    BufferedRequest, BufferedResponse, Failure, HttpProviderInit, LogEntry, LogLevel, NoxInit,
    NymCover, NymInit, PoolGroup, PoolInit, ProviderRequest, ProviderResponse, Redirect,
    ReplacingInit, RequestHead, ResponseHead, RpcCall, SpecifierInit, TorInit, WireError,
    WorkerSettings, WorkerStart, log_arg, log_arg_json, value, value_json,
};
use json::{Decode, Encode, Value};

fn fields<T: Decode>() -> Vec<&'static str> {
    T::FIELDS.expect("a wire struct names its fields").to_vec()
}

fn variants<T: Decode + Encode>(names: &[&'static str]) -> Vec<&'static str> {
    names
        .iter()
        .copied()
        .filter(|name| {
            let text = json::encode_string(name);
            json::from_str::<T>(&text).is_ok_and(|decoded| json::encode_string(&decoded) == text)
        })
        .collect()
}

fn responses(names: &[&'static str]) -> Vec<&'static str> {
    names
        .iter()
        .copied()
        .filter(|name| {
            let text = format!("{{{}:\"x\"}}", json::encode_string(name));
            json::from_str::<ProviderResponse>(&text).is_ok()
        })
        .collect()
}

fn declared_names(name: &str, catalog: &[&'static str]) -> Option<Vec<&'static str>> {
    Some(match name {
        "Redirect" => variants::<Redirect>(catalog),
        "LogLevel" => variants::<LogLevel>(catalog),
        "NymCover" => variants::<NymCover>(catalog),
        "ProviderResponse" => responses(catalog),
        "LogEntry" => fields::<LogEntry>(),
        "TorInit" => fields::<TorInit>(),
        "NymInit" => fields::<NymInit>(),
        "NoxInit" => fields::<NoxInit>(),
        "WorkerSettings" => fields::<WorkerSettings>(),
        "SpecifierInit" => fields::<SpecifierInit>(),
        "WorkerStart" => fields::<WorkerStart>(),
        "ReplacingInit" => fields::<ReplacingInit>(),
        "PoolInit" => fields::<PoolInit>(),
        "PoolGroup" => fields::<PoolGroup>(),
        "RequestHead" => fields::<RequestHead>(),
        "ResponseHead" => fields::<ResponseHead>(),
        "BufferedRequest" => fields::<BufferedRequest>(),
        "BufferedResponse" => fields::<BufferedResponse>(),
        "ProviderRequest" => fields::<ProviderRequest>(),
        "HttpProviderInit" => fields::<HttpProviderInit>(),
        "RpcCall" => fields::<RpcCall>(),
        "Failure" => fields::<Failure>(),
        _ => return None,
    })
}

fn codec_round_trip<T: Decode + Encode>(json: &Value) -> Result<Value, WireError> {
    let parsed: T = anon_rpc_wire::parse(json::encode_string(json).as_bytes(), "case")?;
    Ok(json::encode_value(&parsed))
}

fn round_trip(name: &str, json: &Value) -> Result<Value, WireError> {
    match name {
        "AnonRpcValue" => Ok(value_json(&value(json)?)),
        "LogArg" => Ok(log_arg_json(&log_arg(json)?)),
        "LogEntry" => {
            let entry: LogEntry =
                anon_rpc_wire::parse(json::encode_string(json).as_bytes(), "case")?;
            for arg in &entry.args {
                log_arg(arg)?;
            }
            Ok(json::encode_value(&entry))
        }
        "WorkerSettings" => {
            let settings: WorkerSettings =
                anon_rpc_wire::parse(json::encode_string(json).as_bytes(), "case")?;
            settings.config.as_ref().map(value).transpose()?;
            Ok(json::encode_value(&settings))
        }
        "SpecifierInit" => {
            let init: SpecifierInit =
                anon_rpc_wire::parse(json::encode_string(json).as_bytes(), "case")?;
            init.config.as_ref().map(value).transpose()?;
            Ok(json::encode_value(&init))
        }
        "WorkerStart" => {
            let start: WorkerStart =
                anon_rpc_wire::parse(json::encode_string(json).as_bytes(), "case")?;
            check_start(&start)?;
            Ok(json::encode_value(&start))
        }
        "ReplacingInit" => {
            let init: ReplacingInit =
                anon_rpc_wire::parse(json::encode_string(json).as_bytes(), "case")?;
            check_start(&init.start)?;
            Ok(json::encode_value(&init))
        }
        "PoolInit" => {
            let init: PoolInit =
                anon_rpc_wire::parse(json::encode_string(json).as_bytes(), "case")?;
            check_start(&init.start)?;
            Ok(json::encode_value(&init))
        }
        "PoolGroup" => codec_round_trip::<PoolGroup>(json),
        "Redirect" => codec_round_trip::<Redirect>(json),
        "LogLevel" => codec_round_trip::<LogLevel>(json),
        "TorInit" => codec_round_trip::<TorInit>(json),
        "NymCover" => codec_round_trip::<NymCover>(json),
        "NymInit" => codec_round_trip::<NymInit>(json),
        "NoxInit" => codec_round_trip::<NoxInit>(json),
        "RequestHead" => {
            let head: RequestHead =
                anon_rpc_wire::parse(json::encode_string(json).as_bytes(), "case")?;
            if let Some(fields) = &head.fields {
                value(fields)?;
            }
            Ok(json::encode_value(&head))
        }
        "ResponseHead" => codec_round_trip::<ResponseHead>(json),
        "BufferedRequest" => codec_round_trip::<BufferedRequest>(json),
        "BufferedResponse" => codec_round_trip::<BufferedResponse>(json),
        "ProviderRequest" => codec_round_trip::<ProviderRequest>(json),
        "ProviderResponse" => codec_round_trip::<ProviderResponse>(json),
        "HttpProviderInit" => codec_round_trip::<HttpProviderInit>(json),
        "RpcCall" => codec_round_trip::<RpcCall>(json),
        "Failure" => codec_round_trip::<Failure>(json),
        _ => panic!("no reference codec for {name}"),
    }
}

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

fn same(a: &Value, b: &Value) -> bool {
    let mut pending = vec![(a, b)];
    while let Some((a, b)) = pending.pop() {
        let equal = match (a, b) {
            (Value::Number(a), Value::Number(b)) => a.as_f64() == b.as_f64(),
            (Value::Array(a), Value::Array(b)) => {
                pending.extend(a.iter().zip(b));
                a.len() == b.len()
            }
            (Value::Object(a), Value::Object(b)) => {
                a.len() == b.len()
                    && a.iter().all(|(key, item)| match b.get(key) {
                        Some(other) => {
                            pending.push((item, other));
                            true
                        }
                        None => false,
                    })
            }
            _ => a == b,
        };
        if !equal {
            return false;
        }
    }
    true
}

#[test]
fn the_wire_types_declare_the_catalog_fields_and_variants() {
    for def in CATALOG {
        let catalog: Vec<&str> = match def {
            Def::Record(record) => record.fields.iter().map(|field| field.name).collect(),
            Def::Enum(enumeration) => enumeration.variants.iter().map(|v| v.name).collect(),
            Def::Union(union) if union.name == "ProviderResponse" => {
                union.variants.iter().map(|v| v.name).collect()
            }
            Def::Union(_) => continue,
        };
        let declared = declared_names(def.name(), &catalog);
        assert_eq!(declared, Some(catalog), "{}", def.name());
    }
}

fn check_union(union: &anon_rpc_catalog::wire::Union) {
    let tags: Vec<_> = union.variants.iter().filter_map(|v| v.form.tag()).collect();
    let distinct = tags.iter().collect::<HashSet<_>>().len();
    assert_eq!(tags.len(), distinct, "{}", union.name);
    let lists = union
        .variants
        .iter()
        .filter(|v| v.form == Form::List)
        .count();
    assert!(lists <= 1, "{}", union.name);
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
            check_union(union);
        }
        assert!(
            defined.insert(def.name()),
            "{} is defined twice",
            def.name()
        );
    }
}

#[test]
fn the_reference_codec_passes_the_conformance_cases() {
    let cases: Value = json::from_str(include_str!("../conformance/wire.json")).unwrap();
    let types = cases["types"].as_object().unwrap();
    for def in CATALOG {
        let valid = types[def.name()]["valid"].as_array();
        assert!(
            valid.is_some_and(|valid| !valid.is_empty()),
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
            let outcome = round_trip(name, &case["json"]);
            assert!(outcome.is_err(), "{name}: {} was accepted", case["name"]);
        }
    }
}
