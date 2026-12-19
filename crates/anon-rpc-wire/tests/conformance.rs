use std::collections::HashSet;

use anon_rpc_catalog::wire::{CATALOG, Def, Form, Ty};
use anon_rpc_wire::{
    BufferedRequest, BufferedResponse, Failure, HttpProviderInit, LogEntry, LogLevel, PoolGroup,
    PoolInit, ProviderRequest, ProviderResponse, Redirect, ReplacingInit, RequestHead,
    ResponseHead, RpcCall, SpecifierInit, TorInit, WireError, WorkerSettings, WorkerStart, log_arg,
    log_arg_json, value, value_json,
};
use serde::{
    Deserialize,
    de::{self, Deserializer, Visitor},
    forward_to_deserialize_any,
};
use serde_json::Value;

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

fn serde_round_trip<T>(json: &Value) -> Result<Value, WireError>
where
    T: for<'de> Deserialize<'de> + serde::Serialize,
{
    let parsed: T = anon_rpc_wire::parse(json.to_string().as_bytes(), "case")?;
    Ok(serde_json::to_value(&parsed).unwrap())
}

fn round_trip(name: &str, json: &Value) -> Result<Value, WireError> {
    match name {
        "AnonRpcValue" => Ok(value_json(&value(json)?)),
        "LogArg" => Ok(log_arg_json(&log_arg(json)?)),
        "LogEntry" => {
            let entry: LogEntry = anon_rpc_wire::parse(json.to_string().as_bytes(), "case")?;
            for arg in &entry.args {
                log_arg(arg)?;
            }
            Ok(serde_json::to_value(&entry).unwrap())
        }
        "WorkerSettings" => {
            let settings: WorkerSettings =
                anon_rpc_wire::parse(json.to_string().as_bytes(), "case")?;
            settings.config.as_ref().map(value).transpose()?;
            Ok(serde_json::to_value(&settings).unwrap())
        }
        "SpecifierInit" => {
            let init: SpecifierInit = anon_rpc_wire::parse(json.to_string().as_bytes(), "case")?;
            init.config.as_ref().map(value).transpose()?;
            Ok(serde_json::to_value(&init).unwrap())
        }
        "WorkerStart" => {
            let start: WorkerStart = anon_rpc_wire::parse(json.to_string().as_bytes(), "case")?;
            check_start(&start)?;
            Ok(serde_json::to_value(&start).unwrap())
        }
        "ReplacingInit" => {
            let init: ReplacingInit = anon_rpc_wire::parse(json.to_string().as_bytes(), "case")?;
            check_start(&init.start)?;
            Ok(serde_json::to_value(&init).unwrap())
        }
        "PoolInit" => {
            let init: PoolInit = anon_rpc_wire::parse(json.to_string().as_bytes(), "case")?;
            check_start(&init.start)?;
            Ok(serde_json::to_value(&init).unwrap())
        }
        "PoolGroup" => serde_round_trip::<PoolGroup>(json),
        "Redirect" => serde_round_trip::<Redirect>(json),
        "LogLevel" => serde_round_trip::<LogLevel>(json),
        "TorInit" => serde_round_trip::<TorInit>(json),
        "RequestHead" => {
            let head: RequestHead = anon_rpc_wire::parse(json.to_string().as_bytes(), "case")?;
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
fn the_serde_types_declare_the_catalog_fields_and_variants() {
    for def in CATALOG {
        let catalog: Vec<&str> = match def {
            Def::Record(record) => record.fields.iter().map(|field| field.name).collect(),
            Def::Enum(enumeration) => enumeration.variants.iter().map(|v| v.name).collect(),
            Def::Union(union) if union.name == "ProviderResponse" => {
                union.variants.iter().map(|v| v.name).collect()
            }
            Def::Union(_) => continue,
        };
        let declared = serde_names(def.name());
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
    let cases: Value = serde_json::from_str(include_str!("../conformance/wire.json")).unwrap();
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
