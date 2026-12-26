#![no_main]

use anon_rpc_tor_wasm::metadata::{self, CAPABILITIES_MAX, METADATA_LEN_MAX, Metadata, PROTOCOL};
use libfuzzer_sys::fuzz_target;
use serde_json::Value;

fn oracle(data: &[u8]) -> Option<Metadata> {
    if data.len() > METADATA_LEN_MAX {
        return None;
    }
    let Ok(Value::Object(fields)) = serde_json::from_slice::<Value>(data) else {
        return None;
    };
    if fields.get("protocol")?.as_str()? != PROTOCOL {
        return None;
    }
    let names = fields.get("capabilities")?.as_array()?;
    if names.len() > CAPABILITIES_MAX {
        return None;
    }
    let mut found = Metadata {
        bootstrap: false,
        connect: false,
        demo: false,
    };
    for name in names {
        match name.as_str()? {
            "bootstrap" => found.bootstrap = true,
            "connect" => found.connect = true,
            _ => {}
        }
    }
    found.demo = match fields.get("demo") {
        None => false,
        Some(demo) => demo.as_bool()?,
    };
    Some(found)
}

fn duplicate_field(data: &[u8]) -> bool {
    json::from_slice::<json::Value>(data)
        .is_err_and(|error| error.to_string().contains("duplicate field"))
}

fuzz_target!(|data: &[u8]| {
    match (metadata::parse(data).ok(), oracle(data)) {
        (None, Some(_)) if duplicate_field(data) => {}
        (ours, theirs) => assert_eq!(ours, theirs),
    }
});
