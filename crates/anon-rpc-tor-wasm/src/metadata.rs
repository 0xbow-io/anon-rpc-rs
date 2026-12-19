use json::Value;

pub const METADATA_LEN_MAX: usize = 16_384;
pub const CAPABILITIES_MAX: usize = 64;
pub const PROTOCOL: &str = "kps-http/1";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MetadataError {
    TooLarge,
    Json,
    NotObject,
    Protocol,
    Capabilities,
    TooManyCapabilities,
    Demo,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Metadata {
    pub bootstrap: bool,
    pub connect: bool,
    pub demo: bool,
}

fn capabilities(value: Option<&Value>) -> Result<(bool, bool), MetadataError> {
    let Some(Value::Array(names)) = value else {
        return Err(MetadataError::Capabilities);
    };
    if names.len() > CAPABILITIES_MAX {
        return Err(MetadataError::TooManyCapabilities);
    }
    let mut found = (false, false);
    for name in names {
        match name {
            Value::String(name) if name == "bootstrap" => found.0 = true,
            Value::String(name) if name == "connect" => found.1 = true,
            Value::String(_) => {}
            _ => return Err(MetadataError::Capabilities),
        }
    }
    Ok(found)
}

pub fn parse(bytes: &[u8]) -> Result<Metadata, MetadataError> {
    if bytes.len() > METADATA_LEN_MAX {
        return Err(MetadataError::TooLarge);
    }
    let document: Value = json::from_slice(bytes).map_err(|_| MetadataError::Json)?;
    let Value::Object(fields) = document else {
        return Err(MetadataError::NotObject);
    };
    match fields.get("protocol") {
        Some(Value::String(protocol)) if protocol == PROTOCOL => {}
        _ => return Err(MetadataError::Protocol),
    }
    let (bootstrap, connect) = capabilities(fields.get("capabilities"))?;
    let demo = match fields.get("demo") {
        None => false,
        Some(Value::Bool(demo)) => *demo,
        Some(_) => return Err(MetadataError::Demo),
    };
    Ok(Metadata {
        bootstrap,
        connect,
        demo,
    })
}
