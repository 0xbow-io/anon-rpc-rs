use anon_rpc::{Body, NoxConfig, NymConfig, Request, TorConfig};
use anon_rpc_wire::{
    BodyForm, BufferedRequest, BufferedView, HeadView, LogEntry, NoxInit, NymInit, PoolGroup,
    PoolInit, ReplacingInit, RequestHead, TorInit, parse,
};

use crate::{
    error::AbiError,
    handles::{Object, insert},
    operation::{Done, ResponseBody},
};

pub(crate) fn tor_config(bytes: &[u8]) -> Result<TorConfig, AbiError> {
    let config = parse::<TorInit>(bytes, "Tor configuration")?.config();
    #[cfg(target_os = "ios")]
    crate::exclude_from_backup(&config.state_dir)?;
    Ok(config)
}

pub(crate) fn nym_config(bytes: &[u8]) -> Result<NymConfig, AbiError> {
    let config = parse::<NymInit>(bytes, "Nym configuration")?.config()?;
    #[cfg(target_os = "ios")]
    crate::exclude_from_backup(&config.state_dir)?;
    Ok(config)
}

pub(crate) fn nox_config(bytes: &[u8]) -> Result<NoxConfig, AbiError> {
    let config = parse::<NoxInit>(bytes, "Nox configuration")?.config()?;
    #[cfg(target_os = "ios")]
    crate::exclude_from_backup(&config.state_dir)?;
    Ok(config)
}

pub(crate) fn replacing_init(bytes: &[u8]) -> Result<ReplacingInit, AbiError> {
    Ok(parse(bytes, "replacing worker init")?)
}

pub(crate) fn pool_init(bytes: &[u8]) -> Result<PoolInit, AbiError> {
    Ok(parse(bytes, "pool init")?)
}

pub(crate) fn pool_group(bytes: &[u8]) -> Result<PoolGroup, AbiError> {
    Ok(parse(bytes, "pool group")?)
}

pub(crate) fn request(head: &[u8], body: Body) -> Result<Request, AbiError> {
    let request = parse::<RequestHead>(head, "request head")?.request(body)?;
    request.check_url()?;
    Ok(request)
}

pub(crate) fn buffered_request(bytes: &[u8]) -> Result<(Request, BodyForm), AbiError> {
    let buffered = parse::<BufferedRequest>(bytes, "buffered request")?;
    let form = buffered.response_form();
    let request = buffered.request()?;
    request.check_url()?;
    Ok((request, form))
}

pub(crate) fn render(done: Done) -> Vec<u8> {
    match done {
        Done::Ready => b"null".to_vec(),
        Done::Log(entry) => anon_rpc_wire::render(&LogEntry::new(&entry)),
        Done::Response(response, home) => {
            let (parts, body) = response.into_parts();
            let body = insert(Object::Body(ResponseBody::new(body, home)));
            anon_rpc_wire::render(&HeadView::new(&parts, body))
        }
        Done::Buffered(parts, body, form) => {
            anon_rpc_wire::render(&BufferedView::in_form(&parts, body, form))
        }
    }
}
