use anon_rpc_tor::client::{Component, Span};

use crate::failure::Failure;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpanRecord {
    pub component: &'static str,
    pub event: &'static str,
    pub at_ms: u64,
    pub elapsed_ms: u64,
    pub detail: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Event {
    Progress(String),
    Span(SpanRecord),
    Ready,
    Blocked(Failure),
}

pub(crate) fn component_name(component: Component) -> &'static str {
    match component {
        Component::Client => "client",
        Component::Boot => "boot",
        Component::Channel => "channel",
        Component::Circuit => "circuit",
        Component::Stream => "stream",
        Component::Fetch => "fetch",
        Component::Store => "store",
        Component::Onion => "onion",
    }
}

impl From<Span> for SpanRecord {
    fn from(span: Span) -> SpanRecord {
        SpanRecord {
            component: component_name(span.component),
            event: span.event,
            at_ms: span.at_ms,
            elapsed_ms: span.elapsed_ms,
            detail: span.detail,
        }
    }
}
