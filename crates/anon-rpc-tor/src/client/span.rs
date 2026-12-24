use alloc::string::String;

use super::IsolationKey;

pub const SPAN_DETAIL_LEN_MAX: usize = 96;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Component {
    Client,
    Boot,
    Channel,
    Circuit,
    Stream,
    Fetch,
    Store,
    Onion,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Span {
    pub at_ms: u64,
    pub elapsed_ms: u64,
    pub component: Component,
    pub event: &'static str,
    pub detail: String,
    pub scope: Scope,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Scope {
    Client,
    Shared,
    Isolation(IsolationKey),
    Unattributed,
}

impl Scope {
    pub(crate) fn of(component: Component, isolation: Option<IsolationKey>) -> Scope {
        match (isolation, component) {
            (Some(isolation), _) => Scope::Isolation(isolation),
            (None, Component::Circuit | Component::Stream | Component::Onion) => {
                Scope::Unattributed
            }
            (None, Component::Channel) => Scope::Shared,
            (None, _) => Scope::Client,
        }
    }
}

pub(crate) fn clip(detail: &str) -> String {
    let mut cut = detail.len().min(SPAN_DETAIL_LEN_MAX);
    // Bound: at most four steps back to a character boundary.
    while !detail.is_char_boundary(cut) {
        cut -= 1;
    }
    String::from(detail.get(..cut).unwrap_or_default())
}
