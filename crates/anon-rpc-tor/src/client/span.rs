use alloc::string::String;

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
}

pub(crate) fn clip(detail: &str) -> String {
    let mut cut = detail.len().min(SPAN_DETAIL_LEN_MAX);
    // Bound: at most four steps back to a character boundary.
    while !detail.is_char_boundary(cut) {
        cut -= 1;
    }
    String::from(detail.get(..cut).unwrap_or_default())
}
