use crate::failure::Failure;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Event {
    Progress(String),
    Directory {
        block: u64,
        eligible: usize,
        from_cache: bool,
    },
    Ready,
    Blocked(Failure),
}
