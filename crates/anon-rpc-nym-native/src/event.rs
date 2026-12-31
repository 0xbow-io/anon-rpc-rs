use crate::failure::Failure;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Event {
    Progress(String),
    Ready,
    Blocked(Failure),
}
