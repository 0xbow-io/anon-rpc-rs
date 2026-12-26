use crate::input::Input;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Target {
    Link,
    Web,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Versions {
    Tls12,
    Tls13,
    Both,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Layout {
    Joined,
    PerMessage,
    Split(usize),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Change {
    None,
    Flip,
    Drop,
    Duplicate,
    Swap,
    Truncate,
    Trailing,
    ShSuite,
    ShVersion,
    ShDropExtension,
    ShAddExtension,
    SkeCurve,
    SkeScheme,
    SigFlip,
    Insert,
    RecordVersion,
    RestFlip,
    RestDrop,
    RestDuplicate,
    Cut,
    Empty,
    RetryCookie,
}

impl Change {
    pub const ALL: [Self; 20] = [
        Self::None,
        Self::Flip,
        Self::Drop,
        Self::Duplicate,
        Self::Swap,
        Self::Truncate,
        Self::Trailing,
        Self::ShSuite,
        Self::ShVersion,
        Self::ShDropExtension,
        Self::ShAddExtension,
        Self::SkeCurve,
        Self::SkeScheme,
        Self::SigFlip,
        Self::Insert,
        Self::RecordVersion,
        Self::RestFlip,
        Self::RestDrop,
        Self::RestDuplicate,
        Self::Cut,
    ];

    pub const EXTRA: [Self; 2] = [Self::Empty, Self::RetryCookie];
}

pub(crate) const SIGNINGS: usize = 9;
pub(crate) const ROUNDS: usize = 3;
pub(crate) const MAX_SPLIT: usize = 64;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Scenario {
    pub versions: Versions,
    pub signing: usize,
    pub suite: usize,
    pub group: usize,
    pub ocsp: bool,
    pub layout: Layout,
    pub change: Change,
    pub round: usize,
    pub msg: usize,
    pub at: usize,
    pub value: u8,
}

impl Scenario {
    pub fn read(r: &mut Input<'_>) -> Self {
        let versions = match r.below(4) {
            0 | 1 => Versions::Tls12,
            2 => Versions::Both,
            _ => Versions::Tls13,
        };
        let signing = r.below(SIGNINGS);
        let suite = r.below(3);
        let group = r.below(3);
        let ocsp = r.byte() & 1 == 1;
        let layout = match r.below(4) {
            0 => Layout::Joined,
            1 => Layout::PerMessage,
            2 => Layout::Split(1 + r.below(MAX_SPLIT)),
            _ => Layout::Split(1 + r.below(4)),
        };
        let drawn = Change::ALL[r.below(Change::ALL.len())];
        let round = r.below(ROUNDS);
        let msg = usize::from(r.byte());
        let at = usize::from(r.u16());
        let value = r.byte();
        let change = match r.below(8) {
            6 => Change::RetryCookie,
            7 => Change::Empty,
            _ => drawn,
        };
        Self {
            versions,
            signing,
            suite,
            group,
            ocsp,
            layout,
            change,
            round,
            msg,
            at,
            value,
        }
    }
}
