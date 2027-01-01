macro_rules! kinds {
    ($($name:ident),+ $(,)?) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub enum Kind {
            $($name),+
        }

        impl Kind {
            pub const ALL: &'static [Kind] = &[$(Kind::$name),+];

            pub fn name(self) -> &'static str {
                match self {
                    $(Kind::$name => stringify!($name)),+
                }
            }
        }
    };
}

kinds!(
    DirectoryUnavailable,
    DirectoryUntrusted,
    DirectoryStale,
    GatewayUnavailable,
    GatewayIdentity,
    ExitUnavailable,
    ExitRefused,
    ReplyBlocksExhausted,
    StreamTimeout,
    ClientLimit,
    ClockSkew,
);

impl Kind {
    pub fn of_name(name: &str) -> Option<Kind> {
        Kind::ALL.iter().copied().find(|kind| kind.name() == name)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Error {
    pub kind: Kind,
    pub detail: &'static str,
}

impl Error {
    pub const fn new(of: Kind, detail: &'static str) -> Error {
        Error { kind: of, detail }
    }
}

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(
            f,
            "{} on the Nox demo network ({})",
            self.detail,
            self.kind.name()
        )
    }
}

impl core::error::Error for Error {}
