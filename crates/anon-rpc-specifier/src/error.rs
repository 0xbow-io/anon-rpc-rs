use json::Value;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Kind {
    Usage,
    Config,
    Resolver,
    Chain,
    Transaction,
    Readback,
    Verification,
    Git,
    Io,
}

impl Kind {
    pub(crate) fn as_str(self) -> &'static str {
        match self {
            Kind::Usage => "usage",
            Kind::Config => "config",
            Kind::Resolver => "resolver",
            Kind::Chain => "chain",
            Kind::Transaction => "transaction",
            Kind::Readback => "readback",
            Kind::Verification => "verification",
            Kind::Git => "git",
            Kind::Io => "io",
        }
    }

    pub(crate) fn exit_code(self) -> u8 {
        match self {
            Kind::Usage | Kind::Config => 2,
            Kind::Resolver => 3,
            Kind::Chain | Kind::Transaction | Kind::Readback => 4,
            Kind::Verification => 5,
            Kind::Git => 6,
            Kind::Io => 1,
        }
    }
}

#[derive(Debug)]
pub(crate) struct Error {
    pub(crate) kind: Kind,
    pub(crate) message: String,
    pub(crate) result: Option<Value>,
}

impl Error {
    pub(crate) fn new(kind: Kind, message: impl Into<String>) -> Self {
        Self {
            kind,
            message: message.into(),
            result: None,
        }
    }

    pub(crate) fn with_result(mut self, result: Value) -> Self {
        self.result = Some(result);
        self
    }
}

pub(crate) type Result<T> = std::result::Result<T, Error>;
