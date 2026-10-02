//! Failures, their kinds and their exit codes.

use serde_json::Value;

/// What failed. Each kind has one exit code.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// The command line is invalid.
    Usage,
    /// A setting is missing or wrong, such as the chain id.
    Config,
    /// A resolver did not serve the bundle's bytes.
    Resolver,
    /// The RPC endpoint failed, or a transaction cannot be paid for.
    Chain,
    /// A sent transaction failed.
    Transaction,
    /// The contract does not hold what was sent.
    Readback,
    /// Source verification failed.
    Verification,
    /// A `git` command failed.
    Git,
    /// A file could not be read.
    Io,
}

impl Kind {
    pub fn as_str(self) -> &'static str {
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

    pub fn exit_code(self) -> u8 {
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

/// A failure, with whatever the command completed before it.
#[derive(Debug)]
pub struct Error {
    pub kind: Kind,
    pub message: String,
    pub result: Option<Value>,
}

impl Error {
    pub fn new(kind: Kind, message: impl Into<String>) -> Self {
        Self {
            kind,
            message: message.into(),
            result: None,
        }
    }

    /// This failure, carrying `result` as the partial result.
    pub fn with_result(mut self, result: Value) -> Self {
        self.result = Some(result);
        self
    }
}

pub type Result<T> = std::result::Result<T, Error>;
