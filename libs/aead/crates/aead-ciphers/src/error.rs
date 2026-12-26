#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    TooLong,
    AadTooLong,
    CounterExhausted,
    Unauthentic,
}

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::TooLong => "the message is longer than the algorithm allows",
            Self::AadTooLong => "the associated data is longer than the algorithm allows",
            Self::CounterExhausted => "the keystream would pass its last block",
            Self::Unauthentic => "the message is not authentic",
        })
    }
}

impl core::error::Error for Error {}
