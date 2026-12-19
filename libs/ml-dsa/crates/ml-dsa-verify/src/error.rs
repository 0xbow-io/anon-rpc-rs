use core::fmt;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Refusal {
    ContextTooLong,
    SignatureLength,
    Hint,
    ZTooLarge,
    ChallengeMismatch,
    SamplingBound,
}

impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::ContextTooLong => "the context is longer than 255 bytes",
            Self::SignatureLength => "the signature has the wrong length",
            Self::Hint => "the signature's hint is malformed",
            Self::ZTooLarge => "the signature's response z is out of range",
            Self::ChallengeMismatch => "the signature does not match the message and key",
            Self::SamplingBound => "a sampling loop reached its limit",
        })
    }
}

impl core::error::Error for Refusal {}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum KeyError {
    Length,
}

impl fmt::Display for KeyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Length => "the public key has the wrong length",
        })
    }
}

impl core::error::Error for KeyError {}
