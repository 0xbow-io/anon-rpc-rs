use core::fmt;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReceiveError {
    ReservedBits,
    ReservedOpcode,
    MaskedFrame,
    FragmentedControl,
    ControlTooLarge,
    FrameTooLarge,
    MessageTooLarge,
    UnexpectedContinuation,
    ExpectedContinuation,
    InvalidUtf8,
    CloseLength,
    AfterClose,
    Failed,
    OutOfMemory,
}

impl ReceiveError {
    pub const fn close_code(self) -> u16 {
        match self {
            Self::InvalidUtf8 => 1007,
            Self::FrameTooLarge | Self::MessageTooLarge => 1009,
            Self::OutOfMemory => 1011,
            Self::ReservedBits
            | Self::ReservedOpcode
            | Self::MaskedFrame
            | Self::FragmentedControl
            | Self::ControlTooLarge
            | Self::UnexpectedContinuation
            | Self::ExpectedContinuation
            | Self::CloseLength
            | Self::AfterClose
            | Self::Failed => 1002,
        }
    }
}

impl fmt::Display for ReceiveError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(match self {
            Self::ReservedBits => "the server set a reserved bit, and no extension was negotiated",
            Self::ReservedOpcode => "the server sent a frame with a reserved opcode",
            Self::MaskedFrame => "the server masked a frame, which only a client may do",
            Self::FragmentedControl => "the server fragmented a control frame",
            Self::ControlTooLarge => "the server sent a control frame over 125 bytes",
            Self::FrameTooLarge => "the server sent a frame longer than FRAME_BYTES_MAX",
            Self::MessageTooLarge => "the server sent a message longer than MESSAGE_BYTES_MAX",
            Self::UnexpectedContinuation => {
                "the server sent a continuation frame outside a fragmented message"
            }
            Self::ExpectedContinuation => {
                "the server started a message before it finished the fragmented one"
            }
            Self::InvalidUtf8 => "the server sent text or a close reason that isn't UTF-8",
            Self::CloseLength => "the server sent a close frame with a 1-byte payload",
            Self::AfterClose => "the server sent bytes after its close frame",
            Self::Failed => "the connection already failed; close the transport",
            Self::OutOfMemory => "the allocator refused the reassembly buffer",
        })
    }
}

impl core::error::Error for ReceiveError {}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SendError {
    Closed,
    BufferTooSmall { needed: usize },
    ControlTooLarge,
    CloseCode,
}

impl fmt::Display for SendError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Closed => formatter.write_str(
                "the connection is closing or closed, or failed; it sends no more messages",
            ),
            Self::BufferTooSmall { needed } => {
                write!(
                    formatter,
                    "the output buffer is too small; the frame needs {needed} bytes"
                )
            }
            Self::ControlTooLarge => {
                formatter.write_str("a ping or close payload is over 125 bytes")
            }
            Self::CloseCode => formatter
                .write_str("a close code must be 1000 to 1003, 1007 to 1013, or 3000 to 4999"),
        }
    }
}

impl core::error::Error for SendError {}
