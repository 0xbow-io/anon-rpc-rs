#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Thrown {
    code: String,
    message: String,
}

impl Thrown {
    pub fn new(code: impl Into<String>, message: impl Into<String>) -> Self {
        Self {
            code: code.into(),
            message: message.into(),
        }
    }

    pub fn numbered(code: u32, message: impl Into<String>) -> Self {
        Self::new(code.to_string(), message)
    }

    pub fn plain(message: impl Into<String>) -> Self {
        Self::new(String::new(), message)
    }

    pub fn code(&self) -> &str {
        &self.code
    }

    pub fn message(&self) -> &str {
        &self.message
    }

    pub fn encode(&self) -> Vec<u8> {
        let code = self.code.split('\0').next().unwrap_or_default();
        let mut bytes = code.as_bytes().to_vec();
        bytes.push(0);
        bytes.extend_from_slice(self.message.as_bytes());
        bytes
    }
}

impl std::fmt::Display for Thrown {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if self.code.is_empty() {
            formatter.write_str(&self.message)
        } else {
            write!(formatter, "{}: {}", self.code, self.message)
        }
    }
}

impl std::error::Error for Thrown {}
