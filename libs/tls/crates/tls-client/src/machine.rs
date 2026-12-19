use crate::error::{AlertDescription, Error, Reason};
use crate::messages::handshake_type as ht;
use crate::transcript;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Phase {
    WaitServerHello { retried: bool },
    WaitEncryptedExtensions,
    WaitCertificateOrRequest,
    WaitCertificate,
    WaitCertificateVerify,
    WaitFinished,
    Connected,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Received {
    HelloRetryRequest,
    ServerHello,
    EncryptedExtensions,
    CertificateRequest,
    Certificate,
    CertificateVerify,
    Finished,
    NewSessionTicket,
    KeyUpdate,
    OtherHandshake(u8),
    ApplicationData,
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `received_spec` proves every index in range"
)]
pub fn received(msg: &[u8]) -> Received {
    let t = msg[0];
    if t == ht::SERVER_HELLO {
        if transcript::is_hello_retry_request(&msg[4..]) {
            Received::HelloRetryRequest
        } else {
            Received::ServerHello
        }
    } else if t == ht::ENCRYPTED_EXTENSIONS {
        Received::EncryptedExtensions
    } else if t == ht::CERTIFICATE_REQUEST {
        Received::CertificateRequest
    } else if t == ht::CERTIFICATE {
        Received::Certificate
    } else if t == ht::CERTIFICATE_VERIFY {
        Received::CertificateVerify
    } else if t == ht::FINISHED {
        Received::Finished
    } else if t == ht::NEW_SESSION_TICKET {
        Received::NewSessionTicket
    } else if t == ht::KEY_UPDATE {
        Received::KeyUpdate
    } else {
        Received::OtherHandshake(t)
    }
}

pub fn next(phase: Phase, m: Received) -> Result<Phase, Error> {
    match (phase, m) {
        (Phase::WaitServerHello { retried: false }, Received::HelloRetryRequest) => {
            Ok(Phase::WaitServerHello { retried: true })
        }
        (Phase::WaitServerHello { retried: true }, Received::HelloRetryRequest) => Err(
            Error::Local(AlertDescription::UnexpectedMessage, Reason::SecondRetry),
        ),
        (Phase::WaitServerHello { .. }, Received::ServerHello) => {
            Ok(Phase::WaitEncryptedExtensions)
        }
        (Phase::WaitEncryptedExtensions, Received::EncryptedExtensions) => {
            Ok(Phase::WaitCertificateOrRequest)
        }
        (Phase::WaitCertificateOrRequest, Received::CertificateRequest) => {
            Ok(Phase::WaitCertificate)
        }
        (Phase::WaitCertificateOrRequest | Phase::WaitCertificate, Received::Certificate) => {
            Ok(Phase::WaitCertificateVerify)
        }
        (Phase::WaitCertificateVerify, Received::CertificateVerify) => Ok(Phase::WaitFinished),
        (Phase::WaitFinished, Received::Finished)
        | (
            Phase::Connected,
            Received::NewSessionTicket | Received::KeyUpdate | Received::ApplicationData,
        ) => Ok(Phase::Connected),
        _ => Err(Error::unexpected()),
    }
}
