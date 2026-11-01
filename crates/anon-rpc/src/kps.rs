//! KPS v0.2.1 over QUIC: connections to a peer pinned by the hash of its
//! certificate, carrying bidirectional streams and datagrams.

use std::{
    net::SocketAddr,
    sync::{Arc, Mutex},
};

use base64::{Engine as _, engine::general_purpose::URL_SAFE_NO_PAD};
use bytes::Bytes;
use quinn::{
    ConnectionError, Endpoint, ReadError, RecvStream, SendDatagramError, SendStream,
    TransportConfig, VarInt, WriteError, crypto::rustls::QuicClientConfig,
};
use rustls::{
    DigitallySignedStruct, SignatureScheme,
    client::danger::{HandshakeSignatureValid, ServerCertVerified, ServerCertVerifier},
    crypto::CryptoProvider,
    pki_types::{CertificateDer, ServerName, UnixTime},
};
use sha2::{Digest as _, Sha256};
use tokio::sync::watch;
use tokio_util::sync::CancellationToken;

use crate::{Error, ErrorCode, tor::install_crypto_provider};

/// How many bytes of unread inbound datagrams a connection buffers before it
/// drops the oldest.
pub(crate) const DATAGRAM_BUFFER: usize = 64 * 1024;

/// The most bytes one stream read returns.
const READ_CHUNK: usize = 64 * 1024;

/// A KPS address: a UDP endpoint and the certhash that pins its identity.
#[derive(Clone, Debug)]
pub(crate) struct KpsAddr {
    pub(crate) socket: SocketAddr,
    pub(crate) certhash: String,
    digest: [u8; 32],
}

impl KpsAddr {
    /// Parse `<ip>:<port>:<certhash>`, with an IPv6 host in brackets.
    pub(crate) fn parse(addr: &str) -> Result<Self, Error> {
        let invalid = || Error::new(ErrorCode::Unsupported, "invalid KPS address");
        let (endpoint, certhash) = addr.rsplit_once(':').ok_or_else(invalid)?;
        let socket: SocketAddr = endpoint.parse().map_err(|_| invalid())?;
        let multihash = certhash
            .strip_prefix('u')
            .and_then(|hash| URL_SAFE_NO_PAD.decode(hash).ok())
            .ok_or_else(invalid)?;
        let digest = match multihash.as_slice() {
            [0x12, 0x20, digest @ ..] => digest.try_into().map_err(|_| invalid())?,
            _ => return Err(invalid()),
        };
        Ok(Self {
            socket,
            certhash: certhash.to_owned(),
            digest,
        })
    }
}

/// The certhash of a certificate: `u` and the base64url multihash of the
/// SHA-256 of its DER bytes.
#[cfg(test)]
pub(crate) fn certhash(der: &[u8]) -> String {
    let mut multihash = vec![0x12, 0x20];
    multihash.extend_from_slice(&Sha256::digest(der));
    format!("u{}", URL_SAFE_NO_PAD.encode(multihash))
}

/// Why a connection or stream ended, as KPS carries it on the wire.
#[derive(Clone, Debug, Default, PartialEq)]
pub(crate) struct Reason {
    pub(crate) code: Option<ErrorCode>,
    pub(crate) message: Option<String>,
}

/// How a connection or stream ended.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct CloseInfo {
    pub(crate) ok: bool,
    pub(crate) reason: Option<Reason>,
}

/// The wire code of `code`: 0 for no reason, else its place in §9.1, which
/// is its place in the catalog's `ERROR_CODES` plus one.
pub(crate) fn to_wire(code: Option<ErrorCode>) -> VarInt {
    let index = match code {
        None => 0,
        Some(code) => match code {
            ErrorCode::Cancelled => 1,
            ErrorCode::Closed => 2,
            ErrorCode::Reset => 3,
            ErrorCode::Timeout => 4,
            ErrorCode::NetworkError => 5,
            ErrorCode::ProtocolError => 6,
            ErrorCode::Unsupported => 7,
            ErrorCode::TooLarge => 8,
            ErrorCode::QueueFull => 9,
            ErrorCode::PermissionDenied => 10,
            ErrorCode::InternalError => 11,
        },
    };
    VarInt::from_u32(index)
}

/// The code a wire value carries: none for 0, `internal-error` when unknown.
pub(crate) fn from_wire(value: VarInt) -> Option<ErrorCode> {
    let code = match value.into_inner() {
        0 => return None,
        1 => ErrorCode::Cancelled,
        2 => ErrorCode::Closed,
        3 => ErrorCode::Reset,
        4 => ErrorCode::Timeout,
        5 => ErrorCode::NetworkError,
        6 => ErrorCode::ProtocolError,
        7 => ErrorCode::Unsupported,
        8 => ErrorCode::TooLarge,
        9 => ErrorCode::QueueFull,
        10 => ErrorCode::PermissionDenied,
        _ => ErrorCode::InternalError,
    };
    Some(code)
}

/// Dial `addr` and authenticate the peer against its certhash.
pub(crate) async fn dial(addr: &KpsAddr) -> Result<Connection, Error> {
    install_crypto_provider();
    let provider = Arc::new(rustls::crypto::ring::default_provider());
    let mut tls = rustls::ClientConfig::builder_with_provider(provider.clone())
        .with_protocol_versions(&[&rustls::version::TLS13])
        .map_err(|e| Error::new(ErrorCode::InternalError, format!("KPS TLS: {e}")))?
        .dangerous()
        .with_custom_certificate_verifier(Arc::new(Pinned {
            digest: addr.digest,
            provider,
        }))
        .with_no_client_auth();
    // KPS needs an ALPN that does not identify it, and permits `h3`.
    tls.alpn_protocols = vec![b"h3".to_vec()];
    tls.enable_sni = false;
    let crypto = QuicClientConfig::try_from(tls)
        .map_err(|e| Error::new(ErrorCode::InternalError, format!("KPS TLS: {e}")))?;
    let mut config = quinn::ClientConfig::new(Arc::new(crypto));
    config.transport_config(transport());

    let bind: SocketAddr = if addr.socket.is_ipv6() {
        (std::net::Ipv6Addr::UNSPECIFIED, 0).into()
    } else {
        (std::net::Ipv4Addr::UNSPECIFIED, 0).into()
    };
    let mut endpoint = Endpoint::client(bind)
        .map_err(|e| Error::new(ErrorCode::NetworkError, format!("KPS socket: {e}")))?;
    endpoint.set_default_client_config(config);
    let connection = endpoint
        .connect(addr.socket, &addr.socket.ip().to_string())
        .map_err(|e| Error::new(ErrorCode::NetworkError, format!("KPS dial: {e}")))?
        .await
        .map_err(|e| connection_error(&e))?;
    Ok(Connection {
        endpoint,
        connection,
        local_close: Mutex::new(None),
    })
}

/// Transport limits shared by both ends: no unidirectional streams, and a
/// bounded datagram buffer that drops the oldest.
pub(crate) fn transport() -> Arc<TransportConfig> {
    let mut transport = TransportConfig::default();
    transport.max_concurrent_uni_streams(VarInt::from_u32(0));
    transport.datagram_receive_buffer_size(Some(DATAGRAM_BUFFER));
    Arc::new(transport)
}

/// Accepts exactly the certificate whose SHA-256 is the pinned digest, with
/// no CA or hostname check, and verifies the handshake signature with it.
#[derive(Debug)]
struct Pinned {
    digest: [u8; 32],
    provider: Arc<CryptoProvider>,
}

impl ServerCertVerifier for Pinned {
    fn verify_server_cert(
        &self,
        end_entity: &CertificateDer<'_>,
        _intermediates: &[CertificateDer<'_>],
        _server_name: &ServerName<'_>,
        _ocsp_response: &[u8],
        _now: UnixTime,
    ) -> Result<ServerCertVerified, rustls::Error> {
        if Sha256::digest(end_entity.as_ref()).as_slice() == self.digest {
            Ok(ServerCertVerified::assertion())
        } else {
            Err(rustls::Error::InvalidCertificate(
                rustls::CertificateError::ApplicationVerificationFailure,
            ))
        }
    }

    fn verify_tls12_signature(
        &self,
        _message: &[u8],
        _cert: &CertificateDer<'_>,
        _dss: &DigitallySignedStruct,
    ) -> Result<HandshakeSignatureValid, rustls::Error> {
        Err(rustls::Error::PeerIncompatible(
            rustls::PeerIncompatible::Tls13RequiredForQuic,
        ))
    }

    fn verify_tls13_signature(
        &self,
        message: &[u8],
        cert: &CertificateDer<'_>,
        dss: &DigitallySignedStruct,
    ) -> Result<HandshakeSignatureValid, rustls::Error> {
        rustls::crypto::verify_tls13_signature(
            message,
            cert,
            dss,
            &self.provider.signature_verification_algorithms,
        )
    }

    fn supported_verify_schemes(&self) -> Vec<SignatureScheme> {
        self.provider
            .signature_verification_algorithms
            .supported_schemes()
    }
}

fn connection_error(error: &ConnectionError) -> Error {
    match error {
        ConnectionError::LocallyClosed => Error::new(ErrorCode::Closed, "KPS connection closed"),
        ConnectionError::ApplicationClosed(close) => Error::new(
            from_wire(close.error_code).unwrap_or(ErrorCode::Closed),
            "KPS connection closed by the peer",
        ),
        ConnectionError::TimedOut => Error::new(ErrorCode::Timeout, "KPS connection timed out"),
        // TLS alerts travel as the crypto error codes 0x100 to 0x1ff.
        ConnectionError::TransportError(e) if (0x100..0x200).contains(&u64::from(e.code)) => {
            Error::new(
                ErrorCode::ProtocolError,
                format!("KPS handshake failed: {e}"),
            )
        }
        other => Error::new(ErrorCode::NetworkError, format!("KPS connection: {other}")),
    }
}

/// A KPS connection.
pub(crate) struct Connection {
    endpoint: Endpoint,
    connection: quinn::Connection,
    /// The reason this side closed with, once it has.
    local_close: Mutex<Option<Reason>>,
}

impl Connection {
    pub(crate) fn remote_address(&self) -> SocketAddr {
        self.connection.remote_address()
    }

    pub(crate) async fn open_stream(&self) -> Result<Stream, Error> {
        let (send, recv) = self
            .connection
            .open_bi()
            .await
            .map_err(|e| connection_error(&e))?;
        Ok(Stream::new(send, recv, self.connection.clone()))
    }

    pub(crate) async fn accept_stream(&self) -> Result<Stream, Error> {
        let (send, recv) = self
            .connection
            .accept_bi()
            .await
            .map_err(|e| connection_error(&e))?;
        Ok(Stream::new(send, recv, self.connection.clone()))
    }

    pub(crate) fn send_datagram(&self, data: Bytes) -> Result<(), Error> {
        self.connection.send_datagram(data).map_err(|e| match e {
            SendDatagramError::TooLarge => Error::new(
                ErrorCode::TooLarge,
                format!(
                    "datagram exceeds the connection's limit of {} bytes",
                    self.connection.max_datagram_size().unwrap_or(0)
                ),
            ),
            SendDatagramError::ConnectionLost(e) => connection_error(&e),
            other => Error::new(ErrorCode::NetworkError, format!("KPS datagram: {other}")),
        })
    }

    /// The next inbound datagram. Dropping the future consumes none.
    pub(crate) async fn receive_datagram(&self) -> Result<Bytes, Error> {
        self.connection
            .read_datagram()
            .await
            .map_err(|e| connection_error(&e))
    }

    pub(crate) fn close(&self, reason: Reason) {
        let wire = to_wire(reason.code);
        let message = reason.message.clone().unwrap_or_default();
        self.local_close
            .lock()
            .expect("KPS close lock")
            .get_or_insert(reason);
        self.connection.close(wire, message.as_bytes());
        self.endpoint.close(wire, b"");
    }

    /// How the connection ended, once it has.
    pub(crate) async fn closed(&self) -> CloseInfo {
        let error = self.connection.closed().await;
        if let Some(reason) = self.local_close.lock().expect("KPS close lock").clone() {
            return CloseInfo {
                ok: reason.code.is_none(),
                reason: reason.code.is_some().then_some(reason),
            };
        }
        match error {
            ConnectionError::ApplicationClosed(close) => match from_wire(close.error_code) {
                None => CloseInfo {
                    ok: true,
                    reason: None,
                },
                code => CloseInfo {
                    ok: false,
                    reason: Some(Reason {
                        code,
                        message: None,
                    }),
                },
            },
            other => CloseInfo {
                ok: false,
                reason: Some(Reason {
                    code: Some(connection_error(&other).code()),
                    message: None,
                }),
            },
        }
    }
}

impl Drop for Connection {
    fn drop(&mut self) {
        self.connection.close(to_wire(None), b"");
    }
}

/// One half of a stream: its quinn handle, a token that ends a pending
/// operation, and the error later operations fail with once it has ended.
struct Half<T> {
    io: tokio::sync::Mutex<T>,
    ended: CancellationToken,
    error: Mutex<Option<Error>>,
}

impl<T> Half<T> {
    fn new(io: T) -> Self {
        Self {
            io: tokio::sync::Mutex::new(io),
            ended: CancellationToken::new(),
            error: Mutex::new(None),
        }
    }

    /// End the half locally: pending and later operations fail with `error`.
    fn end(&self, error: Error) {
        self.error
            .lock()
            .expect("KPS half lock")
            .get_or_insert(error);
        self.ended.cancel();
    }

    fn ended_error(&self) -> Option<Error> {
        self.error.lock().expect("KPS half lock").clone()
    }
}

/// How each half of a stream finished, for `closed`.
#[derive(Default)]
struct Ends {
    read: Option<Option<Reason>>,
    write: Option<Option<Reason>>,
}

/// A KPS stream: a reliable, ordered, bidirectional byte stream.
pub(crate) struct Stream {
    send: Half<SendStream>,
    recv: Half<RecvStream>,
    connection: quinn::Connection,
    ends: Mutex<Ends>,
    closed: watch::Sender<Option<CloseInfo>>,
}

impl Stream {
    fn new(send: SendStream, recv: RecvStream, connection: quinn::Connection) -> Self {
        Self {
            send: Half::new(send),
            recv: Half::new(recv),
            connection,
            ends: Mutex::default(),
            closed: watch::Sender::new(None),
        }
    }

    /// The next bytes, or `None` at EOF, which only the peer's FIN gives.
    pub(crate) async fn read(&self) -> Result<Option<Bytes>, Error> {
        if let Some(error) = self.recv.ended_error() {
            return Err(error);
        }
        let mut recv = self.recv.io.lock().await;
        let chunk = tokio::select! {
            biased;
            () = self.recv.ended.cancelled() => {
                return Err(self.recv.ended_error().expect("an ended half records its error"));
            }
            chunk = recv.read_chunk(READ_CHUNK, true) => chunk,
        };
        match chunk {
            Ok(Some(chunk)) => Ok(Some(chunk.bytes)),
            Ok(None) => {
                self.finish_half(true, None);
                Ok(None)
            }
            Err(error) => {
                let error = read_error(error);
                self.finish_half(true, Some(error.code()));
                Err(error)
            }
        }
    }

    pub(crate) async fn write(&self, bytes: Bytes) -> Result<(), Error> {
        if let Some(error) = self.send.ended_error() {
            return Err(error);
        }
        let mut send = self.send.io.lock().await;
        let written = tokio::select! {
            biased;
            () = self.send.ended.cancelled() => {
                return Err(self.send.ended_error().expect("an ended half records its error"));
            }
            written = send.write_chunk(bytes) => written,
        };
        written.map_err(|error| {
            let error = write_error(error);
            self.finish_half(false, Some(error.code()));
            error
        })
    }

    /// Finish the write half; the peer reads EOF after the bytes written.
    pub(crate) async fn close_write(&self) -> Result<(), Error> {
        if let Some(error) = self.send.ended_error() {
            return Err(error);
        }
        let mut send = self.send.io.lock().await;
        send.finish()
            .map_err(|_| Error::new(ErrorCode::Closed, "KPS stream write half already ended"))?;
        self.send.end(Error::new(
            ErrorCode::Closed,
            "KPS stream write half finished",
        ));
        self.finish_half(false, None);
        Ok(())
    }

    /// Stop reading: later reads fail, and the peer is told to stop sending.
    pub(crate) async fn cancel_read(&self, reason: Reason) {
        let code = reason.code.unwrap_or(ErrorCode::Cancelled);
        self.recv
            .end(Error::new(code, "KPS stream read half cancelled"));
        let _ = self.recv.io.lock().await.stop(to_wire(Some(code)));
        self.finish_half(true, Some(code));
    }

    /// Abort the write half; the peer reads an error, not EOF.
    pub(crate) async fn reset_write(&self, reason: Reason) {
        let code = reason.code.unwrap_or(ErrorCode::Reset);
        self.send
            .end(Error::new(code, "KPS stream write half reset"));
        let _ = self.send.io.lock().await.reset(to_wire(Some(code)));
        self.finish_half(false, Some(code));
    }

    /// End both halves: cleanly without a code, else as a coded reset.
    pub(crate) async fn close(&self, reason: Reason) {
        let error = Error::new(
            reason.code.unwrap_or(ErrorCode::Closed),
            "KPS stream closed",
        );
        self.recv.end(error.clone());
        self.send.end(error);
        {
            let mut send = self.send.io.lock().await;
            match reason.code {
                Some(code) => drop(send.reset(to_wire(Some(code)))),
                None => drop(send.finish()),
            }
        }
        let _ = self.recv.io.lock().await.stop(to_wire(reason.code));
        self.closed.send_if_modified(|closed| {
            let open = closed.is_none();
            if open {
                *closed = Some(CloseInfo {
                    ok: reason.code.is_none(),
                    reason: reason.code.is_some().then_some(reason),
                });
            }
            open
        });
    }

    /// How the stream ended, once both halves have, or its connection has.
    pub(crate) async fn closed(&self) -> CloseInfo {
        let mut closed = self.closed.subscribe();
        tokio::select! {
            info = closed.wait_for(Option::is_some) => {
                info.expect("the stream owns its sender").clone().expect("settled")
            }
            error = self.connection.closed() => CloseInfo {
                ok: false,
                reason: Some(Reason {
                    code: Some(connection_error(&error).code()),
                    message: None,
                }),
            },
        }
    }

    /// Record that one half finished, with the code of a failure, and settle
    /// `closed` once both have.
    fn finish_half(&self, read: bool, failure: Option<ErrorCode>) {
        let reason = failure.map(|code| Reason {
            code: Some(code),
            message: None,
        });
        let mut ends = self.ends.lock().expect("KPS stream ends lock");
        let slot = if read {
            &mut ends.read
        } else {
            &mut ends.write
        };
        slot.get_or_insert(reason);
        if let (Some(read), Some(write)) = (&ends.read, &ends.write) {
            let reason = read.clone().or_else(|| write.clone());
            self.closed.send_if_modified(|closed| {
                let open = closed.is_none();
                if open {
                    *closed = Some(CloseInfo {
                        ok: reason.is_none(),
                        reason,
                    });
                }
                open
            });
        }
    }
}

fn read_error(error: ReadError) -> Error {
    match error {
        ReadError::Reset(code) => Error::new(
            from_wire(code).unwrap_or(ErrorCode::Reset),
            "KPS stream reset by the peer",
        ),
        ReadError::ConnectionLost(e) => connection_error(&e),
        ReadError::ClosedStream => Error::new(ErrorCode::Cancelled, "KPS stream read cancelled"),
        other => Error::new(ErrorCode::NetworkError, format!("KPS stream read: {other}")),
    }
}

fn write_error(error: WriteError) -> Error {
    match error {
        WriteError::Stopped(code) => Error::new(
            from_wire(code).unwrap_or(ErrorCode::Cancelled),
            "the KPS peer stopped reading",
        ),
        WriteError::ConnectionLost(e) => connection_error(&e),
        WriteError::ClosedStream => Error::new(ErrorCode::Closed, "KPS stream write half ended"),
        other => Error::new(
            ErrorCode::NetworkError,
            format!("KPS stream write: {other}"),
        ),
    }
}
