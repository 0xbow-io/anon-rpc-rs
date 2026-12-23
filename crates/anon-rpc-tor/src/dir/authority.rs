use core::net::SocketAddr;

use super::args::RSA_ID_LEN;

pub use super::fallback::{
    AUTHORITIES, FALLBACK_DIRS, FALLBACK_DIRS_GENERATED, FALLBACK_DIRS_SOURCE,
};

const ED25519_ID_LEN: usize = 32;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Authority {
    pub nickname: &'static str,
    pub v3ident: [u8; RSA_ID_LEN],
    pub dir_ports: &'static [SocketAddr],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FallbackDir {
    pub rsa_identity: [u8; RSA_ID_LEN],
    pub ed25519_identity: [u8; ED25519_ID_LEN],
    pub or_ports: &'static [SocketAddr],
}
