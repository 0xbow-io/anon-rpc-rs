use anon_rpc_tor::conn::{Tls, TlsFailure};

pub struct SimTls {
    out: Vec<u8>,
    out_at: usize,
    plain: Vec<u8>,
    plain_at: usize,
    leaf_sha256: [u8; 32],
}

impl SimTls {
    pub fn new(leaf_sha256: [u8; 32]) -> Self {
        Self {
            out: Vec::new(),
            out_at: 0,
            plain: Vec::new(),
            plain_at: 0,
            leaf_sha256,
        }
    }
}

impl Tls for SimTls {
    fn output(&self) -> &[u8] {
        &self.out[self.out_at..]
    }

    fn consume_output(&mut self, len: usize) {
        self.out_at += len;
        assert!(self.out_at <= self.out.len());
        if self.out_at == self.out.len() {
            self.out = Vec::new();
            self.out_at = 0;
        }
    }

    fn input(&mut self, bytes: &[u8]) -> Result<usize, TlsFailure> {
        self.plain.extend_from_slice(bytes);
        Ok(bytes.len())
    }

    fn read(&mut self, out: &mut [u8]) -> Result<usize, TlsFailure> {
        let unread = &self.plain[self.plain_at..];
        let len = out.len().min(unread.len());
        out[..len].copy_from_slice(&unread[..len]);
        self.plain_at += len;
        if self.plain_at == self.plain.len() {
            self.plain = Vec::new();
            self.plain_at = 0;
        }
        Ok(len)
    }

    fn write(&mut self, data: &[u8]) -> Result<usize, TlsFailure> {
        self.out.extend_from_slice(data);
        Ok(data.len())
    }

    fn is_connected(&self) -> bool {
        true
    }

    fn peer_closed(&self) -> bool {
        false
    }

    fn leaf_sha256(&self) -> Option<[u8; 32]> {
        Some(self.leaf_sha256)
    }
}
