use anon_rpc_tor::conn::{Tls, TlsFailure};

pub struct SimTls {
    out: Vec<u8>,
    plain: Vec<u8>,
    leaf_sha256: [u8; 32],
    writes_left: Option<u32>,
}

impl SimTls {
    pub fn new(leaf_sha256: [u8; 32]) -> Self {
        Self {
            out: Vec::new(),
            plain: Vec::new(),
            leaf_sha256,
            writes_left: None,
        }
    }

    pub fn breaking_after(leaf_sha256: [u8; 32], writes: u32) -> Self {
        Self {
            writes_left: Some(writes),
            ..Self::new(leaf_sha256)
        }
    }
}

impl Tls for SimTls {
    fn output(&self) -> &[u8] {
        &self.out
    }

    fn consume_output(&mut self, len: usize) {
        self.out.drain(..len);
    }

    fn input(&mut self, bytes: &[u8]) -> Result<usize, TlsFailure> {
        self.plain.extend_from_slice(bytes);
        Ok(bytes.len())
    }

    fn read(&mut self, out: &mut [u8]) -> Result<usize, TlsFailure> {
        let len = out.len().min(self.plain.len());
        out[..len].copy_from_slice(&self.plain[..len]);
        self.plain.drain(..len);
        Ok(len)
    }

    fn write(&mut self, data: &[u8]) -> Result<usize, TlsFailure> {
        if let Some(left) = self.writes_left.as_mut() {
            if *left == 0 {
                return Err(TlsFailure);
            }
            *left -= 1;
        }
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
