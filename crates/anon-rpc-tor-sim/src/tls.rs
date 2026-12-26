use anon_rpc_tor::conn::{RECORD_PLAIN_LEN_MAX, Tls, TlsFailure};

pub const OUTPUT_LEN_MAX: usize = RECORD_PLAIN_LEN_MAX;

pub struct SimTls {
    out: Vec<u8>,
    out_at: usize,
    plain: Vec<u8>,
    plain_at: usize,
    leaf_sha256: [u8; 32],
    writes_left: Option<u32>,
}

impl SimTls {
    pub fn new(leaf_sha256: [u8; 32]) -> Self {
        Self {
            out: Vec::new(),
            out_at: 0,
            plain: Vec::new(),
            plain_at: 0,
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
        if let Some(left) = self.writes_left.as_mut() {
            if *left == 0 {
                return Err(TlsFailure);
            }
            *left -= 1;
        }
        let held = self.out.len() - self.out_at;
        let taken = data.len().min(OUTPUT_LEN_MAX.saturating_sub(held));
        self.out.extend_from_slice(&data[..taken]);
        Ok(taken)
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
