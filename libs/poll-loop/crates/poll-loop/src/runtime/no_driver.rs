use core::convert::Infallible;
use std::future::Future;
use std::io::ErrorKind;

use super::Runtime;
use crate::seam::NetError;

pub struct Driver {
    never: Infallible,
}

impl Runtime {
    pub fn driver(&self) -> Result<Driver, NetError> {
        Err(NetError::Io(ErrorKind::Unsupported))
    }
}

impl Driver {
    pub fn turn(&mut self) -> usize {
        match self.never {}
    }

    pub fn block_on<F: Future>(&mut self, _future: F) -> F::Output {
        match self.never {}
    }
}

#[cfg(unix)]
impl std::os::fd::AsRawFd for Driver {
    fn as_raw_fd(&self) -> std::os::fd::RawFd {
        match self.never {}
    }
}
