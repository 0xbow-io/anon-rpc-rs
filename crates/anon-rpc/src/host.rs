use std::sync::Arc;

use poll_loop::{BoxFuture, HOST_TASKS_MAX, Net, NetError};

use crate::{Error, ErrorCode};

#[derive(Clone)]
pub struct HostLoop {
    net: Arc<dyn Net>,
}

impl HostLoop {
    pub(crate) fn new(net: Arc<dyn Net>) -> HostLoop {
        HostLoop { net }
    }

    pub fn runs_on(&self, net: &Arc<dyn Net>) -> bool {
        std::ptr::addr_eq(Arc::as_ptr(&self.net), Arc::as_ptr(net))
    }

    pub fn spawn(&self, task: BoxFuture<()>) -> Result<(), Error> {
        match self.net.spawn_host(task) {
            Ok(()) => Ok(()),
            Err(_) if sim_canary!("host-refusal-lost") => Ok(()),
            Err(NetError::Shutdown) => Err(Error::new(
                ErrorCode::Closed,
                "the worker's network loop has stopped",
            )),
            Err(_) => Err(Error::new(
                ErrorCode::QueueFull,
                format!("more than {HOST_TASKS_MAX} host tasks wait on the worker's network loop"),
            )),
        }
    }
}
