#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Wake {
    client_ms: Option<u64>,
    sent_ms: Option<u64>,
}

impl Wake {
    pub(crate) fn client(&mut self, at_ms: u64) {
        self.client_ms = Some(at_ms);
    }

    pub(crate) fn ticked(&mut self, now_ms: u64) {
        self.client_ms = self.client_ms.filter(|&at_ms| at_ms > now_ms);
    }

    pub(crate) fn fired(&mut self) {
        self.sent_ms = None;
    }

    pub(crate) fn settle(&mut self, stall_ms: Option<u64>) -> Option<u64> {
        let client_ms = if stall_ms.is_some() && sim_canary!("stall-wake-replaces") {
            None
        } else {
            self.client_ms
        };
        let wanted_ms = match (client_ms, stall_ms) {
            (Some(client_ms), Some(stall_ms)) => Some(client_ms.min(stall_ms)),
            (client_ms, stall_ms) => client_ms.or(stall_ms),
        }?;
        if self.sent_ms == Some(wanted_ms) {
            return None;
        }
        self.sent_ms = Some(wanted_ms);
        Some(wanted_ms)
    }
}
