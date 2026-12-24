#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sent {
    Queued { start: usize },
    Consumed { start: usize },
    Written,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Loss {
    Connection,
    Unprocessed,
}

impl Sent {
    #[must_use]
    pub fn body_taken(self) -> Sent {
        match self {
            Sent::Queued { start } => Sent::Consumed { start },
            Sent::Consumed { .. } | Sent::Written => self,
        }
    }

    #[must_use]
    pub fn after_write(self, written: usize) -> Sent {
        match self {
            Sent::Queued { start } | Sent::Consumed { start } if written > start => Sent::Written,
            Sent::Queued { .. } | Sent::Consumed { .. } | Sent::Written => self,
        }
    }

    pub fn may_send_again(self, loss: Loss) -> bool {
        match loss {
            Loss::Connection => matches!(self, Sent::Queued { .. }),
            Loss::Unprocessed => !matches!(self, Sent::Consumed { .. }),
        }
    }
}
