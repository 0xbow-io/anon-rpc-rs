#![expect(
    clippy::disallowed_types,
    reason = "the worker writes the booted route once and callers read it to start an unkeyed exchange without a round trip through the mailbox; the worker stays its only writer"
)]

use std::sync::OnceLock;

use crate::fetch::Route;

pub(crate) struct Base(OnceLock<Route>);

impl Base {
    pub(crate) fn new() -> Base {
        Base(OnceLock::new())
    }

    pub(crate) fn set(&self, route: Route) {
        let set = self.0.set(route);
        assert!(set.is_ok(), "the worker boots once");
    }

    pub(crate) fn get(&self) -> Option<&Route> {
        self.0.get()
    }
}
