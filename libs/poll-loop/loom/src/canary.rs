use std::cell::Cell;

thread_local! {
    static ARMED: Cell<Option<&'static str>> = const { Cell::new(None) };
}

pub(crate) fn armed(name: &str) -> bool {
    ARMED.with(|armed| armed.get() == Some(name))
}

pub(crate) fn arm(name: Option<&'static str>) {
    ARMED.with(|armed| armed.set(name));
}
