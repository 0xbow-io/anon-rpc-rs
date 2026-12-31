use alloc::collections::BTreeMap;
use alloc::string::String;

pub const ISOLATION_KEYS_MAX: usize = 4_096;
pub const UNKEYED: u64 = 0;

#[derive(Debug, Default)]
pub(crate) struct Keys {
    ids: BTreeMap<String, u64>,
    made: u64,
}

impl Keys {
    pub(crate) fn id(&mut self, isolation: Option<String>) -> u64 {
        let Some(name) = isolation else {
            return UNKEYED;
        };
        if let Some(&id) = self.ids.get(&name) {
            return id;
        }
        if self.ids.len() >= ISOLATION_KEYS_MAX {
            self.ids.clear();
            if sim_canary!("wasm-keys-reuse-ids") {
                self.made = UNKEYED;
            }
        }
        self.made += 1;
        self.ids.insert(name, self.made);
        self.made
    }

    #[cfg(feature = "sim")]
    pub(crate) fn kept(&self) -> usize {
        self.ids.len()
    }
}
