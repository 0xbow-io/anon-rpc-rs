use crate::group::NamedGroup;

pub const MAX_NAME_LEN: usize = 253;

pub trait GroupCache {
    fn get(&self, server: &[u8]) -> Option<NamedGroup>;
    fn put(&mut self, server: &[u8], group: NamedGroup);
}

#[derive(Clone, Copy, Debug, Default)]
pub struct NoCache;

impl GroupCache for NoCache {
    fn get(&self, _: &[u8]) -> Option<NamedGroup> {
        None
    }

    fn put(&mut self, _: &[u8], _: NamedGroup) {}
}

#[derive(Clone, Copy, Debug)]
struct Entry {
    name: [u8; MAX_NAME_LEN],
    len: usize,
    group: NamedGroup,
    used: u64,
}

#[derive(Clone, Debug)]
pub struct FixedGroupCache<const N: usize> {
    entries: [Option<Entry>; N],
    clock: u64,
}

impl<const N: usize> Default for FixedGroupCache<N> {
    fn default() -> Self {
        Self {
            entries: [None; N],
            clock: 0,
        }
    }
}

impl<const N: usize> FixedGroupCache<N> {
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `find_spec` proves every index in range"
    )]
    fn find(&self, server: &[u8]) -> Option<usize> {
        let mut i = 0;
        // Bound: one pass per cache slot, N of them.
        while i < N {
            if let Some(e) = &self.entries[i]
                && &e.name[..e.len] == server
            {
                return Some(i);
            }
            i += 1;
        }
        None
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `stored_spec` proves every index in range"
    )]
    fn stored(&self, i: usize) -> u64 {
        match &self.entries[i] {
            Some(e) => e.used,
            None => 0,
        }
    }

    fn victim(&self) -> usize {
        let mut best = 0;
        let mut i = 1;
        // Bound: one pass per cache slot, N of them.
        while i < N {
            if self.stored(i) < self.stored(best) {
                best = i;
            }
            i += 1;
        }
        best
    }
}

impl<const N: usize> GroupCache for FixedGroupCache<N> {
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `get_spec` proves every index in range"
    )]
    fn get(&self, server: &[u8]) -> Option<NamedGroup> {
        let i = self.find(server)?;
        let entry = self.entries[i].as_ref()?;
        Some(entry.group)
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `put_spec` proves every index in range"
    )]
    fn put(&mut self, server: &[u8], group: NamedGroup) {
        if N == 0 || server.len() > MAX_NAME_LEN {
            return;
        }
        self.clock += 1;
        let i = match self.find(server) {
            Some(i) => i,
            None => self.victim(),
        };
        let mut name = [0; MAX_NAME_LEN];
        name[..server.len()].copy_from_slice(server);
        self.entries[i] = Some(Entry {
            name,
            len: server.len(),
            group,
            used: self.clock,
        });
    }
}
