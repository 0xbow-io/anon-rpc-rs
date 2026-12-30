use std::collections::BTreeMap;
use std::format;
use std::string::String;

use super::{Draw, drbg};
use crate::keys::{ISOLATION_KEYS_MAX, Keys, UNKEYED};

pub const CALLS: usize = 3 * ISOLATION_KEYS_MAX;
const NAMES: u64 = 2 * ISOLATION_KEYS_MAX as u64;
const UNKEYED_ONE_IN: u64 = 8;
const AGAIN_ONE_IN: u64 = 8;

pub fn judge_keys(seed: u64) -> Result<(), String> {
    let mut drbg = drbg(seed, b'k');
    let mut keys = Keys::default();
    let mut owners: BTreeMap<u64, String> = BTreeMap::new();
    for call in 0..CALLS {
        let fail = |why: &str| Err(format!("keys seed {seed}: call {call} {why}"));
        if drbg.draw(UNKEYED_ONE_IN) == 0 && keys.id(None) != UNKEYED {
            return fail("without a key got a key's id");
        }
        let name = format!("account-{}", drbg.draw(NAMES));
        let id = keys.id(Some(name.clone()));
        if id == UNKEYED {
            return fail("with a key got the id of the calls without one");
        }
        if owners.entry(id).or_insert_with(|| name.clone()) != &name {
            return fail("got an id that another key had");
        }
        if drbg.draw(AGAIN_ONE_IN) == 0 && keys.id(Some(name)) != id {
            return fail("got two ids for one key in a row");
        }
        if keys.kept() > ISOLATION_KEYS_MAX {
            return fail("grew the table past its bound");
        }
    }
    if owners.len() <= ISOLATION_KEYS_MAX {
        return Err(format!("keys seed {seed}: the table never filled"));
    }
    Ok(())
}
