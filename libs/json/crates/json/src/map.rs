use std::borrow::Borrow;
use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::collections::btree_map;
use std::fmt;
use std::hash::{Hash, Hasher};
use std::iter::{FromIterator, FusedIterator};
use std::ops;

use crate::value::Value;

pub(crate) const SMALL_MAX: usize = 64;

const _: () = assert!(size_of::<Map<String, Value>>() == size_of::<Vec<(String, Value)>>());

#[derive(Clone)]
pub struct Map<K = String, V = Value> {
    repr: Repr<K, V>,
}

#[derive(Clone)]
enum Repr<K, V> {
    Small(Vec<(K, V)>),
    #[expect(
        clippy::box_collection,
        reason = "the box keeps a map, and so a Value, the size of a vector"
    )]
    Large(Box<BTreeMap<K, V>>),
}

impl Default for Map<String, Value> {
    fn default() -> Self {
        Self::new()
    }
}

#[inline]
pub(crate) fn search<Q>(entries: &[(String, Value)], key: &Q) -> Result<usize, usize>
where
    String: Borrow<Q>,
    Q: ?Sized + Ord,
{
    let Some((last, _)) = entries.last() else {
        return Err(0);
    };
    match last.borrow().cmp(key) {
        Ordering::Less => Err(entries.len()),
        Ordering::Equal => Ok(entries.len() - 1),
        Ordering::Greater => entries.binary_search_by(|(probe, _)| probe.borrow().cmp(key)),
    }
}

#[inline]
pub(crate) fn search_key(entries: &[(String, Value)], key: &str) -> Result<usize, usize> {
    let Some((last, _)) = entries.last() else {
        return Err(0);
    };
    match key_order(last, key) {
        Ordering::Less => Err(entries.len()),
        Ordering::Equal => Ok(entries.len() - 1),
        Ordering::Greater => entries.binary_search_by(|(probe, _)| key_order(probe, key)),
    }
}

#[inline]
pub(crate) fn key_order(a: &str, b: &str) -> Ordering {
    let order = prefix_order(a.as_bytes(), b.as_bytes());
    #[cfg(feature = "invariant-checks")]
    assert_eq!(
        order,
        a.cmp(b),
        "a key order that is not the strings' order"
    );
    order
}

#[inline]
fn prefix_order(a: &[u8], b: &[u8]) -> Ordering {
    if let (Some(x), Some(y)) = (a.first_chunk::<8>(), b.first_chunk::<8>()) {
        let (x, y) = (u64::from_be_bytes(*x), u64::from_be_bytes(*y));
        if x != y {
            return x.cmp(&y);
        }
    } else if let (Some(x), Some(y)) = (a.first(), b.first())
        && x != y
    {
        return x.cmp(y);
    }
    a.cmp(b)
}

const SCAN_MAX: usize = 16;

#[inline]
fn find<Q>(entries: &[(String, Value)], key: &Q) -> Option<usize>
where
    String: Borrow<Q>,
    Q: ?Sized + Ord,
{
    if entries.len() <= SCAN_MAX {
        return entries.iter().position(|(probe, _)| probe.borrow() == key);
    }
    search(entries, key).ok()
}

impl Map<String, Value> {
    #[must_use]
    pub const fn new() -> Self {
        Self {
            repr: Repr::Small(Vec::new()),
        }
    }

    #[must_use]
    pub fn with_capacity(capacity: usize) -> Self {
        Self {
            repr: Repr::Small(crate::bounded::vec_up_to(capacity, SMALL_MAX)),
        }
    }

    pub(crate) fn from_sorted(entries: Vec<(String, Value)>) -> Self {
        assert!(
            entries.is_sorted_by(|(a, _), (b, _)| key_order(a, b).is_lt()),
            "a map's entries out of order"
        );
        if entries.len() > SMALL_MAX {
            return Self {
                repr: Repr::Large(Box::new(entries.into_iter().collect())),
            };
        }
        Self {
            repr: Repr::Small(entries),
        }
    }

    pub(crate) fn as_small(&self) -> Option<&[(String, Value)]> {
        match &self.repr {
            Repr::Small(entries) => Some(entries),
            Repr::Large(_) => None,
        }
    }

    pub fn clear(&mut self) {
        self.repr = Repr::Small(Vec::new());
    }

    pub fn get<Q>(&self, key: &Q) -> Option<&Value>
    where
        String: Borrow<Q>,
        Q: ?Sized + Ord,
    {
        self.get_key_value(key).map(|(_, value)| value)
    }

    pub fn contains_key<Q>(&self, key: &Q) -> bool
    where
        String: Borrow<Q>,
        Q: ?Sized + Ord,
    {
        match &self.repr {
            Repr::Small(entries) => find(entries, key).is_some(),
            Repr::Large(large) => large.contains_key(key),
        }
    }

    pub fn get_mut<Q>(&mut self, key: &Q) -> Option<&mut Value>
    where
        String: Borrow<Q>,
        Q: ?Sized + Ord,
    {
        match &mut self.repr {
            Repr::Small(entries) => find(entries, key)
                .and_then(|index| entries.get_mut(index))
                .map(|(_, value)| value),
            Repr::Large(map) => map.get_mut(key),
        }
    }

    pub fn get_key_value<Q>(&self, key: &Q) -> Option<(&String, &Value)>
    where
        String: Borrow<Q>,
        Q: ?Sized + Ord,
    {
        match &self.repr {
            Repr::Small(entries) => find(entries, key)
                .and_then(|index| entries.get(index))
                .map(|(key, value)| (key, value)),
            Repr::Large(map) => map.get_key_value(key),
        }
    }

    pub fn insert(&mut self, key: String, item: Value) -> Option<Value> {
        let index = match &mut self.repr {
            Repr::Large(large) => return large.insert(key, item),
            Repr::Small(entries) => match search(entries, key.as_str()) {
                Ok(index) => {
                    if let Some((_, slot)) = entries.get_mut(index) {
                        return Some(std::mem::replace(slot, item));
                    }
                    return None;
                }
                Err(index) => index,
            },
        };
        insert_new(&mut self.repr, index, key, item);
        None
    }

    pub fn remove<Q>(&mut self, key: &Q) -> Option<Value>
    where
        String: Borrow<Q>,
        Q: ?Sized + Ord,
    {
        self.remove_entry(key).map(|(_, value)| value)
    }

    pub fn remove_entry<Q>(&mut self, key: &Q) -> Option<(String, Value)>
    where
        String: Borrow<Q>,
        Q: ?Sized + Ord,
    {
        match &mut self.repr {
            Repr::Small(entries) => match search(entries, key) {
                Ok(index) => Some(entries.remove(index)),
                Err(_) => None,
            },
            Repr::Large(map) => map.remove_entry(key),
        }
    }

    pub fn append(&mut self, other: &mut Self) {
        let taken = std::mem::take(other);
        self.extend(taken);
    }

    pub fn entry<S: Into<String>>(&mut self, key: S) -> Entry<'_> {
        let key = key.into();
        let found = match &self.repr {
            Repr::Small(entries) => search(entries, key.as_str()),
            Repr::Large(_) => Err(0),
        };
        match (&mut self.repr, found) {
            (Repr::Large(map), _) => match map.entry(key) {
                btree_map::Entry::Vacant(vacant) => Entry::Vacant(VacantEntry {
                    inner: VacantInner::Large(vacant),
                }),
                btree_map::Entry::Occupied(occupied) => Entry::Occupied(OccupiedEntry {
                    inner: OccupiedInner::Large(occupied),
                }),
            },
            (Repr::Small(entries), Ok(index)) => Entry::Occupied(OccupiedEntry {
                inner: OccupiedInner::Small { entries, index },
            }),
            (repr, Err(index)) => Entry::Vacant(VacantEntry {
                inner: VacantInner::Small { repr, index, key },
            }),
        }
    }

    #[must_use]
    pub fn len(&self) -> usize {
        match &self.repr {
            Repr::Small(entries) => entries.len(),
            Repr::Large(map) => map.len(),
        }
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn iter(&self) -> Iter<'_> {
        Iter(match &self.repr {
            Repr::Small(entries) => Either::Small(entries.iter()),
            Repr::Large(large) => Either::Large(large.iter()),
        })
    }

    pub fn iter_mut(&mut self) -> IterMut<'_> {
        IterMut(match &mut self.repr {
            Repr::Small(entries) => Either::Small(entries.iter_mut()),
            Repr::Large(map) => Either::Large(map.iter_mut()),
        })
    }

    pub fn keys(&self) -> Keys<'_> {
        Keys(self.iter())
    }

    pub fn values(&self) -> Values<'_> {
        Values(self.iter())
    }

    pub fn values_mut(&mut self) -> ValuesMut<'_> {
        ValuesMut(self.iter_mut())
    }

    pub fn into_values(self) -> IntoValues {
        IntoValues(self.into_iter())
    }

    pub fn retain<F: FnMut(&String, &mut Value) -> bool>(&mut self, mut keep: F) {
        match &mut self.repr {
            Repr::Small(entries) => entries.retain_mut(|(key, value)| keep(key, value)),
            Repr::Large(map) => map.retain(keep),
        }
    }

    #[inline]
    pub(crate) fn take_small(&mut self) -> Option<Vec<(String, Value)>> {
        match &mut self.repr {
            Repr::Small(entries) => Some(std::mem::take(entries)),
            Repr::Large(_) => None,
        }
    }

    pub(crate) fn into_small(self) -> Result<Vec<(String, Value)>, Self> {
        match self.repr {
            Repr::Small(entries) => Ok(entries),
            repr @ Repr::Large(_) => Err(Self { repr }),
        }
    }

    pub const fn sort_keys(&mut self) {}
}

#[derive(Clone)]
enum Either<S, L> {
    Small(S),
    Large(L),
}

macro_rules! either_iterator {
    ($name:ident<$($lt:lifetime)?> => $item:ty, $small:expr, $large:expr) => {
        impl$(<$lt>)? Iterator for $name$(<$lt>)? {
            type Item = $item;

            #[inline]
            fn next(&mut self) -> Option<$item> {
                match &mut self.0 {
                    Either::Small(inner) => inner.next().map($small),
                    Either::Large(inner) => inner.next().map($large),
                }
            }

            #[inline]
            fn size_hint(&self) -> (usize, Option<usize>) {
                match &self.0 {
                    Either::Small(inner) => inner.size_hint(),
                    Either::Large(inner) => inner.size_hint(),
                }
            }
        }

        impl$(<$lt>)? DoubleEndedIterator for $name$(<$lt>)? {
            #[inline]
            fn next_back(&mut self) -> Option<$item> {
                match &mut self.0 {
                    Either::Small(inner) => inner.next_back().map($small),
                    Either::Large(inner) => inner.next_back().map($large),
                }
            }
        }

        impl$(<$lt>)? ExactSizeIterator for $name$(<$lt>)? {}

        impl$(<$lt>)? FusedIterator for $name$(<$lt>)? {}
    };
}

#[derive(Clone)]
pub struct Iter<'a>(
    Either<std::slice::Iter<'a, (String, Value)>, btree_map::Iter<'a, String, Value>>,
);
either_iterator!(Iter<'a> => (&'a String, &'a Value), |(key, value)| (key, value), |entry| entry);

pub struct IterMut<'a>(
    Either<std::slice::IterMut<'a, (String, Value)>, btree_map::IterMut<'a, String, Value>>,
);
either_iterator!(
    IterMut<'a> => (&'a String, &'a mut Value),
    |(key, value)| (&*key, value),
    |entry| entry
);

pub struct IntoIter(
    Either<std::vec::IntoIter<(String, Value)>, btree_map::IntoIter<String, Value>>,
);
either_iterator!(IntoIter<> => (String, Value), |entry| entry, |entry| entry);

#[derive(Clone)]
pub struct Keys<'a>(Iter<'a>);

#[derive(Clone)]
pub struct Values<'a>(Iter<'a>);

pub struct ValuesMut<'a>(IterMut<'a>);

pub struct IntoValues(IntoIter);

macro_rules! projected_iterator {
    ($name:ident<$($lt:lifetime)?> => $item:ty, $project:expr) => {
        impl$(<$lt>)? Iterator for $name$(<$lt>)? {
            type Item = $item;

            #[inline]
            fn next(&mut self) -> Option<$item> {
                self.0.next().map($project)
            }

            #[inline]
            fn size_hint(&self) -> (usize, Option<usize>) {
                self.0.size_hint()
            }
        }

        impl$(<$lt>)? DoubleEndedIterator for $name$(<$lt>)? {
            #[inline]
            fn next_back(&mut self) -> Option<$item> {
                self.0.next_back().map($project)
            }
        }

        impl$(<$lt>)? ExactSizeIterator for $name$(<$lt>)? {}

        impl$(<$lt>)? FusedIterator for $name$(<$lt>)? {}
    };
}

projected_iterator!(Keys<'a> => &'a String, |(key, _)| key);
projected_iterator!(Values<'a> => &'a Value, |(_, value)| value);
projected_iterator!(ValuesMut<'a> => &'a mut Value, |(_, value)| value);
projected_iterator!(IntoValues<> => Value, |(_, value)| value);

impl PartialEq for Map<String, Value> {
    fn eq(&self, other: &Self) -> bool {
        self.len() == other.len() && self.iter().eq(other.iter())
    }
}

impl Eq for Map<String, Value> {}

impl Hash for Map<String, Value> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_usize(self.len());
        for entry in self {
            entry.hash(state);
        }
    }
}

impl fmt::Debug for Map<String, Value> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.debug_map().entries(self.iter()).finish()
    }
}

impl<Q> ops::Index<&Q> for Map<String, Value>
where
    String: Borrow<Q>,
    Q: ?Sized + Ord,
{
    type Output = Value;

    #[expect(
        clippy::expect_used,
        reason = "indexing a missing key panics, as serde_json's map does"
    )]
    fn index(&self, index: &Q) -> &Value {
        self.get(index).expect("no entry found for key")
    }
}

impl<Q> ops::IndexMut<&Q> for Map<String, Value>
where
    String: Borrow<Q>,
    Q: ?Sized + Ord,
{
    #[expect(
        clippy::expect_used,
        reason = "indexing a missing key panics, as serde_json's map does"
    )]
    fn index_mut(&mut self, index: &Q) -> &mut Value {
        self.get_mut(index).expect("no entry found for key")
    }
}

impl IntoIterator for Map<String, Value> {
    type Item = (String, Value);
    type IntoIter = IntoIter;

    fn into_iter(self) -> IntoIter {
        IntoIter(match self.repr {
            Repr::Small(entries) => Either::Small(entries.into_iter()),
            Repr::Large(map) => Either::Large((*map).into_iter()),
        })
    }
}

impl<'a> IntoIterator for &'a Map<String, Value> {
    type Item = (&'a String, &'a Value);
    type IntoIter = Iter<'a>;

    fn into_iter(self) -> Iter<'a> {
        self.iter()
    }
}

impl<'a> IntoIterator for &'a mut Map<String, Value> {
    type Item = (&'a String, &'a mut Value);
    type IntoIter = IterMut<'a>;

    fn into_iter(self) -> IterMut<'a> {
        self.iter_mut()
    }
}

impl FromIterator<(String, Value)> for Map<String, Value> {
    fn from_iter<T: IntoIterator<Item = (String, Value)>>(iter: T) -> Self {
        let mut entries: Vec<(String, Value)> = iter.into_iter().collect();
        if entries.len() > SMALL_MAX {
            return Self {
                repr: Repr::Large(Box::new(entries.into_iter().collect())),
            };
        }
        if !entries.is_sorted_by(|(a, _), (b, _)| a < b) {
            entries.reverse();
            entries.sort_by(|(a, _), (b, _)| a.cmp(b));
            entries.dedup_by(|(later, _), (kept, _)| later == kept);
        }
        #[cfg(feature = "invariant-checks")]
        assert!(
            entries.is_sorted_by(|(a, _), (b, _)| a < b),
            "a collected small map's keys out of order"
        );
        Self {
            repr: Repr::Small(entries),
        }
    }
}

impl Extend<(String, Value)> for Map<String, Value> {
    fn extend<T: IntoIterator<Item = (String, Value)>>(&mut self, iter: T) {
        for (key, value) in iter {
            self.insert(key, value);
        }
    }
}

impl From<BTreeMap<String, Value>> for Map<String, Value> {
    fn from(map: BTreeMap<String, Value>) -> Self {
        if map.len() > SMALL_MAX {
            return Self {
                repr: Repr::Large(Box::new(map)),
            };
        }
        Self {
            repr: Repr::Small(map.into_iter().collect()),
        }
    }
}

pub enum Entry<'a> {
    Vacant(VacantEntry<'a>),
    Occupied(OccupiedEntry<'a>),
}

fn insert_new(
    repr: &mut Repr<String, Value>,
    index: usize,
    key: String,
    item: Value,
) -> &mut Value {
    if let Repr::Small(entries) = repr
        && entries.len() >= SMALL_MAX
    {
        let entries = std::mem::take(entries);
        *repr = Repr::Large(Box::new(BTreeMap::from_iter(entries)));
    }
    match repr {
        Repr::Large(large) => {
            #[cfg(feature = "invariant-checks")]
            assert!(
                !large.contains_key(&key),
                "an insert of a key the map holds"
            );
            large.entry(key).or_insert(item)
        }
        Repr::Small(entries) => {
            assert!(index <= entries.len(), "an insert index past the entries");
            crate::bounded::insert_at(entries, index, (key, item));
            #[cfg(feature = "invariant-checks")]
            assert!(
                entries.is_sorted_by(|(a, _), (b, _)| a < b),
                "an insert left a small map's keys out of order"
            );
            &mut at_mut(entries, index).1
        }
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "an entry's reference has no fallback, and the index is in range by construction"
)]
fn at(entries: &[(String, Value)], index: usize) -> &(String, Value) {
    &entries[index]
}

#[expect(
    clippy::indexing_slicing,
    reason = "an entry's reference has no fallback, and the index is in range by construction"
)]
fn at_mut(entries: &mut [(String, Value)], index: usize) -> &mut (String, Value) {
    &mut entries[index]
}

pub struct VacantEntry<'a> {
    inner: VacantInner<'a>,
}

enum VacantInner<'a> {
    Small {
        repr: &'a mut Repr<String, Value>,
        index: usize,
        key: String,
    },
    Large(btree_map::VacantEntry<'a, String, Value>),
}

pub struct OccupiedEntry<'a> {
    inner: OccupiedInner<'a>,
}

enum OccupiedInner<'a> {
    Small {
        entries: &'a mut Vec<(String, Value)>,
        index: usize,
    },
    Large(btree_map::OccupiedEntry<'a, String, Value>),
}

impl<'a> Entry<'a> {
    #[must_use]
    pub fn key(&self) -> &String {
        match self {
            Self::Vacant(entry) => entry.key(),
            Self::Occupied(entry) => entry.key(),
        }
    }

    pub fn or_insert(self, default: Value) -> &'a mut Value {
        match self {
            Self::Vacant(entry) => entry.insert(default),
            Self::Occupied(entry) => entry.into_mut(),
        }
    }

    pub fn or_insert_with<F: FnOnce() -> Value>(self, default: F) -> &'a mut Value {
        match self {
            Self::Vacant(entry) => entry.insert(default()),
            Self::Occupied(entry) => entry.into_mut(),
        }
    }

    #[must_use]
    pub fn and_modify<F: FnOnce(&mut Value)>(self, change: F) -> Self {
        match self {
            Self::Occupied(mut entry) => {
                change(entry.get_mut());
                Self::Occupied(entry)
            }
            Self::Vacant(entry) => Self::Vacant(entry),
        }
    }
}

impl<'a> VacantEntry<'a> {
    #[must_use]
    pub fn key(&self) -> &String {
        match &self.inner {
            VacantInner::Small { key, .. } => key,
            VacantInner::Large(vacant) => vacant.key(),
        }
    }

    pub fn insert(self, value: Value) -> &'a mut Value {
        match self.inner {
            VacantInner::Small { repr, index, key } => insert_new(repr, index, key, value),
            VacantInner::Large(vacant) => vacant.insert(value),
        }
    }
}

impl<'a> OccupiedEntry<'a> {
    #[must_use]
    pub fn key(&self) -> &String {
        match &self.inner {
            OccupiedInner::Small { entries, index } => &at(entries, *index).0,
            OccupiedInner::Large(occupied) => occupied.key(),
        }
    }

    #[must_use]
    pub fn get(&self) -> &Value {
        match &self.inner {
            OccupiedInner::Small { entries, index } => &at(entries, *index).1,
            OccupiedInner::Large(occupied) => occupied.get(),
        }
    }

    pub fn get_mut(&mut self) -> &mut Value {
        match &mut self.inner {
            OccupiedInner::Small { entries, index } => &mut at_mut(entries, *index).1,
            OccupiedInner::Large(occupied) => occupied.get_mut(),
        }
    }

    #[must_use]
    pub fn into_mut(self) -> &'a mut Value {
        match self.inner {
            OccupiedInner::Small { entries, index } => &mut at_mut(entries, index).1,
            OccupiedInner::Large(occupied) => occupied.into_mut(),
        }
    }

    pub fn insert(&mut self, value: Value) -> Value {
        std::mem::replace(self.get_mut(), value)
    }

    #[must_use]
    pub fn remove(self) -> Value {
        match self.inner {
            OccupiedInner::Small { entries, index } => entries.remove(index).1,
            OccupiedInner::Large(occupied) => occupied.remove(),
        }
    }
}

pub trait CollectObject: Iterator<Item = (String, Value)> + Sized {
    fn collect_object(self) -> Map<String, Value> {
        object(self.collect())
    }
}

impl<I: Iterator<Item = (String, Value)>> CollectObject for I {}

fn object(members: Vec<(String, Value)>) -> Map<String, Value> {
    members.into_iter().collect()
}
