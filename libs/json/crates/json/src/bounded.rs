#[must_use]
#[expect(
    clippy::disallowed_methods,
    reason = "the one reviewed pre-allocation: it caps the length at a named maximum first"
)]
pub fn vec_up_to<T>(requested: usize, max: usize) -> Vec<T> {
    let requested = requested.min(max);
    let reserved = Vec::with_capacity(requested);
    assert!(reserved.capacity() >= requested);
    reserved
}

#[inline]
pub(crate) fn insert_at<T>(entries: &mut Vec<T>, index: usize, value: T) {
    entries.insert(index, value);
}
