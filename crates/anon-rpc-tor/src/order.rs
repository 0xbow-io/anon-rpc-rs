pub fn sort_by_key<T, K: Ord>(items: &mut [T], mut key: impl FnMut(&T) -> K) {
    let len = items.len();
    // Bound: one pass per parent node, len / 2 pass.
    for root in (0..len / 2).rev() {
        sift_down(items, root, len, &mut key);
    }
    // Bound: one pass per element taken off the heap, len - 1 pass.
    for end in (1..len).rev() {
        items.swap(0, end);
        sift_down(items, 0, end, &mut key);
    }
    #[cfg(any(feature = "sim", feature = "fuzz"))]
    assert!(
        items.windows(2).all(|pair| match pair {
            [left, right] => key(left) <= key(right),
            _ => true,
        }),
        "the items come out in key order"
    );
}

fn sift_down<T, K: Ord>(
    items: &mut [T],
    mut root: usize,
    end: usize,
    key: &mut impl FnMut(&T) -> K,
) {
    assert!(end <= items.len());
    // Bound: the root's index more than doubles each pass, so usize::BITS pass at most.
    for _ in 0..usize::BITS {
        let Some(left) = root.checked_mul(2).and_then(|twice| twice.checked_add(1)) else {
            return;
        };
        if left >= end {
            return;
        }
        let right = left + 1;
        let child = if right < end && greater(items, right, left, key) {
            right
        } else {
            left
        };
        if !greater(items, child, root, key) {
            return;
        }
        items.swap(root, child);
        root = child;
    }
}

fn greater<T, K: Ord>(items: &[T], a: usize, b: usize, key: &mut impl FnMut(&T) -> K) -> bool {
    match (items.get(a), items.get(b)) {
        (Some(a), Some(b)) => key(a) > key(b),
        _ => false,
    }
}

pub const RADIX_BITS: u32 = 8;
const BUCKETS: usize = 1 << RADIX_BITS;
pub const INSERTION_LEN_MAX: usize = 64;

pub fn sort_by_prefix<T, K: Ord>(
    items: &mut [T],
    prefix: impl Fn(&T) -> u64,
    mut key: impl FnMut(&T) -> K,
) {
    let bucket_of =
        |item: &T| usize::try_from(prefix(item) >> (u64::BITS - RADIX_BITS)).unwrap_or(0);
    let mut ends = [0usize; BUCKETS];
    for item in items.iter() {
        if let Some(end) = ends.get_mut(bucket_of(item)) {
            *end += 1;
        }
    }
    let mut total = 0usize;
    for end in &mut ends {
        total += *end;
        *end = total;
    }
    assert_eq!(total, items.len());
    let mut starts = [0usize; BUCKETS];
    starts.copy_from_slice(&ends);
    starts.rotate_right(1);
    starts[0] = 0;
    let mut next = starts;
    for (bucket, &end) in ends.iter().enumerate() {
        // Bound: each pass places one item in its bucket for good, so items.len() pass at most.
        for _ in 0..=items.len() {
            let Some(&at) = next.get(bucket).filter(|&&at| at < end) else {
                break;
            };
            let home = items.get(at).map_or(bucket, bucket_of);
            let Some(slot) = next.get_mut(home) else {
                break;
            };
            items.swap(at, *slot);
            *slot += 1;
        }
    }
    let mut full_key = |item: &T| (prefix(item), key(item));
    for (&start, &end) in starts.iter().zip(&ends) {
        let Some(bucket) = items.get_mut(start..end) else {
            continue;
        };
        if bucket.len() <= INSERTION_LEN_MAX {
            insertion_sort_by_key(bucket, &mut full_key);
        } else {
            sort_by_key(bucket, &mut full_key);
        }
    }
}

fn insertion_sort_by_key<T, K: Ord>(items: &mut [T], key: &mut impl FnMut(&T) -> K) {
    // Bound: one pass per item after the first.
    for end in 1..items.len() {
        // Bound: each pass moves the item one place left, so end pass at most.
        for at in (1..=end).rev() {
            if !greater(items, at - 1, at, key) {
                break;
            }
            items.swap(at - 1, at);
        }
    }
}

pub fn digest_prefix(digest: &[u8; 32]) -> u64 {
    let (head, _) = digest.split_first_chunk::<8>().unwrap_or((&[0; 8], &[]));
    u64::from_be_bytes(*head)
}
