//! A tiny library whose functions are formally verified in Lean 4.
//!
//! Charon translates this crate to LLBC, and Aeneas translates the LLBC to a
//! Lean model (`proofs/LeanProofExampl/Code/Funs.lean`). The specifications
//! are in `proofs/LeanProofExampl/Specs.lean`, the proofs in `Proofs.lean`.
//!
//! In the Lean model, every arithmetic overflow, out-of-bounds index and
//! panic becomes an explicit failure, so each specification also proves
//! that the function cannot panic.

/// Returns the midpoint `(lo + hi) / 2` (rounded down) of `lo` and `hi`,
/// where `lo <= hi`.
///
/// It computes `lo + (hi - lo) / 2` instead of `(lo + hi) / 2`, because
/// `lo + hi` overflows when both are large. That overflow is the classic
/// binary-search bug, which went unnoticed for years in the JDK.
///
/// Proved in Lean: if `lo <= hi`, it neither overflows nor underflows, and it
/// returns exactly `(lo + hi) / 2`, computed over unbounded integers.
pub fn midpoint(lo: usize, hi: usize) -> usize {
    lo + (hi - lo) / 2
}

/// Searches the slice `v`, sorted in non-decreasing order, for `x`.
///
/// Returns `Some(i)` with `v[i] == x` if `x` occurs in `v`, and `None` if it
/// does not. If `v` is not sorted, the result is unspecified.
///
/// Proved in Lean: for every sorted `v`, the function does not panic, and
/// it returns `Some(i)` with `i < v.len()` and `v[i] == x` exactly when `x`
/// occurs in `v`, and `None` otherwise.
pub fn binary_search(v: &[u32], x: u32) -> Option<usize> {
    let mut lo = 0;
    let mut hi = v.len();
    // Loop invariant (used in the proof): every element before `lo` is
    // smaller than `x`, and every element from `hi` on is greater than `x`.
    while lo < hi {
        let mid = midpoint(lo, hi);
        let y = v[mid];
        if y == x {
            return Some(mid);
        } else if y < x {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    None
}

pub fn bubble_sort(mut v: Vec<u32>) -> Vec<u32> {
    let n = v.len();
    if n >= 1 {
        for _ in 0..n - 1 {
            for i in 0..n - 1 {
                if v[i] > v[i + 1] {
                    v.swap(i, i + 1);
                }
            }
        }
    }
    v
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn midpoint_is_exact_and_does_not_overflow() {
        assert_eq!(midpoint(0, 10), 5);
        assert_eq!(midpoint(3, 4), 3);
        assert_eq!(midpoint(7, 7), 7);
        // `(lo + hi) / 2` would overflow here.
        assert_eq!(midpoint(usize::MAX - 2, usize::MAX), usize::MAX - 1);
    }

    #[test]
    fn binary_search_agrees_with_linear_search() {
        let data = [1, 3, 3, 5, 8, 13, 13, 13, 21, 34];
        // Every prefix of `data` is sorted, including the empty one.
        for len in 0..=data.len() {
            let v = &data[..len];
            for x in 0..40 {
                match binary_search(v, x) {
                    Some(i) => assert_eq!(v[i], x),
                    None => assert!(!v.contains(&x), "missed {x} in {v:?}"),
                }
            }
        }
    }
    #[test]
    fn bubble_sort_sorts() {
        let data = vec![9, 8, 7, 6, 5, 4, 3, 2, 1];
        let sorted = [1, 2, 3, 4, 5, 6, 7, 8, 9];
        let result = bubble_sort(data);
        assert_eq!(result.len(), sorted.len(), "Length does not match.");
        for i in 0..result.len() {
            assert_eq!(sorted[i], result[i], "Item does not match: {i}");
        }
    }
}
