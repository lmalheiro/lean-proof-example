//! A tiny library whose functions are formally verified in Lean 4.
//!
//! Charon translates this crate to LLBC, and Aeneas translates the LLBC to a
//! Lean model (`proofs/LeanProofExampl/Code/Funs.lean`). The specifications
//! are in `proofs/LeanProofExampl/Specs.lean`, the proofs in `Proofs.lean`.
//!
//! In the Lean model, every arithmetic overflow, out-of-bounds index and
//! panic becomes an explicit failure, so each specification also proves
//! that the function cannot panic.

use std::path::Path;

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

pub enum SortFileError {
    FileOpen,
    ParseError,
}

pub fn open_and_sort(filename: &Path) -> Result<Vec<u32>, SortFileError> {
    let content = std::fs::read_to_string(filename).map_err(|_| SortFileError::FileOpen)?;
    // A loop rather than `.map(..).collect()`: the Lean library of Aeneas
    // does not model the `map` and `collect` methods of iterators yet.
    let mut v = Vec::new();
    for s in content.split_whitespace() {
        v.push(s.parse::<u32>().map_err(|_| SortFileError::ParseError)?);
    }
    Ok(bubble_sort(v))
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

    /// Writes `content` to a temporary file and runs `open_and_sort` on it.
    /// Tests run in parallel, so each one must pass its own `name`.
    fn open_and_sort_str(name: &str, content: &str) -> Result<Vec<u32>, SortFileError> {
        let path = std::env::temp_dir().join(format!(
            "lean-proof-exampl-{}-{name}.txt",
            std::process::id()
        ));
        std::fs::write(&path, content).unwrap();
        let result = open_and_sort(&path);
        std::fs::remove_file(&path).unwrap();
        result
    }

    /// Checks that `open_and_sort` returns `expected` for a file with `content`.
    fn assert_sorts_to(name: &str, content: &str, expected: &[u32]) {
        match open_and_sort_str(name, content) {
            Ok(v) => assert_eq!(v, expected, "content: {content:?}"),
            Err(SortFileError::ParseError) => {
                panic!("content: {content:?}: unexpected parse error")
            }
            Err(SortFileError::FileOpen) => panic!("content: {content:?}"),
        }
    }

    #[test]
    fn open_and_sort_sorts_the_numbers_in_a_file() {
        assert_sorts_to("sorts", "5 3 9 1 3", &[1, 3, 3, 5, 9]);
        assert_sorts_to("sorts", "42", &[42]);
        assert_sorts_to("sorts", "4294967295 0", &[0, u32::MAX]);
    }

    #[test]
    fn open_and_sort_accepts_any_whitespace_between_numbers() {
        // A trailing newline, blank lines, runs of spaces, tabs and CRLF line
        // endings are all common in text files.
        for content in [
            "5 3 9 1\n",
            "5  3\n\n9\t1",
            "5\r\n3\r\n9\r\n1\r\n",
            " 5 3 9 1",
        ] {
            assert_sorts_to("whitespace", content, &[1, 3, 5, 9]);
        }
        // A file with no numbers sorts to an empty vector.
        for content in ["", "\n", "  \n\t"] {
            assert_sorts_to("whitespace", content, &[]);
        }
    }

    #[test]
    fn open_and_sort_reports_what_is_not_a_u32() {
        // The last one is `u32::MAX + 1`.
        for content in ["1 two 3", "1 -2 3", "1 2.5", "4294967296 1"] {
            match open_and_sort_str("parse", content) {
                Err(SortFileError::ParseError) => {}
                Ok(v) => panic!("content: {content:?}: expected a parse error, got {v:?}"),
                Err(SortFileError::FileOpen) => panic!("content: {content:?}: cannot open"),
            }
        }
    }

    #[test]
    fn open_and_sort_reports_a_missing_file() {
        let path = std::env::temp_dir().join(format!(
            "lean-proof-exampl-{}-missing.txt",
            std::process::id()
        ));
        match open_and_sort(&path) {
            Err(SortFileError::FileOpen) => {}
            Ok(v) => panic!("expected an error, got {v:?}"),
            Err(SortFileError::ParseError) => panic!("unexpected parse error"),
        }
    }
}
