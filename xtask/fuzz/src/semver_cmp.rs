use std::cmp::Ordering;

use crate::semver_reader::Version;

pub fn check(left: &str, right: &str) -> Result<bool, String> {
    let theirs = (
        semver::Version::parse(left).ok(),
        semver::Version::parse(right).ok(),
    );
    let ours = (Version::parse(left), Version::parse(right));
    for (text, theirs, ours) in [(left, &theirs.0, &ours.0), (right, &theirs.1, &ours.1)] {
        match (theirs, ours) {
            (None, None) => {}
            (Some(theirs), Some(ours)) => {
                if theirs.to_string() != ours.to_string() {
                    return Err(format!("{text:?} displays as {theirs} and {ours}"));
                }
            }
            (theirs, _) => {
                return Err(format!(
                    "{text:?}: semver {} it, ours {}",
                    if theirs.is_some() {
                        "accepts"
                    } else {
                        "refuses"
                    },
                    if theirs.is_some() {
                        "refuses"
                    } else {
                        "accepts"
                    },
                ));
            }
        }
    }
    let (Some(theirs_left), Some(theirs_right)) = theirs else {
        return Ok(false);
    };
    let (Some(ours_left), Some(ours_right)) = ours else {
        return Ok(false);
    };
    let theirs_order: Ordering = theirs_left.cmp(&theirs_right);
    let ours_order = ours_left.cmp(&ours_right);
    if theirs_order != ours_order || (theirs_left == theirs_right) != (ours_left == ours_right) {
        return Err(format!(
            "{left:?} and {right:?} order {theirs_order:?} in semver, {ours_order:?} in ours"
        ));
    }
    Ok(true)
}
