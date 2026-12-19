#[path = "../../ml-kem/tests/common/mod.rs"]
mod common;
mod xwing_draft;

use xwing_mlkem::xwing::FirstPartyX25519;

#[test]
fn draft_vectors() {
    xwing_draft::check::<FirstPartyX25519>();
}
