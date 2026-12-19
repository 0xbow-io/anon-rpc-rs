use crate::bootstrap::Summary;

pub(crate) const NOT_LANDED: &str =
    "this build verifies the directory but carries no Tor client state machine yet";

pub(crate) fn hand_over(summary: &Summary) -> Result<(), &'static str> {
    assert!(summary.relays > 0, "a verified consensus lists relays");
    Err(NOT_LANDED)
}
