use crate::{STATUS_NAMES, status_name};

#[test]
fn statuses_carry_napi_rs_names() {
    let expected = [
        (0, "Ok"),
        (1, "InvalidArg"),
        (9, "GenericFailure"),
        (10, "PendingException"),
        (23, "CannotRunJs"),
        (24, "Unknown"),
        (-1, "Unknown"),
    ];
    for (status, name) in expected {
        assert_eq!(status_name(status), name, "status {status}");
    }
    assert_eq!(STATUS_NAMES.len(), 24);
}
