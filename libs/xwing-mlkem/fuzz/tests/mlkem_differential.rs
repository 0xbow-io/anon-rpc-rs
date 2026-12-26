use ml_kem::keccak;
use shake::{ExtendableOutput, Update, XofReader};

#[test]
fn split_absorb_and_squeeze_match_rustcrypto() {
    let data: [u8; 600] = core::array::from_fn(|i| u8::try_from(i * 7 % 251).unwrap());
    let mut whole = [0u8; 500];
    let mut reference = shake::Shake256::default();
    reference.update(&data);
    reference.finalize_xof().read(&mut whole);
    for split in [0, 1, 7, 8, 135, 136, 137, 299, 600] {
        let mut absorber = keccak::Shake256::new();
        absorber.update(&data[..split]);
        absorber.update(&data[split..]);
        let mut reader = absorber.finalize();
        let mut out = [0u8; 500];
        let (head, tail) = out.split_at_mut(split.min(500) / 3);
        reader.squeeze(head);
        reader.squeeze(tail);
        assert_eq!(out, whole, "split {split}");
    }
}
