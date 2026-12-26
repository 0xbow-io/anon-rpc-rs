crate::mlkem::parameter_set!("ML-KEM-768", 3);

const _: () = assert!(ENCAPSULATION_KEY_LEN == 1184);
const _: () = assert!(DECAPSULATION_KEY_LEN == 2400);
const _: () = assert!(CIPHERTEXT_LEN == 1088);
