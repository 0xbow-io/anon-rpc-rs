crate::mlkem::parameter_set!("ML-KEM-1024", 4);

const _: () = assert!(ENCAPSULATION_KEY_LEN == 1568);
const _: () = assert!(DECAPSULATION_KEY_LEN == 3168);
const _: () = assert!(CIPHERTEXT_LEN == 1568);
