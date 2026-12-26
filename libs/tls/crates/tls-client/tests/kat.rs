mod floor {
    use tls_client_floor::{EcdhKey, KemKey};
    type Prov = tls_client_floor::Floor;
    const P: Prov = tls_client_floor::Floor::new(no_entropy);
    const LIBRARY: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");

    fn no_entropy(_: &mut [u8]) -> bool {
        false
    }

    include!("body/kat.rs");
}
