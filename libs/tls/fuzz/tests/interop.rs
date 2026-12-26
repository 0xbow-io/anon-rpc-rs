mod aws_lc {
    type Prov = tls_client_aws_lc::AwsLc;
    const PROVIDER: Prov = tls_client_aws_lc::AwsLc;
    include!("body/interop.rs");
}

mod floor {
    type Prov = tls_client_floor::Floor;
    const PROVIDER: Prov = tls_testkit::FLOOR;
    include!("body/interop.rs");
}
