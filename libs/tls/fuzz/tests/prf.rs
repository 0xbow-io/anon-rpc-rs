use tls_client::prf::{self, MAX_LABEL, MAX_PRF_OUTPUT, MAX_SEED, PrfProvider};
use tls_client::suite::HashAlg;
use tls_client_aws_lc::AwsLc;

const CASES: usize = 2_000;
const MAX_SECRET: usize = 300;

fn random(out: &mut [u8]) {
    assert!(tls_testkit::entropy(out), "entropy");
}

#[test]
fn aws_lc_prf_matches_the_generic_prf() {
    let mut r = [0u8; 4];
    let mut secret = [0u8; MAX_SECRET];
    let mut label = [0u8; MAX_LABEL];
    let mut seed = [0u8; MAX_SEED];
    for case in 0..CASES {
        random(&mut r);
        let alg = if case % 2 == 0 {
            HashAlg::Sha256
        } else {
            HashAlg::Sha384
        };
        let secret_len = 1 + usize::from(u16::from_le_bytes([r[0], r[1]])) % MAX_SECRET;
        let label_len = usize::from(r[2]) % (MAX_LABEL + 1);
        let seed_len = usize::from(r[3]) % (MAX_SEED + 1);
        let out_len = 1 + case % MAX_PRF_OUTPUT;
        random(&mut secret[..secret_len]);
        random(&mut label[..label_len]);
        random(&mut seed[..seed_len]);
        let args = (
            &secret[..secret_len],
            &label[..label_len],
            &seed[..seed_len],
        );
        let mut native = [0u8; MAX_PRF_OUTPUT];
        let mut generic = [0u8; MAX_PRF_OUTPUT];
        let mut floor = [0u8; MAX_PRF_OUTPUT];
        AwsLc
            .prf(alg, args.0, args.1, args.2, &mut native[..out_len])
            .expect("in bounds");
        prf::prf(&AwsLc, alg, args.0, args.1, args.2, &mut generic[..out_len]).expect("in bounds");
        tls_testkit::FLOOR
            .prf(alg, args.0, args.1, args.2, &mut floor[..out_len])
            .expect("in bounds");
        assert_eq!(native, generic, "case {case}");
        assert_eq!(native, floor, "case {case}");
    }
}
