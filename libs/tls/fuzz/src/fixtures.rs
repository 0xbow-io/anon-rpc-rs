#[expect(
    clippy::disallowed_types,
    reason = "the fuzz targets build each fixture once per process"
)]
use std::sync::{Arc, OnceLock};

use rustls::client::Resumption;
use rustls::crypto::aws_lc_rs::sign::any_supported_type;
use rustls::pki_types::{CertificateDer, PrivateKeyDer, PrivatePkcs8KeyDer, ServerName, UnixTime};
use rustls::sign::SigningKey;
use rustls::time_provider::TimeProvider;
use rustls::{ClientConfig, RootCertStore, SignatureScheme};
use tls_client::{CipherSuite, NamedGroup};
use tls_testkit::{Chain, KeyKind, NOW, SERVER_NAME};
use x509_verify::DateTime;

pub const GROUPS: [NamedGroup; 6] = [
    NamedGroup::SecP384r1MlKem1024,
    NamedGroup::X25519MlKem768,
    NamedGroup::Secp384r1,
    NamedGroup::X25519,
    NamedGroup::Secp256r1,
    NamedGroup::SecP256r1MlKem768,
];

pub const ALPN: [&[u8]; 2] = [b"h2", b"http/1.1"];

pub struct Fixture {
    pub chain: Chain,
    pub key: Arc<dyn SigningKey>,
    pub scheme: SignatureScheme,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Clock {
    Now,
    Expired,
    Early,
}

const CLOCKS: [Clock; 3] = [Clock::Now, Clock::Expired, Clock::Early];

const fn midnight(year: u16, month: u8, day: u8) -> DateTime {
    DateTime {
        year,
        month,
        day,
        hour: 0,
        minute: 0,
        second: 0,
    }
}

impl Clock {
    pub const fn time(self) -> DateTime {
        match self {
            Self::Now => NOW,
            Self::Expired => midnight(2050, 1, 1),
            Self::Early => midnight(2024, 6, 1),
        }
    }

    fn index(self) -> usize {
        self as usize
    }
}

#[derive(Debug)]
struct Fixed(DateTime);

impl TimeProvider for Fixed {
    fn current_time(&self) -> Option<UnixTime> {
        let t = &self.0;
        let (year, month) = if t.month <= 2 {
            (i64::from(t.year) - 1, i64::from(t.month) + 9)
        } else {
            (i64::from(t.year), i64::from(t.month) - 3)
        };
        let era = year.div_euclid(400);
        let year_of_era = year - era * 400;
        let day_of_year = (153 * month + 2) / 5 + i64::from(t.day) - 1;
        let day_of_era = year_of_era * 365 + year_of_era / 4 - year_of_era / 100 + day_of_year;
        let days = era * 146_097 + day_of_era - 719_468;
        let seconds = days * 86_400
            + i64::from(t.hour) * 3_600
            + i64::from(t.minute) * 60
            + i64::from(t.second);
        let seconds = u64::try_from(seconds).ok()?;
        Some(UnixTime::since_unix_epoch(std::time::Duration::from_secs(
            seconds,
        )))
    }
}

pub const KINDS: usize = 5;
pub const WRONG_NAME: usize = 5;
pub const UNTRUSTED: usize = 6;

fn fixture(kind: KeyKind, dns: &str) -> Fixture {
    let chain = Chain::generate(kind, kind, dns);
    let der = PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(chain.leaf_key.pkcs8.clone()));
    let key = any_supported_type(&der).expect("rustls signs with the generated key");
    let scheme = match kind {
        KeyKind::Ed25519 => SignatureScheme::ED25519,
        KeyKind::EcdsaP256 => SignatureScheme::ECDSA_NISTP256_SHA256,
        KeyKind::EcdsaP384 => SignatureScheme::ECDSA_NISTP384_SHA384,
        KeyKind::Rsa2048 => SignatureScheme::RSA_PSS_SHA256,
        KeyKind::MlDsa44 => SignatureScheme::ML_DSA_44,
        KeyKind::MlDsa65 => SignatureScheme::ML_DSA_65,
        KeyKind::MlDsa87 => SignatureScheme::ML_DSA_87,
    };
    Fixture { chain, key, scheme }
}

pub fn fixtures() -> &'static [Fixture] {
    #[expect(
        clippy::disallowed_types,
        reason = "the fuzz targets build each fixture once per process"
    )]
    static F: OnceLock<Vec<Fixture>> = OnceLock::new();
    F.get_or_init(|| {
        vec![
            fixture(KeyKind::Ed25519, SERVER_NAME),
            fixture(KeyKind::EcdsaP256, SERVER_NAME),
            fixture(KeyKind::EcdsaP384, SERVER_NAME),
            fixture(KeyKind::Rsa2048, SERVER_NAME),
            fixture(KeyKind::MlDsa65, SERVER_NAME),
            fixture(KeyKind::EcdsaP256, "other.tls-testkit.example"),
            fixture(KeyKind::EcdsaP256, SERVER_NAME),
        ]
    })
}

pub fn rustls_config(i: usize, clock: Clock) -> Arc<ClientConfig> {
    #[expect(
        clippy::disallowed_types,
        reason = "the fuzz targets build each fixture once per process"
    )]
    static C: OnceLock<Vec<Arc<ClientConfig>>> = OnceLock::new();
    let all = C.get_or_init(|| {
        fixtures()
            .iter()
            .flat_map(|f| CLOCKS.map(|clock| (f, clock)))
            .map(|(f, clock)| {
                let mut roots = RootCertStore::empty();
                roots
                    .add(CertificateDer::from(f.chain.root.clone()))
                    .expect("the root is a trust anchor");
                let provider = tls_testkit::rustls_provider(&GROUPS, &CipherSuite::ALL);
                let time = Arc::new(Fixed(clock.time()));
                let mut c = ClientConfig::builder_with_details(Arc::new(provider), time)
                    .with_protocol_versions(&[&rustls::version::TLS13])
                    .expect("TLS 1.3")
                    .with_root_certificates(roots)
                    .with_no_client_auth();
                c.alpn_protocols = ALPN.iter().map(|p| p.to_vec()).collect();
                c.resumption = Resumption::disabled();
                Arc::new(c)
            })
            .collect()
    });
    all[i * CLOCKS.len() + clock.index()].clone()
}

pub fn server_name() -> ServerName<'static> {
    ServerName::try_from(SERVER_NAME).expect("a DNS name")
}
