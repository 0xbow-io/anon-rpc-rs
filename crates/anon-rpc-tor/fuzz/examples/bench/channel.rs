use std::io;
use std::pin::Pin;
use std::task::{Context, Poll};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use anon_rpc_tor::cell::{self, CIRC_ID_LEN, CIRC_ID_LEN_VERSIONS, Command};
use anon_rpc_tor::cert::CROSS_CERT_PREFIX;
use anon_rpc_tor::channel::{Clock, Handshake, Progress, Target};
use anon_rpc_tor::link::NetAddress;
use ed25519::SigningKey;
use futures::io::{AsyncRead, AsyncWrite};
use rsa::pkcs1::{DecodeRsaPrivateKey, EncodeRsaPublicKey};
use rsa::{Pkcs1v15Sign, RsaPrivateKey};
use tor_linkspec::OwnedChanTargetBuilder;
use tor_proto::memquota::{ChannelAccount, SpecificAccount};
use tor_rtcompat::{
    CoarseInstant, CoarseTimeProvider, RealCoarseTimeProvider, SleepProvider, StreamOps,
};

use crate::meter::{Meter, keep};
use crate::vectors::{certs_body, hex};

const NOW_S: u32 = 1_766_000_000;
const HOURS: u32 = NOW_S / 3_600 + 24 * 30;
const RSA_ENCRYPTION: &[u8] = &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x01];

fn der(tag: u8, contents: &[u8]) -> Vec<u8> {
    let mut out = vec![tag];
    let len = u16::try_from(contents.len()).expect("a short DER value");
    match u8::try_from(len) {
        Ok(short) if short < 0x80 => out.push(short),
        Ok(long) => out.extend_from_slice(&[0x81, long]),
        Err(_) => {
            out.push(0x82);
            out.extend_from_slice(&len.to_be_bytes());
        }
    }
    out.extend_from_slice(contents);
    out
}

fn x509(rsa_public_der: &[u8]) -> Vec<u8> {
    let algorithm = der(0x30, &[der(0x06, RSA_ENCRYPTION), der(0x05, &[])].concat());
    let bits = [&[0u8][..], rsa_public_der].concat();
    let spki = der(0x30, &[algorithm.clone(), der(0x03, &bits)].concat());
    let cn = der(
        0x30,
        &[der(0x06, &[0x55, 0x04, 0x03]), der(0x0c, b"www.bench.net")].concat(),
    );
    let name = der(0x30, &der(0x31, &cn));
    let validity = der(
        0x30,
        &[der(0x17, b"200101000000Z"), der(0x17, b"400101000000Z")].concat(),
    );
    let tbs = [
        der(0xa0, &der(0x02, &[2])),
        der(0x02, &[1]),
        algorithm.clone(),
        name.clone(),
        validity,
        name,
        spki,
    ];
    der(
        0x30,
        &[der(0x30, &tbs.concat()), algorithm, der(0x03, &[0, 0])].concat(),
    )
}

fn ed_cert(
    cert_type: u8,
    key_type: u8,
    certified: &[u8; 32],
    signer: &SigningKey,
    include: bool,
) -> Vec<u8> {
    let mut cert = vec![1, cert_type];
    cert.extend_from_slice(&HOURS.to_be_bytes());
    cert.push(key_type);
    cert.extend_from_slice(certified);
    if include {
        cert.extend_from_slice(&[1, 0, 32, 4, 0]);
        cert.extend_from_slice(signer.public_key());
    } else {
        cert.push(0);
    }
    let signature = signer.sign(&cert).expect("signs");
    cert.extend_from_slice(&signature);
    cert
}

pub struct Relay {
    certs: Vec<(u8, Vec<u8>)>,
    tls_cert: Vec<u8>,
    tls_digest: [u8; 32],
    ed_id: [u8; 32],
    rsa_id: [u8; 20],
}

fn sha256(parts: &[&[u8]]) -> [u8; 32] {
    let mut hash = sha2_hmac::Sha256::new();
    for part in parts {
        hash.update(part);
    }
    hash.finalize()
}

fn relay(bits: &str) -> Relay {
    let path = format!(
        "{}/../../anon-rpc-tor-sim/fixtures/rsa-keys.txt",
        env!("CARGO_MANIFEST_DIR")
    );
    let text = std::fs::read_to_string(path).expect("fixture");
    let line = text.lines().find(|l| l.contains(bits)).expect("a key");
    let private = RsaPrivateKey::from_pkcs1_der(&hex(line.rsplit_once("der=").expect("der").1))
        .expect("pkcs1");
    let public_der = private
        .to_public_key()
        .to_pkcs1_der()
        .expect("encodes")
        .into_vec();
    let ed = SigningKey::from_seed(&[0x11; 32]);
    let signing = SigningKey::from_seed(&[0x22; 32]);
    let tls_cert = x509(&public_der);
    let tls_digest = sha256(&[&tls_cert]);
    let mut cross = ed.public_key().to_vec();
    cross.extend_from_slice(&HOURS.to_be_bytes());
    let signature = private
        .sign(
            Pkcs1v15Sign::new_unprefixed(),
            &sha256(&[CROSS_CERT_PREFIX, &cross]),
        )
        .expect("signs");
    cross.push(u8::try_from(signature.len()).expect("a 1024-bit signature"));
    cross.extend_from_slice(&signature);
    let certs = vec![
        (2, x509(&public_der)),
        (4, ed_cert(4, 1, signing.public_key(), &ed, true)),
        (5, ed_cert(5, 3, &tls_digest, &signing, false)),
        (7, cross),
    ];
    Relay {
        certs,
        tls_cert,
        tls_digest,
        ed_id: *ed.public_key(),
        rsa_id: sha1::sha1(&public_der),
    }
}

fn responder(relay: &Relay) -> Vec<u8> {
    let mut out = Vec::new();
    cell::encode_var(
        0,
        Command::Versions,
        &[0, 3, 0, 4, 0, 5],
        CIRC_ID_LEN_VERSIONS,
        &mut out,
    );
    cell::encode_var(
        0,
        Command::Certs,
        &certs_body(&relay.certs),
        CIRC_ID_LEN,
        &mut out,
    );
    let mut challenge = vec![0x42; 32];
    challenge.extend_from_slice(&[0, 1, 0, 3]);
    cell::encode_var(0, Command::AuthChallenge, &challenge, CIRC_ID_LEN, &mut out);
    let mut netinfo = NOW_S.to_be_bytes().to_vec();
    netinfo.extend_from_slice(&[4, 4, 127, 0, 0, 1, 1, 4, 4, 192, 0, 2, 1]);
    cell::encode_fixed(0, Command::Netinfo, &netinfo, &mut out);
    out
}

struct Fake {
    input: Vec<u8>,
    at: usize,
    output: Vec<u8>,
}

impl AsyncRead for Fake {
    fn poll_read(
        mut self: Pin<&mut Self>,
        _: &mut Context<'_>,
        buf: &mut [u8],
    ) -> Poll<io::Result<usize>> {
        let rest = &self.input[self.at..];
        let n = rest.len().min(buf.len());
        buf[..n].copy_from_slice(&rest[..n]);
        self.at += n;
        Poll::Ready(Ok(n))
    }
}

impl AsyncWrite for Fake {
    fn poll_write(
        mut self: Pin<&mut Self>,
        _: &mut Context<'_>,
        buf: &[u8],
    ) -> Poll<io::Result<usize>> {
        self.output.extend_from_slice(buf);
        Poll::Ready(Ok(buf.len()))
    }
    fn poll_flush(self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<io::Result<()>> {
        Poll::Ready(Ok(()))
    }
    fn poll_close(self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<io::Result<()>> {
        Poll::Ready(Ok(()))
    }
}

impl StreamOps for Fake {}

#[derive(Clone)]
struct Clocks(RealCoarseTimeProvider);

impl SleepProvider for Clocks {
    type SleepFuture = std::future::Pending<()>;
    fn sleep(&self, _: Duration) -> Self::SleepFuture {
        std::future::pending()
    }
    #[expect(
        clippy::disallowed_methods,
        reason = "Arti's channel reads the monotonic clock"
    )]
    fn now(&self) -> Instant {
        Instant::now()
    }
    fn wallclock(&self) -> SystemTime {
        UNIX_EPOCH + Duration::from_secs(u64::from(NOW_S))
    }
}

impl CoarseTimeProvider for Clocks {
    fn now_coarse(&self) -> CoarseInstant {
        self.0.now_coarse()
    }
}

pub fn run(meter: &Meter) {
    let relay = relay("bits=1024");
    let input = responder(&relay);
    let target = Target {
        ed_id: Some(relay.ed_id),
        rsa_id: Some(relay.rsa_id),
        address: NetAddress::V4([192, 0, 2, 1]),
    };
    let arti_target = OwnedChanTargetBuilder::default()
        .ed_identity(relay.ed_id.into())
        .rsa_identity(relay.rsa_id.into())
        .addrs(vec!["192.0.2.1:443".parse().expect("addr")])
        .build()
        .expect("target");
    let clocks = Clocks(RealCoarseTimeProvider::new());
    let start = Clock {
        monotonic_ms: 1_000,
        wall_ms: u64::from(NOW_S) * 1_000,
    };
    let now = Clock {
        monotonic_ms: 1_100,
        wall_ms: u64::from(NOW_S) * 1_000 + 100,
    };
    let mut work = Vec::new();
    let mut out = Vec::new();
    meter.compare(
        "channel handshake VERSIONS..NETINFO",
        1,
        &mut [
            ("ours", &mut || {
                out.clear();
                work.clear();
                work.extend_from_slice(&input);
                let handshake = Handshake::start(target, start, &mut out);
                let progress = handshake
                    .consume(&mut work, &relay.tls_digest, now, &mut out)
                    .expect("valid");
                assert!(matches!(progress, Progress::Open(_)));
            }),
            ("arti", &mut || {
                let fake = Fake {
                    input: input.clone(),
                    at: 0,
                    output: Vec::new(),
                };
                let launched = tor_proto::ClientChannelBuilder::new().launch(
                    fake,
                    clocks.clone(),
                    ChannelAccount::new_noop(),
                );
                let unverified = futures::executor::block_on(
                    launched.connect(|| UNIX_EPOCH + Duration::from_secs(u64::from(NOW_S))),
                )
                .expect("read");
                let when = Some(UNIX_EPOCH + Duration::from_secs(u64::from(NOW_S)));
                keep(
                    unverified
                        .verify(&arti_target, &relay.tls_cert, when)
                        .expect("valid"),
                );
            }),
        ],
    );
}
