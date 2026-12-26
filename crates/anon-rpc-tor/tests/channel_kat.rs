use anon_rpc_tor::cell::{self, CIRC_ID_LEN, CIRC_ID_LEN_VERSIONS, Command};
use anon_rpc_tor::cert::CertError;
use anon_rpc_tor::cert::CrossCertError;
use anon_rpc_tor::channel::{ChannelError, Clock, Handshake, Progress, Skew, Target};
use anon_rpc_tor::link::{LinkError, NetAddress};

fn hex(text: &str) -> Vec<u8> {
    (0..text.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&text[i..i + 2], 16).unwrap())
        .collect()
}

struct Vectors {
    now_s: u64,
    certs: Vec<(u8, Vec<u8>)>,
    tls_digest: [u8; 32],
    ed_id: [u8; 32],
    rsa_id: [u8; 20],
}

fn vectors() -> Vectors {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/vectors/channel.txt");
    let text = std::fs::read_to_string(path).unwrap();
    let mut v = Vectors {
        now_s: 0,
        certs: Vec::new(),
        tls_digest: [0; 32],
        ed_id: [0; 32],
        rsa_id: [0; 20],
    };
    for line in text.lines().filter(|l| !l.starts_with('#')) {
        let (kind, rest) = line.split_once(' ').unwrap();
        let (_, value) = rest.rsplit_once('=').unwrap();
        match kind {
            "now_s" => v.now_s = value.parse().unwrap(),
            "cert" => {
                let cert_type = rest.split(['=', ' ']).nth(1).unwrap().parse().unwrap();
                v.certs.push((cert_type, hex(value)));
            }
            "tls_digest" => v.tls_digest = hex(value).try_into().unwrap(),
            "ed_id" => v.ed_id = hex(value).try_into().unwrap(),
            "rsa_id" => v.rsa_id = hex(value).try_into().unwrap(),
            _ => panic!("unknown kind {kind}"),
        }
    }
    v
}

fn certs_body(certs: &[(u8, Vec<u8>)]) -> Vec<u8> {
    let mut body = vec![u8::try_from(certs.len()).unwrap()];
    for (cert_type, cert) in certs {
        body.push(*cert_type);
        body.extend_from_slice(&u16::try_from(cert.len()).unwrap().to_be_bytes());
        body.extend_from_slice(cert);
    }
    body
}

fn responder(certs: &[(u8, Vec<u8>)], netinfo_time_s: u32) -> Vec<u8> {
    let mut out = Vec::new();
    cell::encode_var(
        0,
        Command::Versions,
        &[0, 3, 0, 4, 0, 5],
        CIRC_ID_LEN_VERSIONS,
        &mut out,
    );
    cell::encode_var(0, Command::Vpadding, &[0; 7], CIRC_ID_LEN, &mut out);
    cell::encode_var(0, Command::Certs, &certs_body(certs), CIRC_ID_LEN, &mut out);
    let mut challenge = vec![0x42; 32];
    challenge.extend_from_slice(&[0, 1, 0, 3]);
    cell::encode_var(0, Command::AuthChallenge, &challenge, CIRC_ID_LEN, &mut out);
    let mut netinfo = netinfo_time_s.to_be_bytes().to_vec();
    netinfo.extend_from_slice(&[4, 4, 127, 0, 0, 1, 1, 4, 4, 192, 0, 2, 1]);
    cell::encode_fixed(0, Command::Netinfo, &netinfo, &mut out);
    out
}

struct Run<'a> {
    certs: &'a [(u8, Vec<u8>)],
    target: Target,
    tls_digest: [u8; 32],
    now_s: u64,
    netinfo_time_s: u32,
}

fn run(case: &Run<'_>) -> Result<(anon_rpc_tor::channel::Opened, Vec<u8>), ChannelError> {
    let start = Clock {
        monotonic_ms: 1_000,
        wall_ms: case.now_s * 1_000,
    };
    let mut out = Vec::new();
    let handshake = Handshake::start(case.target, start, &mut out);
    let versions_len = out.len();
    let mut input = responder(case.certs, case.netinfo_time_s);
    let split = input.len() / 2;
    let mut second = input.split_off(split);
    let now = Clock {
        monotonic_ms: 1_500,
        wall_ms: case.now_s * 1_000 + 500,
    };
    let Progress::Pending(handshake) =
        handshake.consume(&mut input, &case.tls_digest, now, &mut out)?
    else {
        panic!("opened on half the responder's cells");
    };
    input.append(&mut second);
    match handshake.consume(&mut input, &case.tls_digest, now, &mut out)? {
        Progress::Open(opened) => {
            assert_eq!(input.len(), 0);
            Ok((opened, out.split_off(versions_len)))
        }
        Progress::Pending(_) => panic!("pending after every responder cell"),
    }
}

fn good(v: &Vectors) -> Run<'_> {
    Run {
        certs: &v.certs,
        target: Target {
            ed_id: Some(v.ed_id),
            rsa_id: Some(v.rsa_id),
            address: NetAddress::V4([192, 0, 2, 1]),
        },
        tls_digest: v.tls_digest,
        now_s: v.now_s,
        netinfo_time_s: u32::try_from(v.now_s).unwrap(),
    }
}

#[test]
fn opens_with_arti_certificates() {
    let v = vectors();
    let (opened, sent) = run(&good(&v)).unwrap();
    assert_eq!(opened.version, 5);
    assert_eq!(opened.ids.ed_id, v.ed_id);
    assert_eq!(opened.ids.rsa_id, v.rsa_id);
    assert_eq!(opened.skew, Skew::None);
    let (netinfo, used) = cell::decode(&sent, CIRC_ID_LEN).unwrap().unwrap();
    assert_eq!(used, sent.len());
    assert_eq!(netinfo.command, Command::Netinfo);
    assert_eq!(&netinfo.body[..11], &[0, 0, 0, 0, 4, 4, 192, 0, 2, 1, 0]);
}

#[test]
fn refuses_what_arti_refuses() {
    let v = vectors();
    for omit in 0..v.certs.len() {
        let mut certs = v.certs.clone();
        let (cert_type, _) = certs.remove(omit);
        let error = run(&Run {
            certs: &certs,
            ..good(&v)
        })
        .unwrap_err();
        assert_eq!(error, ChannelError::Link(LinkError::MissingCert(cert_type)));
    }
    let mut wrong_ed = good(&v);
    wrong_ed.target.ed_id = Some([0x10; 32]);
    assert_eq!(run(&wrong_ed).unwrap_err(), ChannelError::IdentityMismatch);
    let mut wrong_rsa = good(&v);
    wrong_rsa.target.rsa_id = Some([0x99; 20]);
    assert_eq!(run(&wrong_rsa).unwrap_err(), ChannelError::IdentityMismatch);
    let wrong_tls = Run {
        tls_digest: [0; 32],
        ..good(&v)
    };
    assert_eq!(run(&wrong_tls).unwrap_err(), ChannelError::TlsCertMismatch);
    for (cert_type, expected) in [
        (5, ChannelError::Cert(CertError::BadSignature)),
        (7, ChannelError::CrossCert(CrossCertError::BadSignature)),
    ] {
        let mut certs = v.certs.clone();
        let cert = &mut certs.iter_mut().find(|(t, _)| *t == cert_type).unwrap().1;
        *cert.last_mut().unwrap() ^= 0x10;
        assert_eq!(
            run(&Run {
                certs: &certs,
                ..good(&v)
            })
            .unwrap_err(),
            expected
        );
    }
}

#[test]
fn expired_certificates_report_a_fast_clock() {
    let v = vectors();
    let year_s = 365 * 24 * 3600;
    let late = Run {
        now_s: v.now_s + year_s,
        netinfo_time_s: u32::try_from(v.now_s).unwrap(),
        ..good(&v)
    };
    match run(&late).unwrap_err() {
        ChannelError::CertsExpired {
            skew: Skew::Fast { by_ms },
        } => assert!(by_ms >= year_s * 1_000),
        other => panic!("{other:?}"),
    }
    let honest = Run {
        now_s: v.now_s + year_s,
        netinfo_time_s: u32::try_from(v.now_s + year_s).unwrap(),
        ..good(&v)
    };
    assert_eq!(
        run(&honest).unwrap_err(),
        ChannelError::Cert(CertError::Expired)
    );
}
