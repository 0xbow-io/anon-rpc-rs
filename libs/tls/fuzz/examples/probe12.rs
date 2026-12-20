use std::io::{BufRead, Read, Write};
use std::net::{TcpStream, ToSocketAddrs};
use std::sync::Arc;
use std::time::{Duration, SystemTime};

use tls_client::roots::Roots;
use tls_client::{CipherSuite, Client, Config, NamedGroup, ServerName};
use x509_verify::DateTime;

const TIMEOUT: Duration = Duration::from_secs(10);
const MAX_HOSTS: usize = 1_000;
const MAX_READS: usize = 256;
const MAX_ROOTS: usize = 1_000;
const BUNDLE: &str = "/etc/ssl/cert.pem";
const BEGIN: &str = "-----BEGIN CERTIFICATE-----";
const END: &str = "-----END CERTIFICATE-----";
const SECONDS_PER_DAY: u64 = 86_400;
const BODY: &str = r#"{"jsonrpc":"2.0","id":1,"method":"eth_chainId","params":[]}"#;
const USAGE: &str = "usage: probe12 [--p256] [--floor] < hosts";
const STREAM_GROUPS: [NamedGroup; 4] = [
    NamedGroup::X25519MlKem768,
    NamedGroup::SecP384r1MlKem1024,
    NamedGroup::X25519,
    NamedGroup::Secp384r1,
];
const P256_GROUPS: [NamedGroup; 5] = [
    NamedGroup::X25519MlKem768,
    NamedGroup::SecP384r1MlKem1024,
    NamedGroup::X25519,
    NamedGroup::Secp256r1,
    NamedGroup::Secp384r1,
];
const SHARES: [NamedGroup; 2] = [NamedGroup::X25519MlKem768, NamedGroup::X25519];
const ALPN: [&[u8]; 1] = [b"http/1.1"];

fn roots() -> Roots {
    let text = std::fs::read_to_string(BUNDLE).expect("the system bundle reads");
    let mut roots = Roots::new();
    let mut loaded = 0;
    for block in text.split(BEGIN).skip(1).take(MAX_ROOTS) {
        let Some((body, _)) = block.split_once(END) else {
            continue;
        };
        let b64: String = body.split_whitespace().collect();
        let Ok(der) = ct_base64::decode(b64.as_bytes(), ct_base64::Alphabet::Standard) else {
            continue;
        };
        if roots.add(der).is_ok() {
            loaded += 1;
        }
    }
    eprintln!("{loaded} roots from {BUNDLE}");
    roots
}

#[expect(
    clippy::disallowed_methods,
    reason = "the live probe checks certificates against the wall clock"
)]
fn now() -> DateTime {
    let secs = SystemTime::now()
        .duration_since(SystemTime::UNIX_EPOCH)
        .expect("after the epoch")
        .as_secs();
    let days = i64::try_from(secs / SECONDS_PER_DAY).expect("in range");
    let rest = secs % SECONDS_PER_DAY;
    let z = days + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z.rem_euclid(146_097);
    let yoe = (doe - doe / 1_460 + doe / 36_524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let day = doy - (153 * mp + 2) / 5 + 1;
    let month = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = yoe + era * 400 + i64::from(month <= 2);
    let field = |v: i64| u8::try_from(v).expect("in range");
    DateTime {
        year: u16::try_from(year).expect("in range"),
        month: field(month),
        day: field(day),
        hour: field(i64::try_from(rest / 3_600).expect("in range")),
        minute: field(i64::try_from(rest % 3_600 / 60).expect("in range")),
        second: field(i64::try_from(rest % 60).expect("in range")),
    }
}

fn request(host: &str) -> String {
    format!(
        "POST / HTTP/1.1\r\nHost: {host}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{BODY}",
        BODY.len()
    )
}

fn drain<P: tls_client::prf::PrfProvider>(
    client: &mut Client<'_, P, Arc<Roots>>,
    plain: &mut Vec<u8>,
) -> Result<(), String> {
    let mut chunk = [0u8; 4_096];
    // Bound: each pass drains at least one octet of plaintext.
    loop {
        let n = client.read(&mut chunk).map_err(|e| format!("read {e:?}"))?;
        if n == 0 {
            return Ok(());
        }
        plain.extend_from_slice(&chunk[..n]);
    }
}

fn feed<P: tls_client::prf::PrfProvider>(
    client: &mut Client<'_, P, Arc<Roots>>,
    data: &[u8],
    plain: &mut Vec<u8>,
) -> Result<(), String> {
    let mut at = 0;
    // Bound: each pass takes at least one octet of `data` or drains the plaintext that blocks it.
    while at < data.len() && !client.peer_closed() {
        at += client.input(&data[at..]).map_err(|e| format!("{e:?}"))?;
        drain(client, plain)?;
    }
    Ok(())
}

fn status_line<P: tls_client::prf::PrfProvider>(
    client: &mut Client<'_, P, Arc<Roots>>,
    sock: &mut TcpStream,
    buf: &mut [u8],
) -> Result<String, String> {
    let mut plain = Vec::new();
    // Bound: MAX_READS socket reads.
    for _ in 0..MAX_READS {
        if let Some(end) = plain.windows(2).position(|w| w == b"\r\n") {
            return Ok(String::from_utf8_lossy(&plain[..end]).into_owned());
        }
        if client.peer_closed() {
            return Err("closed before a status line".into());
        }
        let n = sock.read(buf).map_err(|e| e.to_string())?;
        if n == 0 {
            return Err("the server closed before a status line".into());
        }
        feed(client, &buf[..n], &mut plain)?;
    }
    Err("no status line".into())
}

fn probe<P: tls_client::prf::PrfProvider>(
    provider: &P,
    roots: &Arc<Roots>,
    groups: &[NamedGroup],
    host: &str,
) -> Result<String, String> {
    let config = Config {
        cipher_suites: &CipherSuite::ALL,
        groups,
        key_shares: &SHARES,
        alpn: &ALPN,
        verifier: Arc::clone(roots),
        time: now(),
    };
    let name = ServerName::Dns(host.as_bytes());
    let mut client =
        Client::with_tls12(provider, config, name, None).map_err(|e| format!("{e:?}"))?;
    let addr = (host, 443)
        .to_socket_addrs()
        .map_err(|e| e.to_string())?
        .next()
        .ok_or("no address")?;
    let mut sock = TcpStream::connect_timeout(&addr, TIMEOUT).map_err(|e| e.to_string())?;
    sock.set_read_timeout(Some(TIMEOUT))
        .map_err(|e| e.to_string())?;
    let mut buf = vec![0u8; 16_384];
    // Bound: MAX_READS flights.
    for _ in 0..MAX_READS {
        let out = client.output().to_vec();
        sock.write_all(&out).map_err(|e| e.to_string())?;
        client.consume_output(out.len());
        if let Some(e) = client.error() {
            return Err(format!("{e:?}"));
        }
        if client.is_connected() {
            let version = client.version().ok_or("no version")?;
            let suite = client.suite_code().ok_or("no suite")?;
            let group = client.negotiated_group().ok_or("no group")?;
            client
                .write(request(host).as_bytes())
                .map_err(|e| format!("write {e:?}"))?;
            let out = client.output().to_vec();
            sock.write_all(&out).map_err(|e| e.to_string())?;
            client.consume_output(out.len());
            let status = status_line(&mut client, &mut sock, &mut buf)?;
            client.close();
            let _ = sock.write_all(client.output());
            return Ok(format!(
                "version={version:04x} suite={suite:04x} group={group:?} status={status:?}"
            ));
        }
        let n = sock.read(&mut buf).map_err(|e| e.to_string())?;
        if n == 0 {
            return Err("the server closed".into());
        }
        let mut early = Vec::new();
        feed(&mut client, &buf[..n], &mut early)?;
    }
    Err("no handshake".into())
}

fn main() -> std::process::ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.iter().any(|a| a != "--p256" && a != "--floor") {
        eprintln!("{USAGE}");
        return std::process::ExitCode::FAILURE;
    }
    let groups: &[NamedGroup] = if args.iter().any(|a| a == "--p256") {
        &P256_GROUPS
    } else {
        &STREAM_GROUPS
    };
    let floor = args.iter().any(|a| a == "--floor");
    let roots = Arc::new(roots());
    let (mut ok, mut failed) = (0, 0);
    for line in std::io::stdin().lock().lines().take(MAX_HOSTS) {
        let line = line.expect("stdin");
        let host = line.trim();
        if host.is_empty() {
            continue;
        }
        let result = if floor {
            probe(&tls_testkit::FLOOR, &roots, groups, host)
        } else {
            probe(&tls_client_aws_lc::AwsLc, &roots, groups, host)
        };
        match result {
            Ok(r) => {
                ok += 1;
                println!("{host} ok {r}");
            }
            Err(e) => {
                failed += 1;
                println!("{host} refused {e}");
            }
        }
    }
    println!("{ok} connected, {failed} refused");
    std::process::ExitCode::SUCCESS
}
