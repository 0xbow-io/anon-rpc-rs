use std::io::{BufRead, Read, Write};
use std::net::{SocketAddr, TcpStream};
use std::time::Duration;

use tls_client::{LinkClient, LinkConfig, LinkVerifier};

const TIMEOUT: Duration = Duration::from_secs(10);
const MAX_RELAYS: usize = 1_000;
const MAX_READS: usize = 64;
const LETTERS: &[u8] = b"abcdefghijklmnopqrstuvwxyz0123456789";
const TLDS: [&str; 3] = ["com", "net", "org"];

fn random_hostname() -> String {
    let mut r = [0u8; 32];
    assert!(tls_testkit::entropy(&mut r), "entropy");
    let len = 8 + usize::from(r[0]) % 13;
    let label: String = r[1..=len]
        .iter()
        .map(|b| char::from(LETTERS[usize::from(*b) % LETTERS.len()]))
        .collect();
    format!("www.{label}.{}", TLDS[usize::from(r[31]) % TLDS.len()])
}

fn handshake(addr: SocketAddr) -> Result<String, String> {
    let provider = tls_testkit::FLOOR;
    let host = random_hostname();
    let config = LinkConfig {
        verifier: LinkVerifier::new(),
        time: tls_testkit::NOW,
    };
    let mut client =
        LinkClient::new(&provider, config, host.as_bytes()).map_err(|e| format!("{e:?}"))?;
    let mut sock = TcpStream::connect_timeout(&addr, TIMEOUT).map_err(|e| e.to_string())?;
    sock.set_read_timeout(Some(TIMEOUT))
        .map_err(|e| e.to_string())?;
    let mut buf = vec![0u8; 16_384];
    for _ in 0..MAX_READS {
        let out = client.output().to_vec();
        sock.write_all(&out).map_err(|e| e.to_string())?;
        client.consume_output(out.len());
        if client.is_connected() {
            let leaf = client.verifier().leaf_sha256().ok_or("no leaf")?;
            let version = client.version().ok_or("no version")?;
            let suite = client.cipher_suite().ok_or("no suite")?;
            let group = client.negotiated_group().ok_or("no group")?;
            client.close();
            let _ = sock.write_all(client.output());
            return Ok(format!(
                "version={version:04x} suite={suite:04x} group={group:?} leaf={}",
                ct_hex::encode(&leaf[..8], ct_hex::Case::Lower)
            ));
        }
        let n = sock.read(&mut buf).map_err(|e| e.to_string())?;
        if n == 0 {
            return Err("the relay closed".into());
        }
        let mut at = 0;
        while at < n {
            at += client.input(&buf[at..n]).map_err(|e| format!("{e:?}"))?;
        }
    }
    Err("no handshake".into())
}

fn main() -> std::process::ExitCode {
    let mut ok = 0;
    let mut failed = 0;
    for line in std::io::stdin().lock().lines().take(MAX_RELAYS) {
        let line = line.expect("stdin");
        let Some((name, addr)) = line.split_once(' ') else {
            continue;
        };
        let Ok(addr) = addr.parse::<SocketAddr>() else {
            continue;
        };
        match handshake(addr) {
            Ok(r) => {
                ok += 1;
                println!("{name} {addr} ok {r}");
            }
            Err(e) => {
                failed += 1;
                println!("{name} {addr} failed {e}");
            }
        }
    }
    println!("{ok} handshakes, {failed} failures");
    std::process::ExitCode::SUCCESS
}
