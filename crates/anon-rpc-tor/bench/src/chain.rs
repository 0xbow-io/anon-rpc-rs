use std::hint::black_box;
use std::time::Instant;

use anon_rpc_tor::client::{VerifiedDirectory, decode_dir_response};
use anon_rpc_tor::dir::{AUTHORITIES, Consensus};

use crate::peak;

pub const ROUNDS: usize = 11;
#[cfg(not(target_arch = "wasm32"))]
const HEAD: &[u8] =
    b"HTTP/1.0 200 OK\r\nContent-Type: text/plain\r\nContent-Encoding: x-zstd\r\n\r\n";

pub struct Responses {
    pub name: String,
    pub consensus: Vec<u8>,
    pub certs: Vec<u8>,
    pub microdescs: Vec<Vec<u8>>,
}

impl Responses {
    pub fn valid_after_s(&self) -> u64 {
        let text = decode_dir_response(&self.consensus).expect("the consensus decodes");
        let text = core::str::from_utf8(&text).expect("the consensus is UTF-8");
        let consensus = Consensus::parse(text).expect("the consensus parses");
        u64::try_from(consensus.valid_after_s).expect("a time after 1970")
    }
}

#[cfg(not(target_arch = "wasm32"))]
pub fn response(frame: &[u8]) -> Vec<u8> {
    let mut out = HEAD.to_vec();
    out.extend_from_slice(frame);
    out
}

#[cfg(not(target_arch = "wasm32"))]
pub fn body(response: &[u8]) -> &[u8] {
    response
        .get(HEAD.len()..)
        .expect("a response holds its head")
}

fn authorities() -> Vec<[u8; 20]> {
    AUTHORITIES
        .iter()
        .map(|authority| authority.v3ident)
        .collect()
}

pub fn ours_unzstd(responses: &Responses) -> usize {
    let mut len = decode_dir_response(&responses.consensus)
        .expect("the consensus decodes")
        .len();
    for batch in &responses.microdescs {
        len += decode_dir_response(batch).expect("the batch decodes").len();
    }
    len
}

pub fn ours_chain(responses: &Responses, now_s: u64) -> usize {
    let consensus = decode_dir_response(&responses.consensus).expect("the consensus decodes");
    let certs = decode_dir_response(&responses.certs).expect("the certificates decode");
    let consensus = core::str::from_utf8(&consensus).expect("UTF-8");
    let certs = core::str::from_utf8(&certs).expect("UTF-8");
    let mut verified = VerifiedDirectory::verify(&authorities(), consensus, certs, "", now_s)
        .expect("the consensus verifies");
    for batch in &responses.microdescs {
        let text = decode_dir_response(batch).expect("the batch decodes");
        verified.add_microdescs(core::str::from_utf8(&text).expect("UTF-8"));
    }
    verified
        .with_directory(|_| ())
        .expect("the fixtures make a directory");
    verified.usable()
}

#[cfg(target_os = "macos")]
fn instructions() -> Option<u64> {
    counters().map(|(instructions, _)| instructions)
}

#[cfg(target_os = "macos")]
#[expect(
    unsafe_code,
    reason = "proc_pid_rusage fills one struct rusage_info_v4 that it is given"
)]
fn counters() -> Option<(u64, u64)> {
    const RUSAGE_INFO_V4: i32 = 4;
    const RUSAGE_INFO_V4_WORDS: usize = 37;
    const RI_INSTRUCTIONS_WORD: usize = 31;
    const RI_CYCLES_WORD: usize = 32;
    unsafe extern "C" {
        fn proc_pid_rusage(pid: i32, flavor: i32, buffer: *mut [u64; RUSAGE_INFO_V4_WORDS]) -> i32;
    }
    let pid = i32::try_from(std::process::id()).ok()?;
    let mut info = [0_u64; RUSAGE_INFO_V4_WORDS];
    // SAFETY: `info` is the 296 bytes of one `struct rusage_info_v4`, writable for the call.
    let done = unsafe { proc_pid_rusage(pid, RUSAGE_INFO_V4, &raw mut info) };
    (done == 0).then_some((info[RI_INSTRUCTIONS_WORD], info[RI_CYCLES_WORD]))
}

#[cfg(not(target_os = "macos"))]
fn instructions() -> Option<u64> {
    None
}

#[expect(
    clippy::disallowed_methods,
    reason = "a benchmark reads the clock it reports"
)]
pub fn measure(name: &str, mut run: impl FnMut() -> usize) {
    let (count, peak_bytes) = peak::peak_bytes_of(&mut run);
    let before = instructions();
    black_box(run());
    let spent = before.zip(instructions()).map(|(a, b)| b - a);
    let mut times = Vec::new();
    for _ in 0..ROUNDS {
        let start = Instant::now();
        black_box(run());
        times.push(start.elapsed());
    }
    times.sort();
    let spent = spent.map_or_else(|| String::from("n/a"), |spent| format!("{spent}"));
    println!(
        "  {name:<28} median {:>8.2} ms  min {:>8.2} ms  max {:>8.2} ms  instructions {spent:>11}  peak heap {peak_bytes:>10} bytes  ({count})",
        times[ROUNDS / 2].as_secs_f64() * 1e3,
        times[0].as_secs_f64() * 1e3,
        times[ROUNDS - 1].as_secs_f64() * 1e3,
    );
}

pub fn run_ours(responses: &Responses) {
    let now_s = responses.valid_after_s();
    println!("{}:", responses.name);
    measure("zstd decode ours", || ours_unzstd(responses));
    measure("chain ours", || ours_chain(responses, now_s));
}

#[cfg(not(target_arch = "wasm32"))]
pub mod native {
    use std::io::{Read, Write};
    use std::path::Path;
    use std::time::{Duration, SystemTime, UNIX_EPOCH};

    use digest::Digest;
    use tor_checkable::Timebound;
    use tor_llcrypto::d::Sha256;
    use tor_llcrypto::pk::rsa::RsaIdentity;
    use tor_netdir::{MdReceiver, PartialNetDir};
    use tor_netdoc::doc::authcert::{AuthCert, AuthCertUnverified};
    use tor_netdoc::doc::microdesc::{Microdesc, MicrodescAndHash};
    use tor_netdoc::doc::netstatus::md::NetworkStatusUnverified;
    use tor_netdoc::parse2::{self, ParseInput};

    use anon_rpc_tor::dir::{AUTHORITIES, microdescs};

    use super::{Responses, body, measure, response};

    const LEVEL_PRECOMPRESSED: i32 = 9;
    const LEVEL_ON_THE_FLY: i32 = 3;
    const BATCH_MDS: usize = 500;
    const PRE_TOLERANCE: Duration = Duration::from_hours(24);
    const POST_TOLERANCE: Duration = Duration::from_hours(72);

    pub fn compress(text: &[u8], level: i32) -> Vec<u8> {
        let mut encoder = zstd::stream::Encoder::new(Vec::new(), level).expect("an encoder");
        encoder.include_contentsize(false).expect("a parameter");
        encoder.write_all(text).expect("in memory");
        encoder.finish().expect("in memory")
    }

    pub fn prepare(name: &str, consensus: &str, certs: &str, mds: &str) -> Responses {
        let docs: Vec<&str> = microdescs(mds).map(|document| document.text).collect();
        let microdescs = docs
            .chunks(BATCH_MDS)
            .map(|batch| response(&compress(batch.concat().as_bytes(), LEVEL_ON_THE_FLY)))
            .collect();
        Responses {
            name: name.to_owned(),
            consensus: response(&compress(consensus.as_bytes(), LEVEL_PRECOMPRESSED)),
            certs: response(&compress(certs.as_bytes(), LEVEL_PRECOMPRESSED)),
            microdescs,
        }
    }

    pub fn write(responses: &Responses, dir: &Path) {
        let dir = dir.join(&responses.name);
        std::fs::create_dir_all(&dir).expect("the output directory");
        std::fs::write(dir.join("consensus.http"), &responses.consensus).expect("written");
        std::fs::write(dir.join("certs.http"), &responses.certs).expect("written");
        for (index, batch) in responses.microdescs.iter().enumerate() {
            std::fs::write(dir.join(format!("md-{index:03}.http")), batch).expect("written");
        }
    }

    fn unzstd(response: &[u8]) -> String {
        let mut text = Vec::new();
        zstd::stream::read::Decoder::new(body(response))
            .expect("a decoder")
            .read_to_end(&mut text)
            .expect("the frame decodes");
        String::from_utf8(text).expect("UTF-8")
    }

    fn v3idents() -> Vec<RsaIdentity> {
        AUTHORITIES
            .iter()
            .map(|authority| RsaIdentity::from(authority.v3ident))
            .collect()
    }

    fn certs(text: &str, now: SystemTime) -> Vec<AuthCert> {
        parse2::parse_netdoc_multiple_sophisticated::<AuthCertUnverified>(&ParseInput::new(
            text, "",
        ))
        .expect("certificates lex")
        .into_iter()
        .filter_map(|(cert, _, _)| {
            cert.ok()?
                .verify(&v3idents())
                .ok()?
                .extend_end_bound(POST_TOLERANCE)
                .extend_start_bound(PRE_TOLERANCE)
                .if_valid_at(&now)
                .ok()
        })
        .collect()
    }

    pub fn arti_unzstd(responses: &Responses) -> usize {
        let mut len = unzstd(&responses.consensus).len();
        for batch in &responses.microdescs {
            len += unzstd(batch).len();
        }
        len
    }

    pub fn arti_chain(responses: &Responses, now_s: u64) -> usize {
        let now = UNIX_EPOCH + Duration::from_secs(now_s);
        let consensus = unzstd(&responses.consensus);
        let certs = certs(&unzstd(&responses.certs), now);
        let checked =
            parse2::parse_netdoc::<NetworkStatusUnverified>(&ParseInput::new(&consensus, ""))
                .expect("consensus parses")
                .verify(&v3idents(), &certs)
                .expect("consensus verifies")
                .extend_end_bound(POST_TOLERANCE)
                .extend_start_bound(PRE_TOLERANCE)
                .if_valid_at(&now)
                .expect("consensus is timely");
        let mut partial = PartialNetDir::new(checked, None);
        for batch in &responses.microdescs {
            let text = unzstd(batch);
            let input = ParseInput::new(&text, "");
            for (parsed, start, end) in
                parse2::parse_netdoc_multiple_sophisticated::<Microdesc>(&input)
                    .expect("microdescriptors lex")
            {
                let sha256 = Sha256::digest(&text.as_bytes()[start..end]).into();
                let md = parsed.expect("microdescriptor parses");
                partial.add_microdesc(MicrodescAndHash { md, sha256 });
            }
        }
        let Ok(netdir) = partial.unwrap_if_sufficient() else {
            panic!("the fixtures make a usable directory");
        };
        netdir.relays().count()
    }

    pub fn run_arti(responses: &Responses) {
        let now_s = responses.valid_after_s();
        measure("zstd decode zstd 0.14.5", || arti_unzstd(responses));
        measure("chain tor-netdoc+netdir", || arti_chain(responses, now_s));
    }
}
