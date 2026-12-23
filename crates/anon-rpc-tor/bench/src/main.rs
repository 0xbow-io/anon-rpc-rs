mod chain;
mod peak;
mod warm;

use std::hint::black_box;
use std::time::Instant;

use anon_rpc_tor::client::VerifiedDirectory;
use anon_rpc_tor::dir::{
    Consensus, Lexer, VerifiedAuthCert, authcerts, microdesc_digest, microdescs,
};
use anon_rpc_tor::path::select::{Directory, Exclusion, Selector, Usage};
use anon_rpc_tor::rng::{Drbg, SEED_LEN};

const CONSENSUS_ZST: &[u8] =
    include_bytes!("../../fixtures/dir-2026-12-19/consensus-microdesc.zst");
const CERTS_ZST: &[u8] = include_bytes!("../../fixtures/dir-2026-12-19/authority-certs.zst");
const MICRODESCS_ZST: &[u8] = include_bytes!("../../fixtures/dir-2026-12-19/microdescs.zst");
const CONSENSUS_LEN: usize = 3_594_933;
const CERTS_LEN: usize = 28_525;
const MICRODESCS_LEN: usize = 4_795_243;
const WINDOW_MAX: u64 = 1 << 23;
const VALID_AFTER_S: u64 = 1_797_710_400;
const ROUNDS: usize = 21;
const PICKS: usize = 1_000;

struct Fixtures {
    consensus: String,
    certs: String,
    microdescs: String,
}

fn inflate(frame: &[u8], len: usize) -> String {
    let (text, _) = zstd_decoder::decode(frame, len, WINDOW_MAX).expect("fixture decodes");
    String::from_utf8(text).expect("fixture is UTF-8")
}

fn lex_ours(fx: &Fixtures) -> usize {
    let mut items = 0;
    for text in [&fx.consensus, &fx.microdescs] {
        let mut lexer = Lexer::new(text);
        while let Some(item) = lexer.next_item().expect("fixture lexes") {
            items += usize::from(item.has_object()) + 1;
        }
    }
    items
}

fn certs_ours(fx: &Fixtures) -> Vec<VerifiedAuthCert<'_>> {
    authcerts(&fx.certs)
        .filter_map(|document| document.parsed.ok()?.verify(VALID_AFTER_S).ok())
        .collect()
}

fn consensus_ours(fx: &Fixtures, certs: &[VerifiedAuthCert<'_>]) -> usize {
    let consensus = Consensus::parse(&fx.consensus).expect("consensus parses");
    consensus
        .verify(certs, VALID_AFTER_S)
        .expect("consensus verifies");
    consensus.relays.len()
}

fn bootstrap_ours(fx: &Fixtures) -> usize {
    let authorities: Vec<[u8; 20]> = anon_rpc_tor::dir::AUTHORITIES
        .iter()
        .map(|authority| authority.v3ident)
        .collect();
    anon_rpc_tor::client::process_directory(
        &authorities,
        &fx.consensus,
        &fx.certs,
        &fx.microdescs,
        VALID_AFTER_S,
    )
    .expect("the fixtures bootstrap")
}

fn verified(fx: &Fixtures) -> VerifiedDirectory {
    let authorities: Vec<[u8; 20]> = anon_rpc_tor::dir::AUTHORITIES
        .iter()
        .map(|authority| authority.v3ident)
        .collect();
    VerifiedDirectory::verify(
        &authorities,
        &fx.consensus,
        &fx.certs,
        &fx.microdescs,
        VALID_AFTER_S,
    )
    .expect("the fixtures verify")
}

fn refreshed(fx: &Fixtures, held: &VerifiedDirectory) -> usize {
    let authorities: Vec<[u8; 20]> = anon_rpc_tor::dir::AUTHORITIES
        .iter()
        .map(|authority| authority.v3ident)
        .collect();
    held.refreshed(&authorities, &fx.consensus, &fx.certs, VALID_AFTER_S)
        .expect("the fixtures verify")
        .usable()
}

fn refresh_count(fx: &Fixtures, args: &[String]) {
    let [how, iterations] = args else {
        panic!("usage: dir refresh <reparse|adopt> <iterations>");
    };
    let iterations: u32 = iterations.parse().expect("a count");
    let held = verified(fx);
    for _ in 0..iterations {
        let usable = match how.as_str() {
            "reparse" => verified(black_box(fx)).usable(),
            "adopt" => refreshed(black_box(fx), &held),
            _ => panic!("usage: dir refresh <reparse|adopt> <iterations>"),
        };
        assert_eq!(
            usable,
            held.usable(),
            "the refresh keeps every microdescriptor"
        );
    }
}

fn pick_exit(rng: &mut Drbg, dir: &Directory<'_>) -> usize {
    Selector::new(Usage::any_exit(), Exclusion::none())
        .select_relay(rng, dir)
        .expect("draws end within RETRIES_MAX")
        .expect("the consensus lists exits")
}

fn select_ours(verified: &VerifiedDirectory) -> usize {
    let mut rng = Drbg::new(&[1; SEED_LEN]);
    let mut sum = 0;
    for _ in 0..PICKS {
        sum += verified
            .with_directory(|dir| pick_exit(&mut rng, dir))
            .expect("the directory builds");
    }
    sum
}

fn select_ours_held(verified: &VerifiedDirectory) -> usize {
    let mut rng = Drbg::new(&[1; SEED_LEN]);
    verified
        .with_directory(|dir| (0..PICKS).map(|_| pick_exit(&mut rng, dir)).sum())
        .expect("the directory builds")
}

fn md_ours(fx: &Fixtures) -> usize {
    let parsed: Vec<_> = microdescs(&fx.microdescs)
        .map(|document| {
            let digest = microdesc_digest(document.text);
            (digest, document.parsed.expect("microdescriptor parses"))
        })
        .collect();
    parsed.len()
}

#[expect(
    clippy::disallowed_methods,
    reason = "a benchmark reads the clock it reports"
)]
fn measure(name: &str, mut run: impl FnMut() -> usize) {
    let (count, peak_bytes) = peak::peak_bytes_of(&mut run);
    let mut times = Vec::new();
    for _ in 0..ROUNDS {
        let start = Instant::now();
        black_box(run());
        times.push(start.elapsed());
    }
    times.sort();
    println!(
        "  {name:<16} median {:>8.2} ms  min {:>8.2} ms  peak heap {peak_bytes:>9} bytes  ({count} items)",
        times[ROUNDS / 2].as_secs_f64() * 1e3,
        times[0].as_secs_f64() * 1e3,
    );
}

#[cfg(not(target_arch = "wasm32"))]
macro_rules! set {
    ($name:literal, $lens:expr) => {
        (
            $name,
            include_bytes!(concat!(
                "../../fixtures/",
                $name,
                "/consensus-microdesc.zst"
            ))
            .as_slice(),
            include_bytes!(concat!("../../fixtures/", $name, "/authority-certs.zst")).as_slice(),
            include_bytes!(concat!("../../fixtures/", $name, "/microdescs.zst")).as_slice(),
            $lens,
        )
    };
}

#[cfg(not(target_arch = "wasm32"))]
type Set = (
    &'static str,
    &'static [u8],
    &'static [u8],
    &'static [u8],
    [usize; 3],
);

#[cfg(not(target_arch = "wasm32"))]
const SETS: [Set; 4] = [
    set!("dir-2026-12-19", [3_594_933, 28_525, 4_795_243]),
    set!("dir-2026-09-15", [3_357_862, 17_864, 36_916_248]),
    set!("dir-2026-03-15", [3_422_498, 17_864, 38_709_767]),
    set!("dir-2025-09-15", [3_286_793, 20_442, 37_466_473]),
];

#[cfg(not(target_arch = "wasm32"))]
fn chain_main(write: Option<&str>) {
    println!(
        "{} rounds each; zstd frames without a content size, as tor serves them:",
        chain::ROUNDS
    );
    for (name, consensus, certs, mds, lens) in SETS {
        if std::env::var("CHAIN_SET").is_ok_and(|set| set != name) {
            continue;
        }
        let responses = chain::native::prepare(
            name,
            &inflate(consensus, lens[0]),
            &inflate(certs, lens[1]),
            &inflate(mds, lens[2]),
        );
        if let Some(dir) = write {
            chain::native::write(&responses, std::path::Path::new(dir));
        }
        if let Ok(loops) = std::env::var("CHAIN_PROFILE") {
            let now_s = responses.valid_after_s();
            for _ in 0..loops.parse::<u32>().expect("a count") {
                black_box(chain::ours_chain(&responses, now_s));
            }
            return;
        }
        chain::run_ours(&responses);
        chain::native::run_arti(&responses);
    }
}

#[cfg(target_arch = "wasm32")]
fn chain_main(_write: Option<&str>) {
    let root = std::path::Path::new("/fixture");
    let mut names: Vec<String> = std::fs::read_dir(root)
        .expect("the prepared responses are mounted at /fixture")
        .map(|entry| {
            entry
                .expect("an entry")
                .file_name()
                .into_string()
                .expect("a name")
        })
        .collect();
    names.sort_unstable_by(|a, b| b.cmp(a));
    println!(
        "{} rounds each; zstd frames without a content size, as tor serves them:",
        chain::ROUNDS
    );
    for name in names {
        let dir = root.join(&name);
        let read = |file: &str| std::fs::read(dir.join(file)).expect("a prepared response");
        let mut batches: Vec<String> = std::fs::read_dir(&dir)
            .expect("a set directory")
            .map(|entry| {
                entry
                    .expect("an entry")
                    .file_name()
                    .into_string()
                    .expect("a name")
            })
            .filter(|file| file.starts_with("md-"))
            .collect();
        batches.sort_unstable();
        let responses = chain::Responses {
            name,
            consensus: read("consensus.http"),
            certs: read("certs.http"),
            microdescs: batches.iter().map(|file| read(file)).collect(),
        };
        chain::run_ours(&responses);
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.first().map(String::as_str) == Some("chain") {
        let write = args
            .iter()
            .position(|arg| arg == "--write")
            .and_then(|at| args.get(at + 1));
        return chain_main(write.map(String::as_str));
    }
    let fx = Fixtures {
        consensus: inflate(CONSENSUS_ZST, CONSENSUS_LEN),
        certs: inflate(CERTS_ZST, CERTS_LEN),
        microdescs: inflate(MICRODESCS_ZST, MICRODESCS_LEN),
    };
    if args.first().map(String::as_str) == Some("refresh") {
        return refresh_count(&fx, &args[1..]);
    }
    if args.first().map(String::as_str) == Some("warm") {
        let iterations: usize = args
            .get(1)
            .and_then(|text| text.parse().ok())
            .expect("usage: dir warm <iterations>");
        for _ in 0..iterations {
            black_box(warm::warm_start(black_box(&fx), VALID_AFTER_S));
        }
        return;
    }
    println!("{ROUNDS} rounds each, fixtures of 19 December 2026:");
    measure("lex ours", || lex_ours(&fx));
    measure("certs ours", || certs_ours(&fx).len());
    let certs = certs_ours(&fx);
    measure("consensus ours", || consensus_ours(&fx, &certs));
    measure("md ours", || md_ours(&fx));
    measure("bootstrap ours", || bootstrap_ours(&fx));
    let (verified, retained_bytes) = peak::retained_bytes_of(|| {
        let verified = verified(&fx);
        verified
            .with_directory(|_| ())
            .expect("the directory builds");
        verified
    });
    println!("  retained ours    {retained_bytes:>9} bytes after verifying and indexing");
    let held = &verified;
    measure("refresh reparse", || self::verified(&fx).usable());
    measure("refresh adopt", || refreshed(&fx, held));
    measure("warm start ours", || warm::warm_start(&fx, VALID_AFTER_S));
    println!("{PICKS} exit picks per round:");
    measure("select ours", || select_ours(&verified));
    measure("select ours held", || select_ours_held(&verified));
    #[cfg(not(target_arch = "wasm32"))]
    arti::run(&fx);
}

#[cfg(not(target_arch = "wasm32"))]
mod arti {
    use digest::Digest;
    use std::convert::Infallible;
    use std::time::UNIX_EPOCH;
    use tor_checkable::Timebound;
    use tor_llcrypto::d::Sha256;
    use tor_llcrypto::pk::rsa::RsaIdentity;
    use tor_netdoc::doc::authcert::{AuthCert, AuthCertUnverified};
    use tor_netdoc::doc::microdesc::Microdesc;

    use anon_rpc_tor::rng::{Drbg, SEED_LEN};
    use tor_netdir::{MdReceiver, NetDir, PartialNetDir, WeightRole};
    use tor_netdoc::doc::microdesc::MicrodescAndHash;
    use tor_netdoc::doc::netstatus::md::NetworkStatus as MdConsensus;
    use tor_netdoc::doc::netstatus::md::NetworkStatusUnverified;
    use tor_netdoc::parse2::{self, ItemStream, ParseInput};

    use std::time::Duration;

    use anon_rpc_tor::dir::AUTHORITIES;

    use super::{Fixtures, PICKS, VALID_AFTER_S, measure, peak};

    const PRE_TOLERANCE: Duration = Duration::from_hours(24);
    const POST_TOLERANCE: Duration = Duration::from_hours(72);

    fn lex(fx: &Fixtures) -> usize {
        let mut items = 0;
        for text in [&fx.consensus, &fx.microdescs] {
            let input = ParseInput::new(text, "");
            let mut stream = ItemStream::new(&input);
            while let Some(item) = stream.next_item().expect("fixture lexes") {
                items += usize::from(item.object().is_some()) + 1;
            }
        }
        items
    }

    fn certs(fx: &Fixtures) -> Vec<AuthCert> {
        let now = UNIX_EPOCH + Duration::from_secs(VALID_AFTER_S);
        parse2::parse_netdoc_multiple_sophisticated::<AuthCertUnverified>(&ParseInput::new(
            &fx.certs, "",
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

    fn checked(fx: &Fixtures, certs: &[AuthCert]) -> MdConsensus {
        let now = UNIX_EPOCH + Duration::from_secs(VALID_AFTER_S);
        parse2::parse_netdoc::<NetworkStatusUnverified>(&ParseInput::new(&fx.consensus, ""))
            .expect("consensus parses")
            .verify(&v3idents(), certs)
            .expect("consensus verifies")
            .extend_end_bound(POST_TOLERANCE)
            .extend_start_bound(PRE_TOLERANCE)
            .if_valid_at(&now)
            .expect("consensus is timely")
    }

    fn bootstrap(fx: &Fixtures) -> NetDir {
        let certs = certs(fx);
        let mut partial = PartialNetDir::new(checked(fx, &certs), None);
        let text = &fx.microdescs;
        for (parsed, start, end) in
            parse2::parse_netdoc_multiple_sophisticated::<Microdesc>(&ParseInput::new(text, ""))
                .expect("microdescriptors lex")
        {
            let sha256 = Sha256::digest(&text.as_bytes()[start..end]).into();
            let md = parsed.expect("microdescriptor parses");
            partial.add_microdesc(MicrodescAndHash { md, sha256 });
        }
        let Ok(netdir) = partial.unwrap_if_sufficient() else {
            panic!("the fixtures make a usable directory");
        };
        netdir
    }

    fn consensus(fx: &Fixtures, certs: &[AuthCert]) -> usize {
        let now = UNIX_EPOCH + Duration::from_secs(VALID_AFTER_S);
        parse2::parse_netdoc::<NetworkStatusUnverified>(&ParseInput::new(&fx.consensus, ""))
            .expect("consensus parses")
            .verify(&v3idents(), certs)
            .expect("consensus verifies")
            .extend_end_bound(POST_TOLERANCE)
            .extend_start_bound(PRE_TOLERANCE)
            .if_valid_at(&now)
            .expect("consensus is timely")
            .routers
            .len()
    }

    fn md(fx: &Fixtures) -> usize {
        let text = &fx.microdescs;
        let parsed: Vec<_> =
            parse2::parse_netdoc_multiple_sophisticated::<Microdesc>(&ParseInput::new(text, ""))
                .expect("microdescriptors lex")
                .into_iter()
                .map(|(parsed, start, end)| {
                    let digest = Sha256::digest(&text.as_bytes()[start..end]);
                    (digest, parsed.expect("microdescriptor parses"))
                })
                .collect();
        parsed.len()
    }

    fn v3idents() -> Vec<RsaIdentity> {
        AUTHORITIES
            .iter()
            .map(|authority| RsaIdentity::from(authority.v3ident))
            .collect()
    }

    pub fn run(fx: &Fixtures) {
        measure("lex tor-netdoc", || lex(fx));
        measure("certs tor-netdoc", || certs(fx).len());
        let certs = certs(fx);
        measure("consensus tor-netdoc", || consensus(fx, &certs));
        measure("md tor-netdoc", || md(fx));
        measure("bootstrap tor-netdir", || bootstrap(fx).relays().count());
        let (netdir, retained_bytes) = peak::retained_bytes_of(|| bootstrap(fx));
        println!("  retained tor-netdir {retained_bytes:>9} bytes after bootstrapping");
        measure("select tor-netdir", || select(&netdir));
    }

    struct ArtiRng(Drbg);

    impl rand_core::TryRng for ArtiRng {
        type Error = Infallible;

        fn try_next_u32(&mut self) -> Result<u32, Infallible> {
            Ok(u32::from_le_bytes(self.0.array()))
        }

        fn try_next_u64(&mut self) -> Result<u64, Infallible> {
            Ok(u64::from_le_bytes(self.0.array()))
        }

        fn try_fill_bytes(&mut self, dst: &mut [u8]) -> Result<(), Infallible> {
            self.0.fill(dst);
            Ok(())
        }
    }

    fn select(netdir: &NetDir) -> usize {
        let mut rng = ArtiRng(Drbg::new(&[1; SEED_LEN]));
        (0..PICKS)
            .map(|_| {
                let relay = netdir
                    .pick_relay(&mut rng, WeightRole::Exit, |relay| {
                        relay.low_level_details().policies_allow_some_port()
                    })
                    .expect("the consensus lists exits");
                usize::from(relay.rsa_id().as_bytes()[0])
            })
            .sum()
    }
}
