mod nymdir {
    pub use anon_rpc_nym::dir::*;
}
#[path = "../dir_replay.rs"]
mod replay;

fn main() {
    let mut args = std::env::args().skip(1);
    let capture = replay::Capture::load(std::path::Path::new(&args.next().unwrap()));
    let other = replay::Capture::load(std::path::Path::new(&args.next().unwrap()));
    if let Some(out) = args.next() {
        let world = replay::World::new(&capture, &other, replay::Case::Honest, 1);
        let directory = replay::run(&world, world.now_s(&capture)).unwrap().unwrap();
        let mut bytes = vec![2u8];
        bytes.extend(nymdir::cache::encode(&directory));
        std::fs::write(out, bytes).unwrap();
        return;
    }
    let seeds = 1..=4u64;
    let mut failures = 0;
    let world = replay::World::new(&capture, &other, replay::Case::Honest, 1);
    let directory = replay::run(&world, world.now_s(&capture))
        .expect("honest")
        .expect("fresh");
    let digest = blake3_upstream::hash(&nymdir::cache::encode(&directory))
        .to_hex()
        .to_string();
    let answer = format!(
        "nodes {} rotation {} epoch {} digest {digest}",
        directory.nodes.len(),
        directory.clock.rotation(),
        directory.clock.epoch_id
    );
    let expected = std::fs::read_to_string(capture.dir.join("expected.txt")).unwrap_or_default();
    if expected.trim() != answer {
        failures += 1;
        println!("FAIL known answer: got {answer}, want {}", expected.trim());
    }
    for case in replay::CASES {
        for seed in seeds.clone() {
            if let Err(why) = replay::check(&capture, &other, case, seed, None) {
                failures += 1;
                println!("FAIL {case:?} seed {seed}: {why}");
            }
        }
    }
    println!(
        "honest code: {failures} failures over {} runs",
        replay::CASES.len() * 4
    );
    for canary in nymdir::sim::CANARIES {
        let mut caught = Vec::new();
        for case in replay::CASES {
            for seed in seeds.clone() {
                if replay::check(&capture, &other, case, seed, Some(canary.name)).is_err() {
                    caught.push(format!("{case:?}/{seed}"));
                }
            }
        }
        println!(
            "canary {}: caught by {} runs, first {:?}",
            canary.name,
            caught.len(),
            caught.first()
        );
        failures += usize::from(caught.is_empty());
    }
    if failures > 0 {
        std::process::exit(1);
    }
}
