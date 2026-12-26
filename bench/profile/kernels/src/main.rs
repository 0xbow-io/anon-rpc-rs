use std::hint::black_box;
use std::time::Instant;

const USAGE: &str =
    "usage: shipped-kernels <kernel|list|dump-consensus PATH> [iterations] [zlib consensus]";

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.first().map(String::as_str) {
        Some("list") => {
            for name in shipped_kernels_calls::KERNELS {
                println!("{name}");
            }
        }
        Some("dump-consensus") => {
            let path = args.get(1).expect(USAGE);
            std::fs::write(path, shipped_kernels_calls::consensus_text()).expect("writes");
        }
        Some(name) => {
            let iterations: u64 = args.get(1).expect(USAGE).parse().expect(USAGE);
            let zlib = args
                .get(2)
                .map(|path| std::fs::read(path).expect("the zlib consensus"))
                .unwrap_or_default();
            let mut run = shipped_kernels_calls::prepare(name, &zlib).expect(USAGE);
            let mut keep = 0usize;
            let start = Instant::now();
            for _ in 0..iterations {
                keep = keep.wrapping_add(black_box(run()));
            }
            let elapsed_ns = start.elapsed().as_nanos();
            println!(
                "kernel {name} iterations {iterations} ns {elapsed_ns} keep {}",
                keep & 0xff
            );
        }
        None => panic!("{USAGE}"),
    }
}
