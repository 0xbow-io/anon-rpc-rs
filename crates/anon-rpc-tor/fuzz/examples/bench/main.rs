mod cell;
mod channel;
mod create;
mod crypt;
mod handshake;
mod meter;
mod mux;
mod relay;
mod vectors;

use meter::Meter;

const USAGE: &str = "usage: bench [--samples N] [--sample-us N] [--count LABEL N] [filter]";

fn main() {
    let mut meter = Meter {
        samples: 41,
        sample_ns: 2_000_000,
        filter: None,
        count: None,
    };
    let mut args = std::env::args().skip(1);
    while let Some(arg) = args.next() {
        let mut value = || args.next().and_then(|v| v.parse().ok()).expect(USAGE);
        match arg.as_str() {
            "--samples" => meter.samples = value(),
            "--sample-us" => meter.sample_ns = u128::from(value() as u64) * 1_000,
            "--count" => {
                let label = args.next().expect(USAGE);
                let calls = args.next().and_then(|v| v.parse().ok()).expect(USAGE);
                meter.count = Some((label, calls));
            }
            filter => meter.filter = Some(filter.to_owned()),
        }
    }
    let channel = vectors::Channel::load();
    cell::run(&meter, &channel);
    channel::run(&meter);
    crypt::run(&meter);
    handshake::run(&meter);
    create::run(&meter);
    relay::run(&meter);
    mux::run(&meter);
}
