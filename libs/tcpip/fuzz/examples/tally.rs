use std::collections::BTreeMap;

fn main() {
    let mut counts: BTreeMap<String, u64> = BTreeMap::new();
    for directory in std::env::args().skip(1) {
        for entry in std::fs::read_dir(directory)
            .expect("corpus directory")
            .flatten()
        {
            let data = std::fs::read(entry.path()).expect("corpus file");
            for (label, packet) in [
                ("raw", data.clone()),
                ("repaired", tcpip_fuzz::wire::repair(&data)),
            ] {
                let verdict = tcpip_fuzz::wire::compare(&packet)
                    .unwrap_or_else(|failure| panic!("{failure}"));
                *counts.entry(format!("{label}: {verdict}")).or_default() += 1;
            }
        }
    }
    for (verdict, count) in counts {
        println!("{count:>7}  {verdict}");
    }
}
