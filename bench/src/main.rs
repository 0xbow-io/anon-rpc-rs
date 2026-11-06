//! `anon-rpc-bench`: see `README.md`.

mod config;
mod js;
mod plan;
mod stats;
mod verdict;

const USAGE: &str = "usage: anon-rpc-bench <lane> --out DIR [options]

lanes:
  summarize --in FILE --by a,b

common: --config FILE (default the built-in bench/frontend.json), --out DIR, --at-once N (samples running in all, default 10)
exit: 0 pass, 1 fail, 2 bench-broken";

struct Args(Vec<String>);

impl Args {
    fn get(&self, name: &str) -> Option<String> {
        let flag = format!("--{name}");
        self.0
            .iter()
            .position(|a| *a == flag)
            .and_then(|at| self.0.get(at + 1).cloned())
    }

    fn has(&self, name: &str) -> bool {
        let flag = format!("--{name}");
        self.0.contains(&flag)
    }

    fn need(&self, name: &str) -> Result<String, String> {
        self.get(name)
            .ok_or_else(|| format!("--{name} is required"))
    }

    fn num<T: std::str::FromStr>(&self, name: &str, fallback: T) -> Result<T, String> {
        match self.get(name) {
            Some(text) => text
                .parse()
                .map_err(|_| format!("--{name}: bad number {text}")),
            None => Ok(fallback),
        }
    }

    fn list(&self, name: &str, fallback: &str) -> Vec<String> {
        self.get(name)
            .unwrap_or_else(|| fallback.to_owned())
            .split(',')
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .map(str::to_owned)
            .collect()
    }
}

fn dispatch(args: &Args) -> Result<i32, String> {
    let lane = args.0.first().map(String::as_str).unwrap_or("");
    match lane {
        "summarize" => {
            let text = std::fs::read_to_string(args.need("in")?).map_err(|e| e.to_string())?;
            print!(
                "{}",
                stats::summarize(
                    &text,
                    &args
                        .list("by", "provider")
                        .iter()
                        .map(String::as_str)
                        .collect::<Vec<_>>()
                )
            );
            Ok(0)
        }
        _ => Err(USAGE.to_owned()),
    }
}

fn main() {
    let args = Args(std::env::args().skip(1).collect());
    let result = dispatch(&args);
    match result {
        Ok(code) => std::process::exit(code),
        Err(error) => {
            eprintln!("{error}");
            std::process::exit(2);
        }
    }
}
