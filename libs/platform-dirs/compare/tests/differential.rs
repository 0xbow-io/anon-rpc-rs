use std::env;
use std::process::Command;

use platform_dirs::Rule;

const PROBE: &str = "PLATFORM_DIRS_PROBE";
const PROBE_TEST: &str = "probe";
const LINE_TAG: &str = "platform-dirs-probe";

const HOMES: &[Option<&str>] = &[
    None,
    Some(""),
    Some("/Users/probe"),
    Some("/Users/probe/"),
    Some("/"),
    Some("relative/home"),
];

const XDGS: &[Option<(&str, &str)>] = &[
    None,
    Some(("", "")),
    Some(("/xdg/data", "/xdg/cache")),
    Some(("xdg/data", "xdg/cache")),
    Some(("~/data", "~/cache")),
];

const LOCAL_APP_DATAS: &[Option<&str>] = &[None, Some(r"AppData\Local")];

#[derive(Clone, Copy, Debug)]
enum Var<'a> {
    Inherit,
    Unset,
    Set(&'a str),
}

#[derive(Clone, Copy, Debug)]
struct Case<'a> {
    home: Var<'a>,
    xdg_data: Var<'a>,
    xdg_cache: Var<'a>,
    local_app_data: Var<'a>,
}

impl Case<'_> {
    fn home_missing(&self) -> bool {
        match self.home {
            Var::Inherit => env::var_os("HOME").is_none_or(|home| home.is_empty()),
            Var::Unset | Var::Set("") => true,
            Var::Set(_) => false,
        }
    }

    fn xdg_absolute(var: Var<'_>, name: &str) -> bool {
        match var {
            Var::Inherit => env::var_os(name)
                .is_some_and(|value| value.as_encoded_bytes().first() == Some(&b'/')),
            Var::Unset => false,
            Var::Set(value) => value.starts_with('/'),
        }
    }

    fn local_app_data_changed(&self) -> bool {
        !matches!(self.local_app_data, Var::Inherit)
    }

    fn diverges(&self, function: &str) -> bool {
        match Rule::HOST {
            Rule::Apple => self.home_missing(),
            Rule::Xdg => {
                let (var, name) = if function == "data_local_dir" {
                    (self.xdg_data, "XDG_DATA_HOME")
                } else {
                    (self.xdg_cache, "XDG_CACHE_HOME")
                };
                self.home_missing() && !Self::xdg_absolute(var, name)
            }
            Rule::Windows => self.local_app_data_changed(),
            Rule::Unsupported => false,
        }
    }
}

fn apply(command: &mut Command, name: &str, var: Var<'_>) {
    match var {
        Var::Inherit => {}
        Var::Unset => {
            command.env_remove(name);
        }
        Var::Set(value) => {
            command.env(name, value);
        }
    }
}

fn cases() -> Vec<Case<'static>> {
    let mut cases = vec![Case {
        home: Var::Inherit,
        xdg_data: Var::Inherit,
        xdg_cache: Var::Inherit,
        local_app_data: Var::Inherit,
    }];
    for home in HOMES {
        for xdg in XDGS {
            cases.push(Case {
                home: home.map_or(Var::Unset, Var::Set),
                xdg_data: xdg.map_or(Var::Unset, |(data, _)| Var::Set(data)),
                xdg_cache: xdg.map_or(Var::Unset, |(_, cache)| Var::Set(cache)),
                local_app_data: Var::Inherit,
            });
        }
    }
    for local_app_data in LOCAL_APP_DATAS {
        cases.push(Case {
            home: Var::Inherit,
            xdg_data: Var::Inherit,
            xdg_cache: Var::Inherit,
            local_app_data: local_app_data.map_or(Var::Unset, Var::Set),
        });
    }
    cases
}

fn run_child(case: &Case<'_>) -> String {
    let mut command = Command::new(env::current_exe().expect("the test binary"));
    command.args(["--exact", PROBE_TEST, "--nocapture", "--test-threads=1"]);
    command.env(PROBE, "1");
    apply(&mut command, "HOME", case.home);
    apply(&mut command, "XDG_DATA_HOME", case.xdg_data);
    apply(&mut command, "XDG_CACHE_HOME", case.xdg_cache);
    apply(&mut command, "LOCALAPPDATA", case.local_app_data);
    let output = command.output().expect("the probe runs");
    assert!(output.status.success(), "{case:?}: {output:?}");
    String::from_utf8(output.stdout).expect("UTF-8 probe output")
}

fn check(case: &Case<'_>, stdout: &str) -> (usize, usize) {
    let (mut matched, mut ruled) = (0, 0);
    for line in stdout.lines().filter_map(|line| line.split_once(LINE_TAG)) {
        let fields: Vec<&str> = line.1.split('\t').collect();
        let [_, function, ours, theirs] = fields[..] else {
            panic!("{case:?}: malformed probe line {line:?}");
        };
        if case.diverges(function) {
            assert_eq!(ours, "None", "{case:?}: {function}");
            assert_ne!(theirs, "None", "{case:?}: {function}");
            ruled += 1;
        } else {
            assert_eq!(ours, theirs, "{case:?}: {function}");
            matched += 1;
        }
    }
    assert_eq!(matched + ruled, 2, "{case:?}: {stdout}");
    (matched, ruled)
}

#[test]
fn probe() {
    if env::var_os(PROBE).is_none() {
        return;
    }
    let data_local = (platform_dirs::data_local_dir(), dirs::data_local_dir());
    let cache = (platform_dirs::cache_dir(), dirs::cache_dir());
    println!(
        "{LINE_TAG}\tdata_local_dir\t{:?}\t{:?}",
        data_local.0, data_local.1
    );
    println!("{LINE_TAG}\tcache_dir\t{:?}\t{:?}", cache.0, cache.1);
}

#[test]
fn matches_dirs_in_child_processes() {
    let cases = cases();
    let (mut matched, mut ruled) = (0, 0);
    for case in &cases {
        let (case_matched, case_ruled) = check(case, &run_child(case));
        matched += case_matched;
        ruled += case_ruled;
    }
    println!(
        "{} cases: {matched} calls matched dirs, {ruled} were ruled divergences",
        cases.len()
    );
    assert_eq!(cases.len(), 33);
    assert_eq!(matched + ruled, 2 * cases.len());
    assert!(matched > 0);
}
