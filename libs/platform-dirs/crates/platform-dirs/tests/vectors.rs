use std::cell::RefCell;
use std::ffi::{OsStr, OsString};
use std::path::PathBuf;

use platform_dirs::Rule;

struct Vector {
    name: &'static str,
    rule: Rule,
    env: &'static [(&'static str, &'static str)],
    data_local: Option<&'static str>,
    cache: Option<&'static str>,
}

const HOME_ALICE_APPLE: &[(&str, &str)] = &[("HOME", "/Users/alice")];
const HOME_ALICE_XDG: &[(&str, &str)] = &[("HOME", "/home/alice")];
const APPLE_DATA: Option<&str> = Some("/Users/alice/Library/Application Support");
const APPLE_CACHE: Option<&str> = Some("/Users/alice/Library/Caches");
const XDG_DATA: Option<&str> = Some("/home/alice/.local/share");
const XDG_CACHE: Option<&str> = Some("/home/alice/.cache");
const WINDOWS_LOCAL: &str = r"C:\Users\alice\AppData\Local";

const VECTORS: &[Vector] = &[
    Vector {
        name: "apple: home",
        rule: Rule::Apple,
        env: HOME_ALICE_APPLE,
        data_local: APPLE_DATA,
        cache: APPLE_CACHE,
    },
    Vector {
        name: "apple: home with a trailing separator",
        rule: Rule::Apple,
        env: &[("HOME", "/Users/alice/")],
        data_local: APPLE_DATA,
        cache: APPLE_CACHE,
    },
    Vector {
        name: "apple: root home",
        rule: Rule::Apple,
        env: &[("HOME", "/")],
        data_local: Some("/Library/Application Support"),
        cache: Some("/Library/Caches"),
    },
    Vector {
        name: "apple: double-separator home",
        rule: Rule::Apple,
        env: &[("HOME", "//")],
        data_local: Some("//Library/Application Support"),
        cache: Some("//Library/Caches"),
    },
    Vector {
        name: "apple: relative home",
        rule: Rule::Apple,
        env: &[("HOME", "relative/home")],
        data_local: Some("relative/home/Library/Application Support"),
        cache: Some("relative/home/Library/Caches"),
    },
    Vector {
        name: "apple: empty home",
        rule: Rule::Apple,
        env: &[("HOME", "")],
        data_local: None,
        cache: None,
    },
    Vector {
        name: "apple: unset home",
        rule: Rule::Apple,
        env: &[],
        data_local: None,
        cache: None,
    },
    Vector {
        name: "apple: XDG and LOCALAPPDATA ignored",
        rule: Rule::Apple,
        env: &[
            ("HOME", "/Users/alice"),
            ("XDG_DATA_HOME", "/xdg/data"),
            ("XDG_CACHE_HOME", "/xdg/cache"),
            ("LOCALAPPDATA", WINDOWS_LOCAL),
        ],
        data_local: APPLE_DATA,
        cache: APPLE_CACHE,
    },
    Vector {
        name: "apple: XDG without home",
        rule: Rule::Apple,
        env: &[
            ("XDG_DATA_HOME", "/xdg/data"),
            ("XDG_CACHE_HOME", "/xdg/cache"),
        ],
        data_local: None,
        cache: None,
    },
    Vector {
        name: "xdg: home",
        rule: Rule::Xdg,
        env: HOME_ALICE_XDG,
        data_local: XDG_DATA,
        cache: XDG_CACHE,
    },
    Vector {
        name: "xdg: home with a trailing separator",
        rule: Rule::Xdg,
        env: &[("HOME", "/home/alice/")],
        data_local: XDG_DATA,
        cache: XDG_CACHE,
    },
    Vector {
        name: "xdg: relative home",
        rule: Rule::Xdg,
        env: &[("HOME", "relative")],
        data_local: Some("relative/.local/share"),
        cache: Some("relative/.cache"),
    },
    Vector {
        name: "xdg: absolute values",
        rule: Rule::Xdg,
        env: &[
            ("HOME", "/home/alice"),
            ("XDG_DATA_HOME", "/xdg/data"),
            ("XDG_CACHE_HOME", "/xdg/cache"),
        ],
        data_local: Some("/xdg/data"),
        cache: Some("/xdg/cache"),
    },
    Vector {
        name: "xdg: absolute values kept byte for byte",
        rule: Rule::Xdg,
        env: &[
            ("HOME", "/home/alice"),
            ("XDG_DATA_HOME", "//xdg//data/"),
            ("XDG_CACHE_HOME", "/xdg/../cache/."),
        ],
        data_local: Some("//xdg//data/"),
        cache: Some("/xdg/../cache/."),
    },
    Vector {
        name: "xdg: absolute values without home",
        rule: Rule::Xdg,
        env: &[
            ("XDG_DATA_HOME", "/xdg/data"),
            ("XDG_CACHE_HOME", "/xdg/cache"),
        ],
        data_local: Some("/xdg/data"),
        cache: Some("/xdg/cache"),
    },
    Vector {
        name: "xdg: relative values fall back to home",
        rule: Rule::Xdg,
        env: &[
            ("HOME", "/home/alice"),
            ("XDG_DATA_HOME", "xdg/data"),
            ("XDG_CACHE_HOME", "xdg/cache"),
        ],
        data_local: XDG_DATA,
        cache: XDG_CACHE,
    },
    Vector {
        name: "xdg: tilde values fall back to home",
        rule: Rule::Xdg,
        env: &[
            ("HOME", "/home/alice"),
            ("XDG_DATA_HOME", "~/data"),
            ("XDG_CACHE_HOME", "~/cache"),
        ],
        data_local: XDG_DATA,
        cache: XDG_CACHE,
    },
    Vector {
        name: "xdg: empty values fall back to home",
        rule: Rule::Xdg,
        env: &[
            ("HOME", "/home/alice"),
            ("XDG_DATA_HOME", ""),
            ("XDG_CACHE_HOME", ""),
        ],
        data_local: XDG_DATA,
        cache: XDG_CACHE,
    },
    Vector {
        name: "xdg: relative values without home",
        rule: Rule::Xdg,
        env: &[
            ("XDG_DATA_HOME", "xdg/data"),
            ("XDG_CACHE_HOME", "xdg/cache"),
        ],
        data_local: None,
        cache: None,
    },
    Vector {
        name: "xdg: each variable on its own",
        rule: Rule::Xdg,
        env: &[
            ("HOME", "/home/alice"),
            ("XDG_DATA_HOME", "/xdg/data"),
            ("XDG_CACHE_HOME", "xdg/cache"),
        ],
        data_local: Some("/xdg/data"),
        cache: XDG_CACHE,
    },
    Vector {
        name: "xdg: empty home",
        rule: Rule::Xdg,
        env: &[("HOME", "")],
        data_local: None,
        cache: None,
    },
    Vector {
        name: "xdg: unset home",
        rule: Rule::Xdg,
        env: &[],
        data_local: None,
        cache: None,
    },
    Vector {
        name: "xdg: LOCALAPPDATA ignored",
        rule: Rule::Xdg,
        env: &[("HOME", "/home/alice"), ("LOCALAPPDATA", WINDOWS_LOCAL)],
        data_local: XDG_DATA,
        cache: XDG_CACHE,
    },
    Vector {
        name: "windows: LOCALAPPDATA for both",
        rule: Rule::Windows,
        env: &[("LOCALAPPDATA", WINDOWS_LOCAL)],
        data_local: Some(WINDOWS_LOCAL),
        cache: Some(WINDOWS_LOCAL),
    },
    Vector {
        name: "windows: unset LOCALAPPDATA",
        rule: Rule::Windows,
        env: &[("HOME", "/home/alice"), ("XDG_DATA_HOME", "/xdg/data")],
        data_local: None,
        cache: None,
    },
    Vector {
        name: "windows: empty LOCALAPPDATA",
        rule: Rule::Windows,
        env: &[("LOCALAPPDATA", "")],
        data_local: None,
        cache: None,
    },
    Vector {
        name: "windows: relative LOCALAPPDATA",
        rule: Rule::Windows,
        env: &[("LOCALAPPDATA", r"AppData\Local")],
        data_local: None,
        cache: None,
    },
    Vector {
        name: "unsupported: everything set",
        rule: Rule::Unsupported,
        env: &[
            ("HOME", "/home/alice"),
            ("XDG_DATA_HOME", "/xdg/data"),
            ("XDG_CACHE_HOME", "/xdg/cache"),
            ("LOCALAPPDATA", WINDOWS_LOCAL),
        ],
        data_local: None,
        cache: None,
    },
];

const UNIX_ABSOLUTE: &[(&str, bool)] = &[
    ("/", true),
    ("/xdg", true),
    ("//xdg", true),
    ("/xdg/", true),
    ("", false),
    ("xdg", false),
    ("./xdg", false),
    ("~/xdg", false),
    (" /xdg", false),
    (r"\xdg", false),
    (r"C:\xdg", false),
];

const WINDOWS_ABSOLUTE: &[(&str, bool)] = &[
    (r"C:\Users\alice\AppData\Local", true),
    ("C:/Users/alice", true),
    (r"c:\", true),
    ("z:/", true),
    ("C:", false),
    ("C:x", false),
    (r"C:x\y", false),
    (r"1:\x", false),
    (r":\x", false),
    (r"\x", false),
    ("/x", false),
    ("x", false),
    ("", false),
    (r"\\server\share", true),
    (r"\\server\share\dir", true),
    ("//server/share", true),
    (r"\\server/share", true),
    (r"\\server", false),
    (r"\\server\", false),
    (r"\\\share", false),
    (r"\\?\C:\x", true),
    (r"\\?\", true),
    (r"\\?\UNC\server\share", true),
    ("//?/x", true),
    (r"\\?/x", true),
    (r"\\?", false),
    (r"\\.\pipe\name", true),
    ("//./COM1", true),
    (r"\\.\", true),
    (r"\\.", false),
];

fn allowed_reads(rule: Rule) -> &'static [&'static str] {
    match rule {
        Rule::Apple => &["HOME"],
        Rule::Xdg => &["XDG_DATA_HOME", "XDG_CACHE_HOME", "HOME"],
        Rule::Windows => &["LOCALAPPDATA"],
        Rule::Unsupported => &[],
    }
}

fn os_str(path: Option<&PathBuf>) -> Option<&OsStr> {
    path.map(|path| path.as_os_str())
}

fn run(
    rule: Rule,
    env: &[(&str, &str)],
    reads: &RefCell<Vec<String>>,
) -> (Option<PathBuf>, Option<PathBuf>) {
    let lookup = |key: &str| {
        reads.borrow_mut().push(key.to_owned());
        env.iter()
            .find(|(name, _)| *name == key)
            .map(|(_, value)| OsString::from(value))
    };
    (rule.data_local_dir(lookup), rule.cache_dir(lookup))
}

#[test]
fn every_rule_maps_its_environment_to_the_dirs_path() {
    let mut checked = 0_usize;
    for vector in VECTORS {
        let reads = RefCell::new(Vec::new());
        let (data_local, cache) = run(vector.rule, vector.env, &reads);
        assert_eq!(
            os_str(data_local.as_ref()),
            vector.data_local.map(OsStr::new),
            "{}: data_local_dir",
            vector.name
        );
        assert_eq!(
            os_str(cache.as_ref()),
            vector.cache.map(OsStr::new),
            "{}: cache_dir",
            vector.name
        );
        for key in reads.borrow().iter() {
            assert!(
                allowed_reads(vector.rule).contains(&key.as_str()),
                "{}: read {key}",
                vector.name
            );
        }
        checked += 1;
    }
    assert_eq!(checked, VECTORS.len());
    assert_eq!(checked, 28);
}

#[test]
fn xdg_takes_a_value_only_when_it_starts_with_a_separator() {
    for (value, absolute) in UNIX_ABSOLUTE {
        let reads = RefCell::new(Vec::new());
        let env = [("XDG_DATA_HOME", *value), ("XDG_CACHE_HOME", *value)];
        let (data_local, cache) = run(Rule::Xdg, &env, &reads);
        let expected = absolute.then_some(OsStr::new(value));
        assert_eq!(os_str(data_local.as_ref()), expected, "{value:?}");
        assert_eq!(os_str(cache.as_ref()), expected, "{value:?}");
        #[cfg(unix)]
        assert_eq!(
            std::path::Path::new(value).is_absolute(),
            *absolute,
            "{value:?}"
        );
    }
    assert_eq!(UNIX_ABSOLUTE.len(), 11);
}

#[test]
fn windows_takes_local_app_data_only_when_std_calls_it_absolute() {
    for (value, absolute) in WINDOWS_ABSOLUTE {
        let reads = RefCell::new(Vec::new());
        let (data_local, cache) = run(Rule::Windows, &[("LOCALAPPDATA", value)], &reads);
        let expected = absolute.then_some(OsStr::new(value));
        assert_eq!(os_str(data_local.as_ref()), expected, "{value:?}");
        assert_eq!(os_str(cache.as_ref()), expected, "{value:?}");
        #[cfg(windows)]
        assert_eq!(
            std::path::Path::new(value).is_absolute(),
            *absolute,
            "{value:?}"
        );
    }
    assert_eq!(WINDOWS_ABSOLUTE.len(), 30);
}

#[cfg(unix)]
#[test]
fn bytes_that_are_not_utf8_pass_through() {
    use std::os::unix::ffi::{OsStrExt, OsStringExt};

    let home = OsString::from_vec(b"/home/\xffalice".to_vec());
    let cache = OsString::from_vec(b"/xdg/\xfecache".to_vec());
    let lookup = |key: &str| match key {
        "HOME" => Some(home.clone()),
        "XDG_CACHE_HOME" => Some(cache.clone()),
        _ => None,
    };
    let apple = Rule::Apple.cache_dir(lookup);
    let xdg_data = Rule::Xdg.data_local_dir(lookup);
    let xdg_cache = Rule::Xdg.cache_dir(lookup);
    assert_eq!(
        os_str(apple.as_ref()),
        Some(OsStr::from_bytes(b"/home/\xffalice/Library/Caches"))
    );
    assert_eq!(
        os_str(xdg_data.as_ref()),
        Some(OsStr::from_bytes(b"/home/\xffalice/.local/share"))
    );
    assert_eq!(os_str(xdg_cache.as_ref()), Some(cache.as_os_str()));
}

#[test]
fn the_host_rule_is_the_one_dirs_compiles_for_this_target() {
    let expected = if cfg!(target_os = "windows") {
        Rule::Windows
    } else if cfg!(any(target_os = "macos", target_os = "ios")) {
        Rule::Apple
    } else if cfg!(target_arch = "wasm32") {
        Rule::Unsupported
    } else {
        Rule::Xdg
    };
    assert_eq!(Rule::HOST, expected);
}
