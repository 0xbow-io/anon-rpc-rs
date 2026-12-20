#![cfg_attr(
    not(test),
    deny(
        clippy::expect_used,
        clippy::get_unwrap,
        clippy::indexing_slicing,
        clippy::panic,
        clippy::todo,
        clippy::unimplemented,
        clippy::unreachable,
        clippy::unwrap_used
    )
)]

use std::env;
use std::ffi::{OsStr, OsString};
use std::path::PathBuf;

const HOME: &str = "HOME";
const XDG_DATA_HOME: &str = "XDG_DATA_HOME";
const XDG_CACHE_HOME: &str = "XDG_CACHE_HOME";
const LOCAL_APP_DATA: &str = "LOCALAPPDATA";

const APPLE_DATA_LOCAL_UNDER_HOME: &str = "Library/Application Support";
const APPLE_CACHE_UNDER_HOME: &str = "Library/Caches";
const XDG_DATA_UNDER_HOME: &str = ".local/share";
const XDG_CACHE_UNDER_HOME: &str = ".cache";

const UNIX_SEPARATOR: u8 = b'/';
const UNIX_SEPARATOR_STR: &str = "/";
const WINDOWS_SEPARATOR: u8 = b'\\';

const fn is_relative_unix(path: &str) -> bool {
    match path.as_bytes() {
        [first, ..] => *first != UNIX_SEPARATOR,
        [] => false,
    }
}

const _: () = assert!(is_relative_unix(APPLE_DATA_LOCAL_UNDER_HOME));
const _: () = assert!(is_relative_unix(APPLE_CACHE_UNDER_HOME));
const _: () = assert!(is_relative_unix(XDG_DATA_UNDER_HOME));
const _: () = assert!(is_relative_unix(XDG_CACHE_UNDER_HOME));
const _: () = assert!(matches!(UNIX_SEPARATOR_STR.as_bytes(), [UNIX_SEPARATOR]));

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Rule {
    Apple,
    Xdg,
    Windows,
    Unsupported,
}

impl Rule {
    #[cfg(target_os = "windows")]
    pub const HOST: Self = Self::Windows;
    #[cfg(any(target_os = "macos", target_os = "ios"))]
    pub const HOST: Self = Self::Apple;
    #[cfg(target_arch = "wasm32")]
    pub const HOST: Self = Self::Unsupported;
    #[cfg(not(any(
        target_os = "windows",
        target_os = "macos",
        target_os = "ios",
        target_arch = "wasm32"
    )))]
    pub const HOST: Self = Self::Xdg;

    pub fn data_local_dir(self, env: impl Fn(&str) -> Option<OsString>) -> Option<PathBuf> {
        match self {
            Self::Apple => under_home(&env, APPLE_DATA_LOCAL_UNDER_HOME),
            Self::Xdg => xdg(&env, XDG_DATA_HOME, XDG_DATA_UNDER_HOME),
            Self::Windows => local_app_data(&env),
            Self::Unsupported => None,
        }
    }

    pub fn cache_dir(self, env: impl Fn(&str) -> Option<OsString>) -> Option<PathBuf> {
        match self {
            Self::Apple => under_home(&env, APPLE_CACHE_UNDER_HOME),
            Self::Xdg => xdg(&env, XDG_CACHE_HOME, XDG_CACHE_UNDER_HOME),
            Self::Windows => local_app_data(&env),
            Self::Unsupported => None,
        }
    }
}

pub fn data_local_dir() -> Option<PathBuf> {
    Rule::HOST.data_local_dir(process_env)
}

pub fn cache_dir() -> Option<PathBuf> {
    Rule::HOST.cache_dir(process_env)
}

fn process_env(key: &str) -> Option<OsString> {
    env::var_os(key)
}

fn under_home(env: &impl Fn(&str) -> Option<OsString>, relative: &str) -> Option<PathBuf> {
    let mut path = env(HOME).filter(|home| !home.is_empty())?;
    let separated = path.as_encoded_bytes().last() == Some(&UNIX_SEPARATOR);
    let added_len = relative.len() + usize::from(!separated);
    let home_len = path.len();
    path.reserve_exact(added_len);
    if !separated {
        path.push(UNIX_SEPARATOR_STR);
    }
    path.push(relative);
    assert_eq!(path.len(), home_len + added_len);
    Some(PathBuf::from(path))
}

fn xdg(env: &impl Fn(&str) -> Option<OsString>, variable: &str, relative: &str) -> Option<PathBuf> {
    env(variable)
        .filter(|value| is_absolute_unix(value))
        .map(PathBuf::from)
        .or_else(|| under_home(env, relative))
}

fn local_app_data(env: &impl Fn(&str) -> Option<OsString>) -> Option<PathBuf> {
    env(LOCAL_APP_DATA)
        .filter(|value| is_absolute_windows(value))
        .map(PathBuf::from)
}

fn is_absolute_unix(path: &OsStr) -> bool {
    path.as_encoded_bytes().first() == Some(&UNIX_SEPARATOR)
}

fn is_separator_windows(byte: u8) -> bool {
    byte == WINDOWS_SEPARATOR || byte == UNIX_SEPARATOR
}

fn is_absolute_windows(path: &OsStr) -> bool {
    match path.as_encoded_bytes() {
        [drive, b':', separator, ..] => {
            drive.is_ascii_alphabetic() && is_separator_windows(*separator)
        }
        [first, second, rest @ ..]
            if is_separator_windows(*first) && is_separator_windows(*second) =>
        {
            let verbatim_allowed = *first == WINDOWS_SEPARATOR && *second == WINDOWS_SEPARATOR;
            has_windows_root_prefix(verbatim_allowed, rest)
        }
        _ => false,
    }
}

fn has_windows_root_prefix(verbatim_allowed: bool, rest: &[u8]) -> bool {
    match rest {
        [b'?', WINDOWS_SEPARATOR, ..] if verbatim_allowed => true,
        [b'.', separator, ..] if is_separator_windows(*separator) => true,
        _ => {
            let mut components = rest.split(|byte| is_separator_windows(*byte));
            let server = components.next().unwrap_or_default();
            let share = components.next().unwrap_or_default();
            !server.is_empty() && !share.is_empty()
        }
    }
}
