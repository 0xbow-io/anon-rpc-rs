use std::{collections::BTreeMap, fmt::Write as _, path::PathBuf};

use anon_rpc_specifier::Address;

use crate::verify::Verifier;

const NAME: &str = "anon-rpc-specifier";
const ABOUT: &str = "Publish and manage anon-rpc worker specifier contracts (SPEC.md §4)";
const ARGS_MAX: usize = 4096;

const AFTER_HELP: &str = "\
Settings: --rpc-url (else RPC_URL), --chain-id (else CHAIN_ID), PRIVATE_KEY
and ETHERSCAN_API_KEY come from flags, then the environment, then the
--env-file (default ./.env when present).

Exit codes:
  0  success
  2  usage or configuration
  3  resolver check
  4  chain or transaction
  5  verification
  6  git
  1  anything else";

struct Opt {
    long: &'static str,
    value: Option<&'static str>,
    multiple: bool,
    help: &'static str,
}

const fn flag(long: &'static str, help: &'static str) -> Opt {
    Opt {
        long,
        value: None,
        multiple: false,
        help,
    }
}

const fn valued(long: &'static str, value: &'static str, help: &'static str) -> Opt {
    Opt {
        long,
        value: Some(value),
        multiple: false,
        help,
    }
}

const fn repeated(long: &'static str, value: &'static str, help: &'static str) -> Opt {
    Opt {
        long,
        value: Some(value),
        multiple: true,
        help,
    }
}

const GLOBAL: &[Opt] = &[
    flag("json", "Print exactly one JSON object on stdout"),
    valued(
        "rpc-url",
        "URL",
        "The chain's JSON-RPC endpoint [env: RPC_URL]",
    ),
    valued(
        "env-file",
        "PATH",
        "A dotenv file of settings [default: ./.env when present]",
    ),
];

const TX: &[Opt] = &[
    valued(
        "chain-id",
        "ID",
        "The chain the transaction is for [env: CHAIN_ID]",
    ),
    flag(
        "dry-run",
        "Run every check and report the plan without sending anything",
    ),
    valued(
        "from",
        "ADDRESS",
        "The sender of a dry run without PRIVATE_KEY",
    ),
];

const WORKER: &[Opt] = &[
    valued("bundle", "PATH", ""),
    repeated("resolver", "RESOLVER", ""),
    flag("skip-resolver-check", ""),
];

const GITHUB: &[Opt] = &[
    valued("remote", "REMOTE", "[default: origin]"),
    valued("branch", "BRANCH", "[default: keccak]"),
];

const CHECK: &[Opt] = &[
    valued("bundle", "PATH", ""),
    repeated("resolver", "RESOLVER", ""),
    valued(
        "address",
        "SPECIFIER",
        "Check the resolvers of the specifier at this address",
    ),
];

const RENOUNCE: &[Opt] = &[flag(
    "irreversible",
    "Confirm that the specifier can never change again",
)];

const VERIFY: &[Opt] = &[
    valued("tx", "DEPLOY_TX", "The transaction that deployed it"),
    valued(
        "verifier",
        "VERIFIER",
        "[possible values: sourcify, etherscan]",
    ),
    valued(
        "verifier-url",
        "URL",
        "The verifier's API base URL, for a self-hosted instance",
    ),
];

const UPLOAD: &[Opt] = &[flag(
    "dry-run",
    "Report the push without writing or sending anything",
)];

const PUBLISH: &[Opt] = &[
    valued("bundle", "PATH", ""),
    repeated("resolver", "RESOLVER", ""),
    flag(
        "github",
        "Upload the bundle with `upload-github` and add its URL",
    ),
    flag("skip-resolver-check", ""),
    valued(
        "verify",
        "VERIFIER",
        "Verify the deployment's source [possible values: sourcify, etherscan]",
    ),
    valued(
        "verifier-url",
        "URL",
        "The verifier's API base URL, for a self-hosted instance",
    ),
];

struct Spec {
    name: &'static str,
    about: &'static str,
    positionals: &'static [&'static str],
    options: &'static [&'static [Opt]],
}

const COMMANDS: &[Spec] = &[
    Spec {
        name: "hash",
        about: "Print a bundle's keccak256 hash",
        positionals: &["BUNDLE"],
        options: &[],
    },
    Spec {
        name: "check-resolvers",
        about: "Check that each resolver serves the bundle's bytes",
        positionals: &[],
        options: &[CHECK],
    },
    Spec {
        name: "read",
        about: "Print a specifier's hash, resolvers and owner",
        positionals: &["ADDRESS"],
        options: &[],
    },
    Spec {
        name: "deploy",
        about: "Deploy a specifier pinning a bundle",
        positionals: &[],
        options: &[WORKER, TX],
    },
    Spec {
        name: "set-worker",
        about: "Point a specifier at a new bundle and resolvers",
        positionals: &["ADDRESS"],
        options: &[WORKER, TX],
    },
    Spec {
        name: "transfer-ownership",
        about: "Hand a specifier to a new owner",
        positionals: &["ADDRESS", "NEW_OWNER"],
        options: &[TX],
    },
    Spec {
        name: "renounce",
        about: "Freeze a specifier forever by giving up its ownership",
        positionals: &["ADDRESS"],
        options: &[RENOUNCE, TX],
    },
    Spec {
        name: "verify",
        about: "Verify a deployed specifier's source",
        positionals: &["ADDRESS"],
        options: &[VERIFY],
    },
    Spec {
        name: "upload-github",
        about: "Commit a bundle to a content-addressed branch and push it",
        positionals: &["BUNDLE"],
        options: &[GITHUB, UPLOAD],
    },
    Spec {
        name: "publish",
        about: "Upload to GitHub when asked, deploy, then verify when asked",
        positionals: &[],
        options: &[PUBLISH, GITHUB, TX],
    },
];

pub(crate) struct Cli {
    pub(crate) json: bool,
    pub(crate) rpc_url: Option<String>,
    pub(crate) env_file: Option<PathBuf>,
    pub(crate) command: Command,
}

pub(crate) enum Parsed {
    Run(Cli),
    Shown(String),
}

#[derive(Debug)]
pub(crate) struct Usage(pub(crate) String);

pub(crate) enum Command {
    Hash {
        bundle: PathBuf,
    },
    CheckResolvers {
        bundle: Option<PathBuf>,
        resolver: Vec<String>,
        address: Option<Address>,
    },
    Read {
        address: Address,
    },
    Deploy {
        worker: Worker,
        tx: Tx,
    },
    SetWorker {
        address: Address,
        worker: Worker,
        tx: Tx,
    },
    TransferOwnership {
        address: Address,
        new_owner: Address,
        tx: Tx,
    },
    Renounce {
        address: Address,
        irreversible: bool,
        tx: Tx,
    },
    Verify {
        address: Address,
        tx: [u8; 32],
        verifier: Verifier,
        verifier_url: Option<String>,
    },
    UploadGithub {
        bundle: PathBuf,
        github: Github,
        dry_run: bool,
    },
    Publish {
        bundle: PathBuf,
        resolver: Vec<String>,
        github: bool,
        remote: Github,
        skip_resolver_check: bool,
        verify: Option<Verifier>,
        verifier_url: Option<String>,
        tx: Tx,
    },
}

pub(crate) struct Worker {
    pub(crate) bundle: PathBuf,
    pub(crate) resolver: Vec<String>,
    pub(crate) skip_resolver_check: bool,
}

pub(crate) struct Github {
    pub(crate) remote: String,
    pub(crate) branch: String,
}

pub(crate) struct Tx {
    pub(crate) chain_id: Option<u64>,
    pub(crate) dry_run: bool,
    pub(crate) from: Option<Address>,
}

#[derive(Default)]
struct Matches {
    values: BTreeMap<&'static str, Vec<String>>,
    flags: BTreeMap<&'static str, bool>,
    positionals: Vec<String>,
}

fn usage(message: impl Into<String>) -> Usage {
    Usage(message.into())
}

fn find<'s>(sets: &[&'s [Opt]], long: &str) -> Option<&'s Opt> {
    sets.iter()
        .flat_map(|set| set.iter())
        .find(|opt| opt.long == long)
}

fn shown_name(opt: &Opt) -> String {
    match opt.value {
        Some(value) => format!("--{} <{value}>", opt.long),
        None => format!("--{}", opt.long),
    }
}

impl Matches {
    fn record(&mut self, opt: &'static Opt, value: Option<String>) -> Result<(), Usage> {
        let repeated = || {
            usage(format!(
                "the argument '{}' cannot be used multiple times",
                shown_name(opt)
            ))
        };
        match value {
            Some(value) => {
                let values = self.values.entry(opt.long).or_default();
                if !values.is_empty() && !opt.multiple {
                    return Err(repeated());
                }
                values.push(value);
            }
            None => {
                if self.flags.insert(opt.long, true).is_some() {
                    return Err(repeated());
                }
            }
        }
        Ok(())
    }

    fn flag(&self, long: &str) -> bool {
        self.flags.get(long).copied().unwrap_or(false)
    }

    fn value(&self, long: &str) -> Option<String> {
        self.values
            .get(long)
            .and_then(|values| values.first())
            .cloned()
    }

    fn all(&self, long: &str) -> Vec<String> {
        self.values.get(long).cloned().unwrap_or_default()
    }

    fn has(&self, long: &str) -> bool {
        self.flag(long) || self.values.contains_key(long)
    }
}

enum Step {
    Option(&'static Opt, Option<String>),
    Help,
    Version,
    Positional(String),
}

fn step(
    sets: &[&'static [Opt]],
    token: &str,
    rest: &mut std::slice::Iter<'_, String>,
    after_dashes: bool,
) -> Result<Step, Usage> {
    if after_dashes || token == "-" || !token.starts_with('-') {
        return Ok(Step::Positional(token.to_owned()));
    }
    match token {
        "-h" | "--help" => return Ok(Step::Help),
        "-V" | "--version" => return Ok(Step::Version),
        _ => {}
    }
    let Some(long) = token.strip_prefix("--") else {
        return Err(usage(format!("unexpected argument '{token}' found")));
    };
    let (name, inline) = match long.split_once('=') {
        Some((name, value)) => (name, Some(value.to_owned())),
        None => (long, None),
    };
    let opt =
        find(sets, name).ok_or_else(|| usage(format!("unexpected argument '{token}' found")))?;
    let value = match (opt.value, inline) {
        (None, None) => None,
        (None, Some(_)) => {
            return Err(usage(format!("unexpected value for '--{}'", opt.long)));
        }
        (Some(_), Some(value)) => Some(value),
        (Some(_), None) => match rest.next() {
            Some(value) if value == "-" || !value.starts_with('-') => Some(value.clone()),
            _ => {
                return Err(usage(format!(
                    "a value is required for '{}' but none was supplied",
                    shown_name(opt)
                )));
            }
        },
    };
    Ok(Step::Option(opt, value))
}

fn subcommand_sets(spec: &Spec) -> Vec<&'static [Opt]> {
    let mut sets: Vec<&'static [Opt]> = spec.options.to_vec();
    sets.push(GLOBAL);
    sets
}

pub(crate) fn parse(args: &[String]) -> Result<Parsed, Usage> {
    if args.len() > ARGS_MAX {
        return Err(usage(format!("more than {ARGS_MAX} arguments")));
    }
    let mut matches = Matches::default();
    let mut tokens = args.iter();
    let mut spec: Option<&'static Spec> = None;
    let mut after_dashes = false;
    // Bound: each pass takes at least one of the at most ARGS_MAX tokens.
    while let Some(token) = tokens.next() {
        if token == "--" && !after_dashes && spec.is_some() {
            after_dashes = true;
            continue;
        }
        let sets = spec.map_or_else(|| vec![GLOBAL], subcommand_sets);
        match step(&sets, token, &mut tokens, after_dashes)? {
            Step::Option(opt, value) => matches.record(opt, value)?,
            Step::Help => return Ok(Parsed::Shown(help(spec))),
            Step::Version => {
                return Ok(Parsed::Shown(format!(
                    "{NAME} {}\n",
                    env!("CARGO_PKG_VERSION")
                )));
            }
            Step::Positional(word) if spec.is_none() => {
                if word == "help" {
                    return help_command(&mut tokens);
                }
                spec = Some(
                    COMMANDS
                        .iter()
                        .find(|command| command.name == word)
                        .ok_or_else(|| usage(format!("unrecognized subcommand '{word}'")))?,
                );
            }
            Step::Positional(word) => matches.positionals.push(word),
        }
    }
    let spec = spec.ok_or_else(|| {
        usage(format!(
            "'{NAME}' requires a subcommand but one was not provided"
        ))
    })?;
    let command = build(spec, &matches)?;
    Ok(Parsed::Run(Cli {
        json: matches.flag("json"),
        rpc_url: matches.value("rpc-url"),
        env_file: matches.value("env-file").map(PathBuf::from),
        command,
    }))
}

fn help_command(rest: &mut std::slice::Iter<'_, String>) -> Result<Parsed, Usage> {
    let Some(name) = rest.next() else {
        return Ok(Parsed::Shown(help(None)));
    };
    let spec = COMMANDS
        .iter()
        .find(|command| command.name == name.as_str())
        .ok_or_else(|| usage(format!("unrecognized subcommand '{name}'")))?;
    Ok(Parsed::Shown(help(Some(spec))))
}

fn positionals(spec: &Spec, matches: &Matches) -> Result<Vec<String>, Usage> {
    if let Some(extra) = matches.positionals.get(spec.positionals.len()) {
        return Err(usage(format!("unexpected argument '{extra}' found")));
    }
    let missing: Vec<String> = spec
        .positionals
        .iter()
        .skip(matches.positionals.len())
        .map(|name| format!("<{name}>"))
        .collect();
    if !missing.is_empty() {
        return Err(missing_args(&missing));
    }
    Ok(matches.positionals.clone())
}

fn missing_args(missing: &[String]) -> Usage {
    let mut message = String::from("the following required arguments were not provided:");
    for name in missing {
        let _ = write!(message, "\n  {name}");
    }
    usage(message)
}

fn address(text: &str, name: &str) -> Result<Address, Usage> {
    Address::parse(text).ok_or_else(|| {
        usage(format!(
            "invalid value '{text}' for '{name}': invalid address"
        ))
    })
}

fn optional_address(matches: &Matches, long: &str, name: &str) -> Result<Option<Address>, Usage> {
    matches
        .value(long)
        .map(|text| address(&text, name))
        .transpose()
}

fn verifier(text: &str, name: &str) -> Result<Verifier, Usage> {
    Verifier::parse(text).ok_or_else(|| {
        usage(format!(
            "invalid value '{text}' for '{name}'\n  [possible values: sourcify, etherscan]"
        ))
    })
}

fn require(matches: &Matches, needed: &[(&str, &str)]) -> Result<(), Usage> {
    let missing: Vec<String> = needed
        .iter()
        .filter(|(long, _)| !matches.has(long))
        .map(|(long, value)| format!("--{long} <{value}>"))
        .collect();
    if missing.is_empty() {
        Ok(())
    } else {
        Err(missing_args(&missing))
    }
}

fn requires(matches: &Matches, present: &str, needed: &str, shown: &str) -> Result<(), Usage> {
    if matches.has(present) && !matches.has(needed) {
        return Err(missing_args(&[shown.to_owned()]));
    }
    Ok(())
}

fn tx(matches: &Matches) -> Result<Tx, Usage> {
    requires(matches, "from", "dry-run", "--dry-run")?;
    let chain_id = matches
        .value("chain-id")
        .map(|text| {
            text.parse::<u64>()
                .map_err(|e| usage(format!("invalid value '{text}' for '--chain-id <ID>': {e}")))
        })
        .transpose()?;
    Ok(Tx {
        chain_id,
        dry_run: matches.flag("dry-run"),
        from: optional_address(matches, "from", "--from <ADDRESS>")?,
    })
}

fn worker(matches: &Matches) -> Result<Worker, Usage> {
    require(matches, &[("bundle", "PATH"), ("resolver", "RESOLVER")])?;
    Ok(Worker {
        bundle: PathBuf::from(matches.value("bundle").unwrap_or_default()),
        resolver: matches.all("resolver"),
        skip_resolver_check: matches.flag("skip-resolver-check"),
    })
}

fn github(matches: &Matches) -> Github {
    Github {
        remote: matches
            .value("remote")
            .unwrap_or_else(|| "origin".to_owned()),
        branch: matches
            .value("branch")
            .unwrap_or_else(|| "keccak".to_owned()),
    }
}

fn build(spec: &Spec, matches: &Matches) -> Result<Command, Usage> {
    let words = positionals(spec, matches)?;
    let word = |index: usize| words.get(index).cloned().unwrap_or_default();
    let at = |index: usize, name: &str| address(&word(index), name);
    match spec.name {
        "hash" => Ok(Command::Hash {
            bundle: PathBuf::from(word(0)),
        }),
        "check-resolvers" => check_resolvers(matches),
        "read" => Ok(Command::Read {
            address: at(0, "<ADDRESS>")?,
        }),
        "deploy" => Ok(Command::Deploy {
            worker: worker(matches)?,
            tx: tx(matches)?,
        }),
        "set-worker" => Ok(Command::SetWorker {
            address: at(0, "<ADDRESS>")?,
            worker: worker(matches)?,
            tx: tx(matches)?,
        }),
        "transfer-ownership" => Ok(Command::TransferOwnership {
            address: at(0, "<ADDRESS>")?,
            new_owner: at(1, "<NEW_OWNER>")?,
            tx: tx(matches)?,
        }),
        "renounce" => Ok(Command::Renounce {
            address: at(0, "<ADDRESS>")?,
            irreversible: matches.flag("irreversible"),
            tx: tx(matches)?,
        }),
        "verify" => verify(&at(0, "<ADDRESS>")?, matches),
        "upload-github" => Ok(Command::UploadGithub {
            bundle: PathBuf::from(word(0)),
            github: github(matches),
            dry_run: matches.flag("dry-run"),
        }),
        _ => publish(matches),
    }
}

fn check_resolvers(matches: &Matches) -> Result<Command, Usage> {
    match (matches.has("bundle"), matches.has("address")) {
        (true, true) => {
            return Err(usage(
                "the argument '--bundle <PATH>' cannot be used with '--address <SPECIFIER>'",
            ));
        }
        (false, false) => {
            return Err(missing_args(&[
                "<--bundle <PATH>|--address <SPECIFIER>>".to_owned()
            ]));
        }
        _ => {}
    }
    requires(matches, "bundle", "resolver", "--resolver <RESOLVER>")?;
    requires(matches, "resolver", "bundle", "--bundle <PATH>")?;
    Ok(Command::CheckResolvers {
        bundle: matches.value("bundle").map(PathBuf::from),
        resolver: matches.all("resolver"),
        address: optional_address(matches, "address", "--address <SPECIFIER>")?,
    })
}

fn verify(address: &Address, matches: &Matches) -> Result<Command, Usage> {
    require(matches, &[("tx", "DEPLOY_TX"), ("verifier", "VERIFIER")])?;
    let text = matches.value("tx").unwrap_or_default();
    let tx = anon_rpc_specifier::hex::decode_array(&text).ok_or_else(|| {
        usage(format!(
            "invalid value '{text}' for '--tx <DEPLOY_TX>': invalid hash"
        ))
    })?;
    let chosen = matches.value("verifier").unwrap_or_default();
    Ok(Command::Verify {
        address: *address,
        tx,
        verifier: verifier(&chosen, "--verifier <VERIFIER>")?,
        verifier_url: matches.value("verifier-url"),
    })
}

fn publish(matches: &Matches) -> Result<Command, Usage> {
    require(matches, &[("bundle", "PATH")])?;
    requires(matches, "verifier-url", "verify", "--verify <VERIFIER>")?;
    let verify = matches
        .value("verify")
        .map(|text| verifier(&text, "--verify <VERIFIER>"))
        .transpose()?;
    Ok(Command::Publish {
        bundle: PathBuf::from(matches.value("bundle").unwrap_or_default()),
        resolver: matches.all("resolver"),
        github: matches.flag("github"),
        remote: github(matches),
        skip_resolver_check: matches.flag("skip-resolver-check"),
        verify,
        verifier_url: matches.value("verifier-url"),
        tx: tx(matches)?,
    })
}

fn push_options(out: &mut String, sets: &[&[Opt]], version: bool) {
    let version = version.then(|| ("-V, --version".to_owned(), "Print version"));
    let shown: Vec<(String, &str)> = sets
        .iter()
        .flat_map(|set| set.iter())
        .map(|opt| (format!("    {}", shown_name(opt)), opt.help))
        .chain([("-h, --help".to_owned(), "Print help")])
        .chain(version)
        .collect();
    let width = shown.iter().map(|(name, _)| name.len()).max().unwrap_or(0);
    out.push_str("Options:\n");
    for (name, text) in shown {
        let _ = writeln!(out, "  {name:width$}  {text}");
    }
}

fn help(spec: Option<&Spec>) -> String {
    let mut out = String::new();
    let Some(spec) = spec else {
        let _ = write!(
            out,
            "{ABOUT}\n\nUsage: {NAME} [OPTIONS] <COMMAND>\n\nCommands:\n"
        );
        for command in COMMANDS {
            let _ = writeln!(out, "  {:18}  {}", command.name, command.about);
        }
        let _ = writeln!(
            out,
            "  {:18}  Print this message or the help of the given subcommand(s)",
            "help"
        );
        out.push('\n');
        push_options(&mut out, &[GLOBAL], true);
        let _ = write!(out, "\n{AFTER_HELP}\n");
        return out;
    };
    let mut words = String::new();
    for name in spec.positionals {
        let _ = write!(words, " <{name}>");
    }
    let _ = write!(
        out,
        "{}\n\nUsage: {NAME} {} [OPTIONS]{words}\n\n",
        spec.about, spec.name
    );
    push_options(&mut out, &subcommand_sets(spec), false);
    out
}
