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
        clippy::unwrap_used,
    )
)]
#![forbid(unsafe_code)]

mod chain;
mod cli;
mod commands;
mod config;
mod error;
mod exec;
mod github;
mod http;
mod resolvers;
mod verify;

use std::{fmt::Write as _, process::ExitCode, sync::Arc};

use json::{Value, json};
use poll_loop::{Net, Runtime, RuntimeConfig};

use crate::{
    cli::Parsed,
    commands::Ctx,
    config::Env,
    error::{Error, Kind},
};

pub(crate) fn insert(object: &mut Value, key: &str, value: Value) {
    assert!(object.is_object(), "a command result is a JSON object");
    if let Value::Object(map) = object {
        map.insert(key.to_owned(), value);
    }
}

pub(crate) fn hex(bytes: &[u8]) -> String {
    anon_rpc_specifier::hex::prefixed(bytes)
}

fn arguments() -> Result<Vec<String>, cli::Usage> {
    std::env::args_os()
        .skip(1)
        .map(|arg| {
            arg.into_string().map_err(|_| {
                cli::Usage("invalid UTF-8 was detected in one or more arguments".to_owned())
            })
        })
        .collect()
}

fn main() -> ExitCode {
    let parsed = arguments().and_then(|args| cli::parse(&args));
    let cli = match parsed {
        Ok(Parsed::Run(cli)) => cli,
        Ok(Parsed::Shown(text)) => {
            print!("{text}");
            return ExitCode::SUCCESS;
        }
        Err(cli::Usage(message)) => {
            if std::env::args_os().any(|arg| arg == "--json") {
                report(true, Err(Error::new(Kind::Usage, message)), &[]);
            } else {
                eprintln!("error: {message}\n\nFor more information, try '--help'.");
            }
            return ExitCode::from(Kind::Usage.exit_code());
        }
    };
    let env = Env::load(cli.env_file.as_deref());
    let secrets: Vec<String> = ["PRIVATE_KEY", "ETHERSCAN_API_KEY"]
        .iter()
        .filter_map(|name| match &env {
            Ok(env) => env.get(name, None),
            Err(_) => std::env::var(name).ok(),
        })
        .collect();
    let outcome = env.and_then(|env| run(env, cli.rpc_url, cli.command));
    report(cli.json, outcome, &secrets)
}

fn run(env: Env, rpc_url: Option<String>, command: cli::Command) -> Result<Value, Error> {
    let runtime = Runtime::start(RuntimeConfig {
        name: "anon-rpc-specifier-net".to_owned(),
        storage_dir: None,
    })
    .map_err(|e| Error::new(Kind::Io, format!("start the network loop: {e}")))?;
    let net: Arc<dyn Net> = Arc::new(runtime.clone());
    let ctx = Ctx { env, rpc_url, net };
    let outcome = exec::block_on(commands::run(&ctx, command));
    runtime.shutdown();
    outcome
}

fn report(json: bool, outcome: Result<Value, Error>, secrets: &[String]) -> ExitCode {
    let redact = |text: String| redact(text, secrets);
    match outcome {
        Ok(result) if json => {
            println!("{}", redact(result.to_string()));
            ExitCode::SUCCESS
        }
        Ok(result) => {
            print!("{}", redact(render(&result)));
            ExitCode::SUCCESS
        }
        Err(error) => {
            if json {
                let mut out = json!({
                    "error": { "kind": error.kind.as_str(), "message": error.message },
                });
                if let Some(result) = &error.result {
                    insert(&mut out, "result", result.clone());
                }
                println!("{}", redact(out.to_string()));
            } else {
                if let Some(result) = &error.result {
                    print!("{}", redact(render(result)));
                }
                eprintln!("error: {}", redact(error.message.clone()));
            }
            ExitCode::from(error.kind.exit_code())
        }
    }
}

fn redact(mut text: String, secrets: &[String]) -> String {
    for secret in secrets {
        for form in [secret.as_str(), secret.trim_start_matches("0x")] {
            if !form.is_empty() {
                text = text.replace(form, "<redacted>");
            }
        }
    }
    text
}

fn members(value: &Value) -> std::vec::IntoIter<(Option<&str>, &Value)> {
    let members: Vec<_> = match value {
        Value::Object(map) => map
            .iter()
            .map(|(key, item)| (Some(key.as_str()), item))
            .collect(),
        Value::Array(items) => items.iter().map(|item| (None, item)).collect(),
        _ => Vec::new(),
    };
    members.into_iter()
}

fn render(value: &Value) -> String {
    let scalar = |value: &Value| match value {
        Value::String(s) => s.clone(),
        other => other.to_string(),
    };
    if !matches!(value, Value::Object(_) | Value::Array(_)) {
        return format!("{}\n", scalar(value));
    }
    let mut out = String::new();
    let mut open = vec![members(value)];
    // Bound: each pass writes one line of the finite value or closes one of its containers.
    while let Some(top) = open.last_mut() {
        let Some((key, item)) = top.next() else {
            open.pop();
            continue;
        };
        let pad = "  ".repeat(open.len() - 1);
        let label = key.map_or_else(|| "-".to_owned(), |key| format!("{key}:"));
        if matches!(item, Value::Object(_) | Value::Array(_)) {
            let _ = writeln!(out, "{pad}{label}");
            open.push(members(item));
        } else {
            let _ = writeln!(out, "{pad}{label} {}", scalar(item));
        }
    }
    out
}
