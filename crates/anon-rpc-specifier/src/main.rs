//! `anon-rpc-specifier`: publish and manage SPEC.md §4 worker specifier
//! contracts. Every command runs unattended; with `--json`, stdout carries
//! exactly one JSON object.

#![forbid(unsafe_code)]

mod chain;
mod cli;
mod commands;
mod config;
mod error;
mod github;
mod http;
mod resolvers;
mod verify;

use std::process::ExitCode;

use clap::{Parser as _, error::ErrorKind};
use serde_json::{Value, json};

use crate::{
    cli::Cli,
    commands::Ctx,
    config::Env,
    error::{Error, Kind},
};

/// `bytes` as `0x`-prefixed lowercase hex.
pub fn hex(bytes: &[u8]) -> String {
    format!("0x{}", alloy::hex::encode(bytes))
}

fn main() -> ExitCode {
    let cli = match Cli::try_parse() {
        Ok(cli) => cli,
        Err(error)
            if matches!(
                error.kind(),
                ErrorKind::DisplayHelp | ErrorKind::DisplayVersion
            ) =>
        {
            let _ = error.print();
            return ExitCode::SUCCESS;
        }
        Err(error) => {
            if std::env::args_os().any(|arg| arg == "--json") {
                let message = error.render().to_string();
                let message = message.trim().trim_start_matches("error: ");
                report(true, Err(Error::new(Kind::Usage, message)), &[]);
            } else {
                let _ = error.print();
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
    let outcome = match env {
        Ok(env) => {
            let ctx = Ctx {
                env,
                rpc_url: cli.rpc_url,
            };
            tokio::runtime::Builder::new_multi_thread()
                .enable_all()
                .build()
                .expect("a Tokio runtime")
                .block_on(commands::run(&ctx, cli.command))
        }
        Err(error) => Err(error),
    };
    report(cli.json, outcome, &secrets)
}

/// Print `outcome` and return its exit code. No output contains a value of
/// `secrets`.
fn report(json: bool, outcome: Result<Value, Error>, secrets: &[String]) -> ExitCode {
    let redact = |text: String| redact(text, secrets);
    match outcome {
        Ok(result) if json => {
            println!("{}", redact(result.to_string()));
            ExitCode::SUCCESS
        }
        Ok(result) => {
            print!("{}", redact(render(&result, 0)));
            ExitCode::SUCCESS
        }
        Err(error) => {
            if json {
                let mut out = json!({
                    "error": { "kind": error.kind.as_str(), "message": error.message },
                });
                if let Some(result) = &error.result {
                    out["result"] = result.clone();
                }
                println!("{}", redact(out.to_string()));
            } else {
                if let Some(result) = &error.result {
                    print!("{}", redact(render(result, 0)));
                }
                eprintln!("error: {}", redact(error.message.clone()));
            }
            ExitCode::from(error.kind.exit_code())
        }
    }
}

/// `text` with every secret, and a private key's bare hex, replaced.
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

/// `value` as indented `key: value` lines.
fn render(value: &Value, indent: usize) -> String {
    let pad = "  ".repeat(indent);
    let scalar = |value: &Value| match value {
        Value::String(s) => s.clone(),
        other => other.to_string(),
    };
    let mut out = String::new();
    match value {
        Value::Object(map) => {
            for (key, value) in map {
                match value {
                    Value::Object(_) | Value::Array(_) => {
                        out.push_str(&format!("{pad}{key}:\n{}", render(value, indent + 1)));
                    }
                    _ => out.push_str(&format!("{pad}{key}: {}\n", scalar(value))),
                }
            }
        }
        Value::Array(items) => {
            for item in items {
                match item {
                    Value::Object(_) | Value::Array(_) => {
                        out.push_str(&format!("{pad}-\n{}", render(item, indent + 1)));
                    }
                    _ => out.push_str(&format!("{pad}- {}\n", scalar(item))),
                }
            }
        }
        _ => out.push_str(&format!("{pad}{}\n", scalar(value))),
    }
    out
}
