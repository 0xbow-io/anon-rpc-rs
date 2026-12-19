use std::path::PathBuf;

use alloy::primitives::{Address, B256};
use clap::{ArgGroup, Args, Parser, Subcommand};

use crate::verify::Verifier;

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

#[derive(Parser)]
#[command(
    name = "anon-rpc-specifier",
    version,
    about = "Publish and manage anon-rpc worker specifier contracts (SPEC.md §4)",
    after_help = AFTER_HELP
)]
pub struct Cli {
    #[arg(help = "Print exactly one JSON object on stdout")]
    #[arg(long, global = true)]
    pub json: bool,
    #[arg(help = "The chain's JSON-RPC endpoint [env: RPC_URL]")]
    #[arg(long, global = true, value_name = "URL")]
    pub rpc_url: Option<String>,
    #[arg(help = "A dotenv file of settings [default: ./.env when present]")]
    #[arg(long, global = true, value_name = "PATH")]
    pub env_file: Option<PathBuf>,
    #[command(subcommand)]
    pub command: Command,
}

#[derive(Subcommand)]
pub enum Command {
    #[command(about = "Print a bundle's keccak256 hash")]
    Hash { bundle: PathBuf },
    #[command(about = "Check that each resolver serves the bundle's bytes")]
    #[command(group(ArgGroup::new("source").required(true).args(["bundle", "address"])))]
    CheckResolvers {
        #[arg(long, value_name = "PATH", requires = "resolver")]
        bundle: Option<PathBuf>,
        #[arg(long = "resolver", value_name = "RESOLVER", requires = "bundle")]
        resolver: Vec<String>,
        #[arg(help = "Check the resolvers of the specifier at this address")]
        #[arg(long, value_name = "SPECIFIER")]
        address: Option<Address>,
    },
    #[command(about = "Print a specifier's hash, resolvers and owner")]
    Read { address: Address },
    #[command(about = "Deploy a specifier pinning a bundle")]
    Deploy {
        #[command(flatten)]
        worker: Worker,
        #[command(flatten)]
        tx: Tx,
    },
    #[command(about = "Point a specifier at a new bundle and resolvers")]
    SetWorker {
        address: Address,
        #[command(flatten)]
        worker: Worker,
        #[command(flatten)]
        tx: Tx,
    },
    #[command(about = "Hand a specifier to a new owner")]
    TransferOwnership {
        address: Address,
        new_owner: Address,
        #[command(flatten)]
        tx: Tx,
    },
    #[command(about = "Freeze a specifier forever by giving up its ownership")]
    Renounce {
        address: Address,
        #[arg(help = "Confirm that the specifier can never change again")]
        #[arg(long)]
        irreversible: bool,
        #[command(flatten)]
        tx: Tx,
    },
    #[command(about = "Verify a deployed specifier's source")]
    Verify {
        address: Address,
        #[arg(help = "The transaction that deployed it")]
        #[arg(long, value_name = "DEPLOY_TX")]
        tx: B256,
        #[arg(long)]
        verifier: Verifier,
        #[arg(help = "The verifier's API base URL, for a self-hosted instance")]
        #[arg(long, value_name = "URL")]
        verifier_url: Option<String>,
    },
    #[command(about = "Commit a bundle to a content-addressed branch and push it")]
    UploadGithub {
        bundle: PathBuf,
        #[command(flatten)]
        github: Github,
        #[arg(help = "Report the push without writing or sending anything")]
        #[arg(long)]
        dry_run: bool,
    },
    #[command(about = "Upload to GitHub when asked, deploy, then verify when asked")]
    Publish {
        #[arg(long, value_name = "PATH")]
        bundle: PathBuf,
        #[arg(long = "resolver", value_name = "RESOLVER")]
        resolver: Vec<String>,
        #[arg(help = "Upload the bundle with `upload-github` and add its URL")]
        #[arg(long)]
        github: bool,
        #[command(flatten)]
        remote: Github,
        #[arg(long)]
        skip_resolver_check: bool,
        #[arg(help = "Verify the deployment's source")]
        #[arg(long, value_name = "VERIFIER")]
        verify: Option<Verifier>,
        #[arg(help = "The verifier's API base URL, for a self-hosted instance")]
        #[arg(long, value_name = "URL", requires = "verify")]
        verifier_url: Option<String>,
        #[command(flatten)]
        tx: Tx,
    },
}

#[derive(Args)]
pub struct Worker {
    #[arg(long, value_name = "PATH")]
    pub bundle: PathBuf,
    #[arg(long = "resolver", value_name = "RESOLVER", required = true)]
    pub resolver: Vec<String>,
    #[arg(long)]
    pub skip_resolver_check: bool,
}

#[derive(Args)]
pub struct Github {
    #[arg(long, default_value = "origin")]
    pub remote: String,
    #[arg(long, default_value = "keccak")]
    pub branch: String,
}

#[derive(Args)]
pub struct Tx {
    #[arg(help = "The chain the transaction is for [env: CHAIN_ID]")]
    #[arg(long, value_name = "ID")]
    pub chain_id: Option<u64>,
    #[arg(help = "Run every check and report the plan without sending anything")]
    #[arg(long)]
    pub dry_run: bool,
    #[arg(help = "The sender of a dry run without PRIVATE_KEY")]
    #[arg(long, value_name = "ADDRESS", requires = "dry_run")]
    pub from: Option<Address>,
}
