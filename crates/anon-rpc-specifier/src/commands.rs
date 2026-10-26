//! Each command: its checks, its transaction or push, and its result.

use std::path::{Path, PathBuf};

use alloy::{
    primitives::{Address, B256},
    rpc::types::TransactionRequest,
    signers::local::PrivateKeySigner,
};
use anon_rpc::specifier;
use serde_json::{Value, json};

use crate::{
    chain::{self, Chain},
    cli::{Command, Github, Tx, Worker},
    config::Env,
    error::{Error, Kind, Result},
    github, hex, resolvers,
    verify::{self, Verifier},
};

/// The settings every command reads.
pub struct Ctx {
    pub env: Env,
    pub rpc_url: Option<String>,
}

impl Ctx {
    fn chain(&self) -> Result<Chain> {
        let url = self
            .env
            .get("RPC_URL", self.rpc_url.as_deref())
            .ok_or_else(|| Error::new(Kind::Config, "RPC_URL is not set (or pass --rpc-url)"))?;
        Chain::new(&url)
    }

    fn signer(&self) -> Result<Option<PrivateKeySigner>> {
        self.env
            .get("PRIVATE_KEY", None)
            .map(|key| {
                key.parse()
                    .map_err(|_| Error::new(Kind::Config, "PRIVATE_KEY is not a valid private key"))
            })
            .transpose()
    }

    /// The chain and sender of a state-changing command, after the checks
    /// that run before any transaction: the settings, and the chain id.
    async fn sender(&self, tx: &Tx) -> Result<Sender> {
        let chain_id = match tx.chain_id {
            Some(id) => id,
            None => self
                .env
                .get("CHAIN_ID", None)
                .ok_or_else(|| Error::new(Kind::Config, "--chain-id (or CHAIN_ID) is required"))?
                .parse()
                .map_err(|_| Error::new(Kind::Config, "CHAIN_ID is not a number"))?,
        };
        let chain = self.chain()?;
        let signer = self.signer()?;
        let address = match (&signer, tx.from) {
            (Some(signer), Some(from)) if signer.address() != from => {
                return Err(Error::new(
                    Kind::Config,
                    "--from is not PRIVATE_KEY's address",
                ));
            }
            (Some(signer), _) => signer.address(),
            (None, Some(from)) => from,
            (None, None) if tx.dry_run => {
                return Err(Error::new(
                    Kind::Config,
                    "set PRIVATE_KEY or pass --from to name the sender",
                ));
            }
            (None, None) => return Err(Error::new(Kind::Config, "PRIVATE_KEY is not set")),
        };
        chain.require_chain_id(chain_id).await?;
        Ok(Sender {
            chain,
            chain_id,
            address,
            signer: signer.filter(|_| !tx.dry_run),
        })
    }
}

/// Who sends a transaction, and on which chain. Without a signer, nothing is
/// sent.
struct Sender {
    chain: Chain,
    chain_id: u64,
    address: Address,
    signer: Option<PrivateKeySigner>,
}

enum Outcome {
    /// A dry run's plan.
    Planned(Value),
    /// The transaction hash and the contract a creation made.
    Sent(B256, Option<Address>),
}

impl Sender {
    /// Estimate `tx` and check that the balance covers it, then send it
    /// with the signer, or return the plan in a dry run.
    async fn execute(&self, tx: TransactionRequest) -> Result<Outcome> {
        let (tx, plan) = self.chain.plan(self.address, tx).await?;
        match &self.signer {
            None => Ok(Outcome::Planned(plan)),
            Some(signer) => {
                let (hash, contract) = self.chain.send(signer, tx).await?;
                Ok(Outcome::Sent(hash, contract))
            }
        }
    }

    fn dry_run(&self, mut result: Value, plan: Value, deferred: Vec<String>) -> Value {
        result["dryRun"] = json!(true);
        result["chainId"] = json!(self.chain_id);
        result["sender"] = json!(self.address.to_string());
        result["transaction"] = plan;
        result["deferred"] = json!(deferred);
        result
    }
}

fn read_bundle(path: &Path) -> Result<(Vec<u8>, [u8; 32])> {
    let bytes = std::fs::read(path)
        .map_err(|e| Error::new(Kind::Io, format!("read {}: {e}", path.display())))?;
    let hash = specifier::keccak256(&bytes);
    Ok((bytes, hash))
}

fn readback(message: String, address: Address, hash: B256) -> Error {
    Error::new(Kind::Readback, message).with_result(json!({
        "address": address.to_string(),
        "transaction": hash.to_string(),
    }))
}

/// Fail unless the specifier at `address` pins `hash` at `resolvers`.
async fn read_back_worker(
    chain: &Chain,
    address: Address,
    tx: B256,
    hash: [u8; 32],
    resolvers: &[String],
) -> Result<()> {
    let pinned = chain.specifier(address).await?;
    if pinned.hash != hash || pinned.resolvers != resolvers {
        return Err(readback(
            format!(
                "read-back mismatch: {address} pins {} at {:?}, not {} at {resolvers:?}",
                hex(&pinned.hash),
                pinned.resolvers,
                hex(&hash),
            ),
            address,
            tx,
        ));
    }
    Ok(())
}

async fn read_back_owner(chain: &Chain, address: Address, tx: B256, owner: Address) -> Result<()> {
    let actual = chain.owner(address).await?;
    if actual != owner {
        return Err(readback(
            format!("read-back mismatch: {address} is owned by {actual}, not {owner}"),
            address,
            tx,
        ));
    }
    Ok(())
}

/// Check `resolvers` against `hash`, and defer those in `pending`, which
/// await their upload.
async fn check_resolvers(
    hash: [u8; 32],
    resolvers: &[String],
    skip: bool,
    pending: &[String],
    deferred: &mut Vec<String>,
) -> Result<Value> {
    if skip {
        return Ok(json!("skipped"));
    }
    let ready: Vec<String> = resolvers
        .iter()
        .filter(|resolver| !pending.contains(resolver))
        .cloned()
        .collect();
    deferred.extend(
        pending
            .iter()
            .map(|resolver| format!("resolver check: {resolver}")),
    );
    Ok(json!(resolvers::check(hash, &ready).await?))
}

pub async fn run(ctx: &Ctx, command: Command) -> Result<Value> {
    match command {
        Command::Hash { bundle } => {
            let (bytes, hash) = read_bundle(&bundle)?;
            Ok(json!({ "hash": hex(&hash), "bytes": bytes.len() }))
        }
        Command::CheckResolvers {
            bundle,
            resolver,
            address,
        } => {
            let (hash, resolvers, address) = match (bundle, address) {
                (Some(bundle), _) => (read_bundle(&bundle)?.1, resolver, None),
                (None, Some(address)) => {
                    let pinned = ctx.chain()?.specifier(address).await?;
                    (pinned.hash, pinned.resolvers, Some(address.to_string()))
                }
                (None, None) => unreachable!("clap requires --bundle or --address"),
            };
            let verdicts = resolvers::check(hash, &resolvers).await?;
            let mut result = json!({ "hash": hex(&hash), "resolvers": verdicts });
            if let Some(address) = address {
                result["address"] = json!(address);
            }
            Ok(result)
        }
        Command::Read { address } => {
            let chain = ctx.chain()?;
            let pinned = chain.specifier(address).await?;
            let owner = chain.owner(address).await?;
            Ok(json!({
                "address": address.to_string(),
                "hash": hex(&pinned.hash),
                "resolvers": pinned.resolvers,
                "owner": owner.to_string(),
            }))
        }
        Command::Deploy { worker, tx } => {
            let sender = ctx.sender(&tx).await?;
            let (_, hash) = read_bundle(&worker.bundle)?;
            deploy(
                &sender,
                hash,
                worker.resolver,
                worker.skip_resolver_check,
                &[],
            )
            .await
        }
        Command::SetWorker {
            address,
            worker,
            tx,
        } => set_worker(ctx, address, worker, tx).await,
        Command::TransferOwnership {
            address,
            new_owner,
            tx,
        } => {
            if new_owner == Address::ZERO {
                return Err(Error::new(
                    Kind::Usage,
                    "refusing to transfer ownership to the zero address; use renounce --irreversible",
                ));
            }
            let sender = ctx.sender(&tx).await?;
            change_owner(
                &sender,
                address,
                new_owner,
                chain::transfer_ownership(address, new_owner),
            )
            .await
        }
        Command::Renounce {
            address,
            irreversible,
            tx,
        } => {
            if !irreversible {
                return Err(Error::new(
                    Kind::Usage,
                    "renounce freezes the specifier forever; pass --irreversible to confirm",
                ));
            }
            let sender = ctx.sender(&tx).await?;
            change_owner(
                &sender,
                address,
                Address::ZERO,
                chain::renounce_ownership(address),
            )
            .await
        }
        Command::Verify {
            address,
            tx,
            verifier,
            verifier_url,
        } => {
            let key = ctx.env.get("ETHERSCAN_API_KEY", None);
            verify::verify(
                &ctx.chain()?,
                address,
                tx,
                verifier,
                verifier_url.as_deref(),
                key.as_deref(),
            )
            .await
        }
        Command::UploadGithub {
            bundle,
            github,
            dry_run,
        } => {
            let (bytes, hash) = read_bundle(&bundle)?;
            github::upload(&bytes, hash, &github.remote, &github.branch, dry_run)
        }
        Command::Publish {
            bundle,
            resolver,
            github,
            remote,
            skip_resolver_check,
            verify,
            verifier_url,
            tx,
        } => {
            publish(
                ctx,
                Publish {
                    bundle,
                    resolvers: resolver,
                    github: github.then_some(remote),
                    skip_resolver_check,
                    verify: verify.map(|verifier| (verifier, verifier_url)),
                },
                tx,
            )
            .await
        }
    }
}

async fn deploy(
    sender: &Sender,
    hash: [u8; 32],
    resolvers: Vec<String>,
    skip_resolver_check: bool,
    pending: &[String],
) -> Result<Value> {
    let mut deferred = Vec::new();
    let check = check_resolvers(
        hash,
        &resolvers,
        skip_resolver_check,
        pending,
        &mut deferred,
    )
    .await?;
    let mut result = json!({
        "hash": hex(&hash),
        "resolvers": resolvers,
        "resolverCheck": check,
    });
    match sender
        .execute(chain::deployment(B256::from(hash), &resolvers))
        .await?
    {
        Outcome::Planned(plan) => {
            deferred.push("read-back".to_owned());
            Ok(sender.dry_run(result, plan, deferred))
        }
        Outcome::Sent(tx, contract) => {
            let address = contract.ok_or_else(|| {
                Error::new(Kind::Transaction, format!("{tx} created no contract"))
                    .with_result(json!({ "transaction": tx.to_string() }))
            })?;
            read_back_worker(&sender.chain, address, tx, hash, &resolvers).await?;
            read_back_owner(&sender.chain, address, tx, sender.address).await?;
            result["address"] = json!(address.to_string());
            result["transaction"] = json!(tx.to_string());
            result["chainId"] = json!(sender.chain_id);
            result["owner"] = json!(sender.address.to_string());
            Ok(result)
        }
    }
}

async fn set_worker(ctx: &Ctx, address: Address, worker: Worker, tx: Tx) -> Result<Value> {
    let sender = ctx.sender(&tx).await?;
    let (_, hash) = read_bundle(&worker.bundle)?;
    let mut deferred = Vec::new();
    let check = check_resolvers(
        hash,
        &worker.resolver,
        worker.skip_resolver_check,
        &[],
        &mut deferred,
    )
    .await?;
    let mut result = json!({
        "address": address.to_string(),
        "hash": hex(&hash),
        "resolvers": worker.resolver,
        "resolverCheck": check,
    });
    match sender
        .execute(chain::set_worker(
            address,
            B256::from(hash),
            &worker.resolver,
        ))
        .await?
    {
        Outcome::Planned(plan) => {
            deferred.push("read-back".to_owned());
            Ok(sender.dry_run(result, plan, deferred))
        }
        Outcome::Sent(tx, _) => {
            read_back_worker(&sender.chain, address, tx, hash, &worker.resolver).await?;
            result["transaction"] = json!(tx.to_string());
            Ok(result)
        }
    }
}

async fn change_owner(
    sender: &Sender,
    address: Address,
    owner: Address,
    tx: TransactionRequest,
) -> Result<Value> {
    let result = json!({ "address": address.to_string(), "owner": owner.to_string() });
    match sender.execute(tx).await? {
        Outcome::Planned(plan) => Ok(sender.dry_run(result, plan, vec!["read-back".to_owned()])),
        Outcome::Sent(tx, _) => {
            read_back_owner(&sender.chain, address, tx, owner).await?;
            let mut result = result;
            result["transaction"] = json!(tx.to_string());
            Ok(result)
        }
    }
}

struct Publish {
    bundle: PathBuf,
    resolvers: Vec<String>,
    github: Option<Github>,
    skip_resolver_check: bool,
    verify: Option<(Verifier, Option<String>)>,
}

async fn publish(ctx: &Ctx, publish: Publish, tx: Tx) -> Result<Value> {
    if publish.resolvers.is_empty() && publish.github.is_none() {
        return Err(Error::new(Kind::Usage, "pass --resolver or --github"));
    }
    let key = ctx.env.get("ETHERSCAN_API_KEY", None);
    if let Some((Verifier::Etherscan, _)) = publish.verify
        && key.is_none()
    {
        return Err(Error::new(Kind::Config, "ETHERSCAN_API_KEY is not set"));
    }
    let sender = ctx.sender(&tx).await?;
    let (bytes, hash) = read_bundle(&publish.bundle)?;
    let mut resolvers = publish.resolvers;
    let mut pending = Vec::new();
    let mut result = json!({});
    if let Some(github) = &publish.github {
        let upload = github::upload(&bytes, hash, &github.remote, &github.branch, tx.dry_run)?;
        let url = upload["url"]
            .as_str()
            .expect("an upload has a URL")
            .to_owned();
        if tx.dry_run && upload["alreadyPresent"] != json!(true) {
            pending.push(url.clone());
        }
        if !resolvers.contains(&url) {
            resolvers.push(url);
        }
        result["upload"] = upload;
    }
    let with_upload = |error: Error, result: &Value| {
        let mut partial = error.result.clone().unwrap_or_else(|| json!({}));
        if let Some(upload) = result.get("upload") {
            partial["upload"] = upload.clone();
        }
        Error {
            result: Some(partial),
            ..error
        }
    };
    let deployment = deploy(
        &sender,
        hash,
        resolvers,
        publish.skip_resolver_check,
        &pending,
    )
    .await
    .map_err(|error| with_upload(error, &result))?;
    if tx.dry_run {
        let mut deferred = deployment["deferred"]
            .as_array()
            .cloned()
            .unwrap_or_default();
        if publish.verify.is_some() {
            deferred.push(json!("verification"));
        }
        result["dryRun"] = json!(true);
        result["deployment"] = deployment;
        result["deferred"] = json!(deferred);
        return Ok(result);
    }
    result["deployment"] = deployment;
    if let Some((verifier, url)) = publish.verify {
        let address = result["deployment"]["address"]
            .as_str()
            .and_then(|a| a.parse().ok())
            .expect("a deployment has an address");
        let transaction = result["deployment"]["transaction"]
            .as_str()
            .and_then(|t| t.parse().ok())
            .expect("a deployment has a transaction");
        let verification = verify::verify(
            &sender.chain,
            address,
            transaction,
            verifier,
            url.as_deref(),
            key.as_deref(),
        )
        .await
        .map_err(|error| Error {
            kind: Kind::Verification,
            result: Some(result.clone()),
            ..error
        })?;
        result["verification"] = verification;
    }
    Ok(result)
}
