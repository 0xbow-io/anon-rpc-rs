//! Each command: its checks, its transaction or push, and its result.

use std::path::Path;

use alloy::{
    primitives::{Address, B256},
    rpc::types::TransactionRequest,
    signers::local::PrivateKeySigner,
};
use anon_rpc::specifier;
use serde_json::{Value, json};

use crate::{
    chain::{self, Chain},
    cli::{Command, Tx, Worker},
    config::Env,
    error::{Error, Kind, Result},
    hex, resolvers,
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
    /// that need no transaction: the settings, and the chain id.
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
    /// Estimate `tx` and check the balance covers it, then send it unless
    /// this is a dry run.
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

/// Check `resolvers` against `hash`, unless `skip`.
async fn check_resolvers(hash: [u8; 32], resolvers: &[String], skip: bool) -> Result<Value> {
    if skip {
        return Ok(json!("skipped"));
    }
    Ok(json!(resolvers::check(hash, resolvers).await?))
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
            deploy(&sender, hash, worker.resolver, worker.skip_resolver_check).await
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
    }
}

async fn deploy(
    sender: &Sender,
    hash: [u8; 32],
    resolvers: Vec<String>,
    skip_resolver_check: bool,
) -> Result<Value> {
    let check = check_resolvers(hash, &resolvers, skip_resolver_check).await?;
    let mut result = json!({
        "hash": hex(&hash),
        "resolvers": resolvers,
        "resolverCheck": check,
    });
    match sender
        .execute(chain::deployment(B256::from(hash), &resolvers))
        .await?
    {
        Outcome::Planned(plan) => Ok(sender.dry_run(result, plan, vec!["read-back".to_owned()])),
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
    let check = check_resolvers(hash, &worker.resolver, worker.skip_resolver_check).await?;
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
        Outcome::Planned(plan) => Ok(sender.dry_run(result, plan, vec!["read-back".to_owned()])),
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
