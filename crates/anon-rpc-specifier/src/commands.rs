use std::path::{Path, PathBuf};

use std::sync::Arc;

use anon_rpc_specifier::{Address, tx};
use ecc_k256::SecretKey;
use json::{Value, json};
use poll_loop::Net;

use crate::{
    chain::{self, Call, Chain},
    cli::{Command, Github, Tx, Worker},
    config::Env,
    error::{Error, Kind, Result},
    github, hex, insert, resolvers,
    verify::{self, Verifier},
};

pub(crate) struct Ctx {
    pub(crate) env: Env,
    pub(crate) rpc_url: Option<String>,
    pub(crate) net: Arc<dyn Net>,
}

impl Ctx {
    fn chain(&self) -> Result<Chain> {
        let url = self
            .env
            .get("RPC_URL", self.rpc_url.as_deref())
            .ok_or_else(|| Error::new(Kind::Config, "RPC_URL is not set (or pass --rpc-url)"))?;
        Chain::new(self.net.clone(), &url)
    }

    fn signer(&self) -> Result<Option<SecretKey>> {
        self.env
            .get("PRIVATE_KEY", None)
            .map(|key| {
                tx::parse_private_key(&key).ok_or_else(|| {
                    Error::new(Kind::Config, "PRIVATE_KEY is not a valid private key")
                })
            })
            .transpose()
    }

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
        let address = match (signer.as_ref().map(tx::address_of), tx.from) {
            (Some(signer), Some(from)) if signer != from => {
                return Err(Error::new(
                    Kind::Config,
                    "--from is not PRIVATE_KEY's address",
                ));
            }
            (Some(signer), _) => signer,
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

struct Sender {
    chain: Chain,
    chain_id: u64,
    address: Address,
    signer: Option<SecretKey>,
}

enum Outcome {
    Planned(Value),
    Sent([u8; 32], Option<Address>),
}

impl Sender {
    async fn execute(&self, call: Call) -> Result<Outcome> {
        let (planned, plan) = self.chain.plan(self.address, call).await?;
        match &self.signer {
            None => Ok(Outcome::Planned(plan)),
            Some(signer) => {
                let (hash, contract) = self.chain.send(signer, &planned).await?;
                Ok(Outcome::Sent(hash, contract))
            }
        }
    }

    fn dry_run(&self, mut result: Value, plan: Value, deferred: &[String]) -> Value {
        insert(&mut result, "dryRun", json!(true));
        insert(&mut result, "chainId", json!(self.chain_id));
        insert(&mut result, "sender", json!(self.address.to_string()));
        insert(&mut result, "transaction", plan);
        insert(&mut result, "deferred", json!(deferred));
        result
    }
}

fn read_bundle(path: &Path) -> Result<(Vec<u8>, [u8; 32])> {
    let bytes = std::fs::read(path)
        .map_err(|e| Error::new(Kind::Io, format!("read {}: {e}", path.display())))?;
    let hash = anon_rpc_specifier::keccak256(&bytes);
    Ok((bytes, hash))
}

fn readback(message: String, address: Address, hash: [u8; 32]) -> Error {
    Error::new(Kind::Readback, message).with_result(json!({
        "address": address.to_string(),
        "transaction": hex(&hash),
    }))
}

async fn read_back_worker(
    chain: &Chain,
    address: Address,
    tx: [u8; 32],
    hash: [u8; 32],
    resolvers: &[String],
) -> Result<()> {
    let pinned = chain.specifier(&address).await?;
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

async fn read_back_owner(
    chain: &Chain,
    address: Address,
    tx: [u8; 32],
    owner: Address,
) -> Result<()> {
    let actual = chain.owner(&address).await?;
    if actual != owner {
        return Err(readback(
            format!("read-back mismatch: {address} is owned by {actual}, not {owner}"),
            address,
            tx,
        ));
    }
    Ok(())
}

async fn check_resolvers(
    net: &Arc<dyn Net>,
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
    Ok(json!(resolvers::check(net, hash, &ready).await?))
}

pub(crate) async fn run(ctx: &Ctx, command: Command) -> Result<Value> {
    match command {
        Command::Hash { bundle } => {
            let (bytes, hash) = read_bundle(&bundle)?;
            Ok(json!({ "hash": hex(&hash), "bytes": bytes.len() }))
        }
        Command::CheckResolvers {
            bundle,
            resolver,
            address,
        } => check(ctx, bundle, resolver, address).await,
        Command::Read { address } => read(ctx, address).await,
        Command::Deploy { worker, tx } => deploy_worker(ctx, worker, tx).await,
        Command::SetWorker {
            address,
            worker,
            tx,
        } => set_worker(ctx, address, worker, tx).await,
        Command::TransferOwnership {
            address,
            new_owner,
            tx,
        } => transfer_ownership(ctx, address, new_owner, tx).await,
        Command::Renounce {
            address,
            irreversible,
            tx,
        } => renounce(ctx, address, irreversible, tx).await,
        Command::Verify {
            address,
            tx,
            verifier,
            verifier_url,
        } => {
            let key = ctx.env.get("ETHERSCAN_API_KEY", None);
            let chain = ctx.chain()?;
            let url = verifier_url.as_deref();
            verify::verify(&chain, address, tx, verifier, url, key.as_deref()).await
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
            let publish_args = Publish {
                bundle,
                resolvers: resolver,
                github: github.then_some(remote),
                skip_resolver_check,
                verify: verify.map(|verifier| (verifier, verifier_url)),
            };
            publish(ctx, publish_args, tx).await
        }
    }
}

async fn deploy_worker(ctx: &Ctx, worker: Worker, tx: Tx) -> Result<Value> {
    let sender = ctx.sender(&tx).await?;
    let (_, hash) = read_bundle(&worker.bundle)?;
    let skip = worker.skip_resolver_check;
    deploy(&sender, hash, worker.resolver, skip, &[]).await
}

async fn check(
    ctx: &Ctx,
    bundle: Option<PathBuf>,
    resolver: Vec<String>,
    address: Option<Address>,
) -> Result<Value> {
    let (hash, resolvers, address) = match (bundle, address) {
        (Some(bundle), _) => (read_bundle(&bundle)?.1, resolver, None),
        (None, Some(address)) => {
            let pinned = ctx.chain()?.specifier(&address).await?;
            (pinned.hash, pinned.resolvers, Some(address.to_string()))
        }
        (None, None) => {
            return Err(Error::new(Kind::Usage, "pass --bundle or --address"));
        }
    };
    let verdicts = resolvers::check(&ctx.net, hash, &resolvers).await?;
    let mut result = json!({ "hash": hex(&hash), "resolvers": verdicts });
    if let Some(address) = address {
        insert(&mut result, "address", json!(address));
    }
    Ok(result)
}

async fn read(ctx: &Ctx, address: Address) -> Result<Value> {
    let chain = ctx.chain()?;
    let pinned = chain.specifier(&address).await?;
    let owner = chain.owner(&address).await?;
    Ok(json!({
        "address": address.to_string(),
        "hash": hex(&pinned.hash),
        "resolvers": pinned.resolvers,
        "owner": owner.to_string(),
    }))
}

async fn transfer_ownership(
    ctx: &Ctx,
    address: Address,
    new_owner: Address,
    tx: Tx,
) -> Result<Value> {
    if new_owner == Address::ZERO {
        return Err(Error::new(
            Kind::Usage,
            "refusing to transfer ownership to the zero address; use renounce --irreversible",
        ));
    }
    let sender = ctx.sender(&tx).await?;
    let call = chain::transfer_ownership(address, &new_owner);
    change_owner(&sender, address, new_owner, call).await
}

async fn renounce(ctx: &Ctx, address: Address, irreversible: bool, tx: Tx) -> Result<Value> {
    if !irreversible {
        return Err(Error::new(
            Kind::Usage,
            "renounce freezes the specifier forever; pass --irreversible to confirm",
        ));
    }
    let sender = ctx.sender(&tx).await?;
    let call = chain::renounce_ownership(address);
    change_owner(&sender, address, Address::ZERO, call).await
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
        sender.chain.net(),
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
        .execute(chain::deployment(&hash, &resolvers)?)
        .await?
    {
        Outcome::Planned(plan) => {
            deferred.push("read-back".to_owned());
            Ok(sender.dry_run(result, plan, &deferred))
        }
        Outcome::Sent(tx, contract) => {
            let address = contract.ok_or_else(|| {
                Error::new(
                    Kind::Transaction,
                    format!("{} created no contract", hex(&tx)),
                )
                .with_result(json!({ "transaction": hex(&tx) }))
            })?;
            read_back_worker(&sender.chain, address, tx, hash, &resolvers).await?;
            read_back_owner(&sender.chain, address, tx, sender.address).await?;
            insert(&mut result, "address", json!(address.to_string()));
            insert(&mut result, "transaction", json!(hex(&tx)));
            insert(&mut result, "chainId", json!(sender.chain_id));
            insert(&mut result, "owner", json!(sender.address.to_string()));
            Ok(result)
        }
    }
}

async fn set_worker(ctx: &Ctx, address: Address, worker: Worker, tx: Tx) -> Result<Value> {
    let sender = ctx.sender(&tx).await?;
    let (_, hash) = read_bundle(&worker.bundle)?;
    let mut deferred = Vec::new();
    let check = check_resolvers(
        sender.chain.net(),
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
        .execute(chain::set_worker(address, &hash, &worker.resolver))
        .await?
    {
        Outcome::Planned(plan) => {
            deferred.push("read-back".to_owned());
            Ok(sender.dry_run(result, plan, &deferred))
        }
        Outcome::Sent(tx, _) => {
            read_back_worker(&sender.chain, address, tx, hash, &worker.resolver).await?;
            insert(&mut result, "transaction", json!(hex(&tx)));
            Ok(result)
        }
    }
}

async fn change_owner(
    sender: &Sender,
    address: Address,
    owner: Address,
    tx: Call,
) -> Result<Value> {
    let result = json!({ "address": address.to_string(), "owner": owner.to_string() });
    match sender.execute(tx).await? {
        Outcome::Planned(plan) => Ok(sender.dry_run(result, plan, &["read-back".to_owned()])),
        Outcome::Sent(tx, _) => {
            read_back_owner(&sender.chain, address, tx, owner).await?;
            let mut result = result;
            insert(&mut result, "transaction", json!(hex(&tx)));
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
        add_upload(&upload, tx.dry_run, &mut resolvers, &mut pending)?;
        insert(&mut result, "upload", upload);
    }
    let skip = publish.skip_resolver_check;
    let deployment = deploy(&sender, hash, resolvers, skip, &pending)
        .await
        .map_err(|error| with_upload(error, &result))?;
    if tx.dry_run {
        let mut deferred = deployment
            .get("deferred")
            .and_then(Value::as_array)
            .cloned()
            .unwrap_or_default();
        if publish.verify.is_some() {
            deferred.push(json!("verification"));
        }
        insert(&mut result, "dryRun", json!(true));
        insert(&mut result, "deployment", deployment);
        insert(&mut result, "deferred", json!(deferred));
        return Ok(result);
    }
    insert(&mut result, "deployment", deployment);
    if let Some((verifier, url)) = publish.verify {
        let verification = verify_deployment(&sender, &result, verifier, url, key)
            .await
            .map_err(|error| Error {
                kind: Kind::Verification,
                result: Some(result.clone()),
                ..error
            })?;
        insert(&mut result, "verification", verification);
    }
    Ok(result)
}

fn add_upload(
    upload: &Value,
    dry_run: bool,
    resolvers: &mut Vec<String>,
    pending: &mut Vec<String>,
) -> Result<()> {
    let url = upload
        .get("url")
        .and_then(Value::as_str)
        .ok_or_else(|| Error::new(Kind::Git, "the upload reported no URL"))?
        .to_owned();
    if dry_run && upload.get("alreadyPresent") != Some(&Value::Bool(true)) {
        pending.push(url.clone());
    }
    if !resolvers.contains(&url) {
        resolvers.push(url);
    }
    Ok(())
}

fn with_upload(error: Error, result: &Value) -> Error {
    let mut partial = error.result.clone().unwrap_or_else(|| json!({}));
    if let Some(upload) = result.get("upload") {
        insert(&mut partial, "upload", upload.clone());
    }
    Error {
        result: Some(partial),
        ..error
    }
}

async fn verify_deployment(
    sender: &Sender,
    result: &Value,
    verifier: Verifier,
    url: Option<String>,
    key: Option<String>,
) -> Result<Value> {
    let reported = |name: &str| {
        let missing = || {
            Error::new(
                Kind::Transaction,
                format!("the deployment reported no {name}"),
            )
        };
        result
            .pointer(&format!("/deployment/{name}"))
            .and_then(Value::as_str)
            .ok_or_else(missing)
            .map(str::to_owned)
    };
    let address = Address::parse(&reported("address")?)
        .ok_or_else(|| Error::new(Kind::Transaction, "the deployment reported no address"))?;
    let transaction = anon_rpc_specifier::hex::decode_array(&reported("transaction")?)
        .ok_or_else(|| Error::new(Kind::Transaction, "the deployment reported no transaction"))?;
    let chain = &sender.chain;
    let url = url.as_deref();
    verify::verify(chain, address, transaction, verifier, url, key.as_deref()).await
}
