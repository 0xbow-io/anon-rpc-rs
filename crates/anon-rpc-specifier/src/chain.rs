use std::{
    sync::{Arc, LazyLock},
    task::{Context, Poll},
    time::Duration,
};

use alloy::{
    consensus::Transaction as _,
    network::{EthereumWallet, TransactionBuilder as _},
    primitives::{Address, B256, Bytes, U256},
    providers::{DynProvider, Provider, ProviderBuilder},
    rpc::{
        client::RpcClient,
        json_rpc::{ErrorPayload, RequestPacket, Response, ResponsePacket, ResponsePayload},
        types::TransactionRequest,
    },
    signers::local::PrivateKeySigner,
    sol,
    sol_types::{SolCall as _, SolConstructor as _},
    transports::{TransportError, TransportErrorKind, TransportFut},
};
use anon_rpc::{HttpRpcProvider, RpcProvider as _, specifier};
use serde_json::{Value, json, value::RawValue};

use crate::error::{Error, Kind, Result};

sol! {
    contract WorkerSpecifier {
        constructor(bytes32 workerHash, string[] workerResolvers);
        function owner() external view returns (address);
        function setWorker(bytes32 workerHash, string[] workerResolvers) external;
        function transferOwnership(address newOwner) external;
        function renounceOwnership() external;
    }
}

pub struct Artifact {
    pub bytecode: Vec<u8>,
    pub solc_version: String,
    pub contract: String,
    pub standard_json_input: Value,
}

static ARTIFACT: LazyLock<Option<Artifact>> = LazyLock::new(|| {
    let artifact: Value =
        serde_json::from_str(include_str!("../contract/artifacts/WorkerSpecifier.json")).ok()?;
    let text = |key: &str| artifact.get(key)?.as_str().map(str::to_owned);
    Some(Artifact {
        bytecode: alloy::hex::decode(text("bytecode")?).ok()?,
        solc_version: text("solcVersion")?,
        contract: text("contract")?,
        standard_json_input: artifact.get("standardJsonInput")?.clone(),
    })
});

pub fn artifact() -> Result<&'static Artifact> {
    ARTIFACT.as_ref().ok_or_else(|| {
        Error::new(
            Kind::Io,
            "the committed WorkerSpecifier artifact is malformed",
        )
    })
}

const RECEIPT_TIMEOUT: Duration = Duration::from_secs(300);

#[derive(Clone)]
struct Transport(Arc<HttpRpcProvider>);

impl tower::Service<RequestPacket> for Transport {
    type Response = ResponsePacket;
    type Error = TransportError;
    type Future = TransportFut<'static>;

    fn poll_ready(&mut self, _cx: &mut Context<'_>) -> Poll<std::result::Result<(), Self::Error>> {
        Poll::Ready(Ok(()))
    }

    fn call(&mut self, packet: RequestPacket) -> Self::Future {
        let provider = self.0.clone();
        Box::pin(async move {
            let requests = match packet {
                RequestPacket::Single(request) => vec![request],
                RequestPacket::Batch(requests) => requests,
            };
            let mut responses = Vec::with_capacity(requests.len());
            for request in requests {
                let params = match request.params() {
                    Some(raw) => {
                        serde_json::from_str(raw.get()).map_err(TransportErrorKind::custom)?
                    }
                    None => json!([]),
                };
                let payload = match provider.request(request.method(), params).await {
                    Ok(result) => ResponsePayload::Success(
                        RawValue::from_string(result.to_string())
                            .map_err(TransportErrorKind::custom)?,
                    ),
                    Err(error) => ResponsePayload::Failure(ErrorPayload {
                        code: -32000,
                        message: error.to_string().into(),
                        data: None,
                    }),
                };
                responses.push(Response {
                    id: request.id().clone(),
                    payload,
                });
            }
            Ok(if responses.len() == 1 {
                ResponsePacket::Single(responses.remove(0))
            } else {
                ResponsePacket::Batch(responses)
            })
        })
    }
}

pub struct Chain {
    http: Arc<HttpRpcProvider>,
    client: RpcClient,
    pub provider: DynProvider,
}

fn chain_error(what: &str, error: impl std::fmt::Display) -> Error {
    Error::new(Kind::Chain, format!("{what}: {error}"))
}

impl Chain {
    pub fn new(url: &str) -> Result<Chain> {
        let parsed = url::Url::parse(url)
            .map_err(|e| Error::new(Kind::Config, format!("invalid RPC URL: {e}")))?;
        let local = matches!(parsed.host_str(), Some("localhost" | "127.0.0.1" | "[::1]"));
        let http = Arc::new(HttpRpcProvider::new(url));
        let client = RpcClient::new(Transport(http.clone()), local);
        let provider = ProviderBuilder::new()
            .connect_client(client.clone())
            .erased();
        Ok(Chain {
            http,
            client,
            provider,
        })
    }

    pub async fn chain_id(&self) -> Result<u64> {
        self.provider
            .get_chain_id()
            .await
            .map_err(|e| chain_error("eth_chainId", e))
    }

    pub async fn require_chain_id(&self, expected: u64) -> Result<()> {
        let actual = self.chain_id().await?;
        if actual != expected {
            return Err(Error::new(
                Kind::Config,
                format!("the RPC endpoint serves chain {actual}, not --chain-id {expected}"),
            ));
        }
        Ok(())
    }

    pub async fn specifier(&self, address: Address) -> Result<specifier::Specifier> {
        let address = address
            .to_string()
            .parse()
            .map_err(|e| Error::new(Kind::Usage, format!("invalid address: {e}")))?;
        specifier::read(self.http.as_ref(), &address)
            .await
            .map_err(|e| chain_error("read the specifier", e))
    }

    pub async fn owner(&self, address: Address) -> Result<Address> {
        let call = TransactionRequest::default()
            .with_to(address)
            .with_input(WorkerSpecifier::ownerCall {}.abi_encode());
        let data = self
            .provider
            .call(call)
            .await
            .map_err(|e| chain_error("owner()", e))?;
        WorkerSpecifier::ownerCall::abi_decode_returns(&data)
            .map_err(|e| chain_error("decode owner()", e))
    }

    pub async fn plan(
        &self,
        sender: Address,
        tx: TransactionRequest,
    ) -> Result<(TransactionRequest, Value)> {
        let tx = tx.with_from(sender);
        let gas = self
            .provider
            .estimate_gas(tx.clone())
            .await
            .map_err(|e| chain_error("gas estimation", e))?;
        let (tx, fee) = if let Ok(fees) = self.provider.estimate_eip1559_fees().await {
            (
                tx.with_max_fee_per_gas(fees.max_fee_per_gas)
                    .with_max_priority_fee_per_gas(fees.max_priority_fee_per_gas),
                fees.max_fee_per_gas,
            )
        } else {
            let price = self
                .provider
                .get_gas_price()
                .await
                .map_err(|e| chain_error("eth_gasPrice", e))?;
            (tx.with_gas_price(price), price)
        };
        let cost = U256::from(gas) * U256::from(fee);
        let balance = self
            .provider
            .get_balance(sender)
            .await
            .map_err(|e| chain_error("eth_getBalance", e))?;
        if balance < cost {
            return Err(Error::new(
                Kind::Chain,
                format!("{sender} holds {balance} wei, less than the estimated cost of {cost} wei"),
            ));
        }
        let plan = json!({
            "from": sender.to_string(),
            "to": tx.to.and_then(|to| to.to().copied()).map(|to| to.to_string()),
            "gas": gas,
            "feePerGas": fee.to_string(),
            "estimatedCost": cost.to_string(),
            "balance": balance.to_string(),
        });
        Ok((tx.with_gas_limit(gas), plan))
    }

    pub async fn send(
        &self,
        signer: &PrivateKeySigner,
        tx: TransactionRequest,
    ) -> Result<(B256, Option<Address>)> {
        let provider = ProviderBuilder::new()
            .wallet(EthereumWallet::from(signer.clone()))
            .connect_client(self.client.clone());
        let pending = provider
            .send_transaction(tx)
            .await
            .map_err(|e| Error::new(Kind::Transaction, format!("send the transaction: {e}")))?;
        let hash = *pending.tx_hash();
        let failed = |message: String| {
            Error::new(Kind::Transaction, message)
                .with_result(json!({ "transaction": hash.to_string() }))
        };
        let receipt = pending
            .with_timeout(Some(RECEIPT_TIMEOUT))
            .get_receipt()
            .await
            .map_err(|e| failed(format!("wait for the receipt of {hash}: {e}")))?;
        if !receipt.status() {
            return Err(failed(format!("transaction {hash} reverted")));
        }
        Ok((hash, receipt.contract_address))
    }

    pub async fn creation(&self, hash: B256) -> Result<(Bytes, Address)> {
        let tx = self
            .provider
            .get_transaction_by_hash(hash)
            .await
            .map_err(|e| chain_error("eth_getTransactionByHash", e))?
            .ok_or_else(|| Error::new(Kind::Chain, format!("no transaction {hash}")))?;
        let receipt = self
            .provider
            .get_transaction_receipt(hash)
            .await
            .map_err(|e| chain_error("eth_getTransactionReceipt", e))?
            .ok_or_else(|| Error::new(Kind::Chain, format!("no receipt for {hash}")))?;
        let address = receipt
            .contract_address
            .ok_or_else(|| Error::new(Kind::Verification, format!("{hash} deployed nothing")))?;
        Ok((tx.inner.input().clone(), address))
    }
}

pub fn deployment(hash: B256, resolvers: &[String]) -> Result<TransactionRequest> {
    let mut code = artifact()?.bytecode.clone();
    code.extend(
        WorkerSpecifier::constructorCall {
            workerHash: hash,
            workerResolvers: resolvers.to_vec(),
        }
        .abi_encode(),
    );
    Ok(TransactionRequest::default().with_deploy_code(code))
}

pub fn set_worker(address: Address, hash: B256, resolvers: &[String]) -> TransactionRequest {
    call(
        address,
        WorkerSpecifier::setWorkerCall {
            workerHash: hash,
            workerResolvers: resolvers.to_vec(),
        }
        .abi_encode(),
    )
}

pub fn transfer_ownership(address: Address, owner: Address) -> TransactionRequest {
    call(
        address,
        WorkerSpecifier::transferOwnershipCall { newOwner: owner }.abi_encode(),
    )
}

pub fn renounce_ownership(address: Address) -> TransactionRequest {
    call(
        address,
        WorkerSpecifier::renounceOwnershipCall {}.abi_encode(),
    )
}

fn call(address: Address, data: Vec<u8>) -> TransactionRequest {
    TransactionRequest::default()
        .with_to(address)
        .with_input(data)
}
