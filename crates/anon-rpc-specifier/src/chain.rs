use std::{fmt, sync::Arc, sync::LazyLock};

use anon_rpc_specifier::{
    Address, U256, abi, hex,
    rpc::{self, Block, DataKey, Eip1559Fees},
    tx::{Fees, Transaction},
};
use ecc_k256::SecretKey;
use json::{RawSpan, Value, json};
use poll_loop::Net;

use crate::{
    error::{Error, Kind, Result},
    exec,
    http::{self, Follow, Http},
};

pub(crate) struct Artifact {
    pub(crate) bytecode: Vec<u8>,
    pub(crate) solc_version: String,
    pub(crate) contract: String,
    pub(crate) standard_json_input: Value,
}

static ARTIFACT: LazyLock<Option<Artifact>> = LazyLock::new(|| {
    let artifact: Value =
        json::from_str(include_str!("../contract/artifacts/WorkerSpecifier.json")).ok()?;
    let text = |key: &str| artifact.get(key)?.as_str().map(str::to_owned);
    Some(Artifact {
        bytecode: hex::decode_prefixed(&text("bytecode")?)?,
        solc_version: text("solcVersion")?,
        contract: text("contract")?,
        standard_json_input: artifact.get("standardJsonInput")?.clone(),
    })
});

pub(crate) fn artifact() -> Result<&'static Artifact> {
    ARTIFACT.as_ref().ok_or_else(|| {
        Error::new(
            Kind::Io,
            "the committed WorkerSpecifier artifact is malformed",
        )
    })
}

const RECEIPT_TIMEOUT_MS: u64 = 300_000;
const POLL_INTERVAL_LOCAL_MS: u64 = 250;
const POLL_INTERVAL_REMOTE_MS: u64 = 7_000;
const RECEIPT_POLLS_MAX: u64 = RECEIPT_TIMEOUT_MS / POLL_INTERVAL_LOCAL_MS + 1;

const _: () = assert!(POLL_INTERVAL_LOCAL_MS < POLL_INTERVAL_REMOTE_MS);
const _: () = assert!(RECEIPT_POLLS_MAX * POLL_INTERVAL_LOCAL_MS > RECEIPT_TIMEOUT_MS);

pub(crate) struct Specifier {
    pub(crate) hash: [u8; 32],
    pub(crate) resolvers: Vec<String>,
}

pub(crate) struct Call {
    pub(crate) to: Option<Address>,
    pub(crate) input: Vec<u8>,
}

pub(crate) struct Planned {
    call: Call,
    from: Address,
    gas_limit: u64,
    fees: Fees,
}

enum Failure {
    Server(String),
    Decode(&'static str),
}

impl fmt::Display for Failure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Failure::Server(message) => write!(
                f,
                "server returned an error response: error code -32000: {message}"
            ),
            Failure::Decode(what) => write!(f, "deserialization error: {what}"),
        }
    }
}

fn chain_error(what: &str, error: impl fmt::Display) -> Error {
    Error::new(Kind::Chain, format!("{what}: {error}"))
}

pub(crate) struct Chain {
    http: Http,
    url: std::result::Result<String, String>,
    poll_interval_ms: u64,
}

impl Chain {
    pub(crate) fn new(net: Arc<dyn Net>, url: &str) -> Result<Chain> {
        let checked = match http_url::Url::parse(url) {
            Ok(parsed) => Ok((parsed.host_str().to_owned(), url.to_owned())),
            Err(http_url::ParseError::Scheme) => {
                Err("unsupported URL scheme: only http and https are supported".to_owned())
            }
            Err(error) => {
                return Err(Error::new(
                    Kind::Config,
                    format!("invalid RPC URL: {error}"),
                ));
            }
        };
        let local = matches!(&checked, Ok((host, _)) if matches!(host.as_str(), "localhost" | "127.0.0.1" | "[::1]"));
        Ok(Chain {
            http: Http::new(net),
            url: checked.map(|(_, url)| url),
            poll_interval_ms: if local {
                POLL_INTERVAL_LOCAL_MS
            } else {
                POLL_INTERVAL_REMOTE_MS
            },
        })
    }

    pub(crate) fn net(&self) -> &Arc<dyn Net> {
        self.http.net()
    }

    async fn request<T>(
        &self,
        body: String,
        decode: impl FnOnce(RawSpan<'_>) -> T,
    ) -> std::result::Result<T, String> {
        let url = self.url.as_ref().map_err(Clone::clone)?;
        let request = http::Request {
            method: "POST",
            url,
            headers: &[("content-type", b"application/json"), ("user-agent", b"")],
            body: body.as_bytes(),
            cap_bytes: http::BODY_BYTES_MAX,
            follow: Follow::Fetch,
        };
        let answer = self.http.exchange(&request).await?;
        if !(200..300).contains(&answer.status) {
            return Err(format!("RPC provider answered HTTP {}", answer.status));
        }
        rpc::result(&answer.body)
            .map(decode)
            .map_err(|e| e.to_string())
    }

    async fn typed<T>(
        &self,
        body: String,
        decode: impl FnOnce(RawSpan<'_>) -> Option<T>,
    ) -> std::result::Result<T, Failure> {
        self.request(body, decode)
            .await
            .map_err(Failure::Server)?
            .ok_or(Failure::Decode("the result has an unexpected shape"))
    }

    pub(crate) async fn chain_id(&self) -> Result<u64> {
        let body = rpc::body("eth_chainId", 2, |out| out.push_str(rpc::NO_PARAMS));
        self.typed(body, rpc::span_quantity_u64)
            .await
            .map_err(|e| chain_error("eth_chainId", e))
    }

    pub(crate) async fn require_chain_id(&self, expected: u64) -> Result<()> {
        let actual = self.chain_id().await?;
        if actual != expected {
            return Err(Error::new(
                Kind::Config,
                format!("the RPC endpoint serves chain {actual}, not --chain-id {expected}"),
            ));
        }
        Ok(())
    }

    async fn worker_call(&self, address: &Address, selector: [u8; 4]) -> Result<Vec<u8>> {
        let body = rpc::body("eth_call", rpc::call_params_len(&selector), |out| {
            rpc::push_call_params(out, DataKey::Data, address, &selector, Block::Latest);
        });
        let failed = |message: String| chain_error("read the specifier", message);
        let data = self.request(body, rpc::data).await.map_err(failed)?;
        data.ok_or_else(|| {
            failed("specifier ABI decode: eth_call did not return hex data".to_owned())
        })
    }

    pub(crate) async fn specifier(&self, address: &Address) -> Result<Specifier> {
        let hash = self.worker_call(address, abi::WORKER_HASH).await?;
        let resolvers = self.worker_call(address, abi::WORKER_RESOLVERS).await?;
        let failed = |e: abi::AbiError| chain_error("read the specifier", e);
        Ok(Specifier {
            hash: abi::decode_bytes32(&hash).map_err(failed)?,
            resolvers: abi::decode_string_array(&resolvers).map_err(failed)?,
        })
    }

    pub(crate) async fn owner(&self, address: &Address) -> Result<Address> {
        let body = rpc::body("eth_call", rpc::call_params_len(&abi::OWNER), |out| {
            rpc::push_call_params(out, DataKey::Input, address, &abi::OWNER, Block::Pending);
        });
        let data = self
            .typed(body, rpc::data)
            .await
            .map_err(|e| chain_error("owner()", e))?;
        abi::decode_address(&data).map_err(|e| chain_error("decode owner()", e))
    }

    async fn estimate_gas(&self, from: &Address, call: &Call) -> Result<u64> {
        let body = rpc::body(
            "eth_estimateGas",
            rpc::estimate_params_len(&call.input),
            |out| {
                rpc::push_estimate_params(out, from, call.to.as_ref(), &call.input);
            },
        );
        self.typed(body, rpc::span_quantity_u64)
            .await
            .map_err(|e| chain_error("gas estimation", e))
    }

    async fn eip1559_fees(&self) -> Option<Eip1559Fees> {
        let body = rpc::body("eth_feeHistory", rpc::FEE_HISTORY_PARAMS.len(), |out| {
            out.push_str(rpc::FEE_HISTORY_PARAMS);
        });
        let history = rpc::fee_history(&self.request(body, rpc::value).await.ok()??)?;
        let base_fee = match history.latest_base_fee() {
            Some(base_fee) if base_fee != 0 => base_fee,
            _ => {
                let body = rpc::body(
                    "eth_getBlockByNumber",
                    rpc::LATEST_BLOCK_PARAMS.len(),
                    |out| {
                        out.push_str(rpc::LATEST_BLOCK_PARAMS);
                    },
                );
                let block = self.request(body, rpc::value).await.ok()??;
                rpc::quantity_u128(block.get("baseFeePerGas")?)?
            }
        };
        rpc::eip1559_fees(base_fee, &history.reward)
    }

    async fn fees(&self) -> Result<(Fees, u128)> {
        if let Some(fees) = self.eip1559_fees().await {
            let fee = fees.max_fee_per_gas;
            let fees = Fees::Eip1559 {
                max_fee_per_gas: fees.max_fee_per_gas,
                max_priority_fee_per_gas: fees.max_priority_fee_per_gas,
            };
            return Ok((fees, fee));
        }
        let body = rpc::body("eth_gasPrice", 2, |out| out.push_str(rpc::NO_PARAMS));
        let price = self
            .typed(body, rpc::span_quantity_u128)
            .await
            .map_err(|e| chain_error("eth_gasPrice", e))?;
        Ok((Fees::Legacy { gas_price: price }, price))
    }

    async fn balance(&self, address: &Address) -> Result<U256> {
        let body = rpc::body("eth_getBalance", 64, |out| {
            rpc::push_address_params(out, address, Block::Latest);
        });
        self.typed(body, rpc::span_quantity)
            .await
            .map_err(|e| chain_error("eth_getBalance", e))
    }

    pub(crate) async fn plan(&self, sender: Address, call: Call) -> Result<(Planned, Value)> {
        let gas = self.estimate_gas(&sender, &call).await?;
        let (fees, fee) = self.fees().await?;
        let cost = U256::product(gas, fee);
        let balance = self.balance(&sender).await?;
        if balance < cost {
            return Err(Error::new(
                Kind::Chain,
                format!("{sender} holds {balance} wei, less than the estimated cost of {cost} wei"),
            ));
        }
        let plan = json!({
            "from": sender.to_string(),
            "to": call.to.map(|to| to.to_string()),
            "gas": gas,
            "feePerGas": fee.to_string(),
            "estimatedCost": cost.to_string(),
            "balance": balance.to_string(),
        });
        let planned = Planned {
            call,
            from: sender,
            gas_limit: gas,
            fees,
        };
        Ok((planned, plan))
    }

    async fn nonce_and_chain(&self, from: &Address) -> std::result::Result<(u64, u64), Failure> {
        let body = rpc::body("eth_getTransactionCount", 64, |out| {
            rpc::push_address_params(out, from, Block::Pending);
        });
        let nonce = self.typed(body, rpc::span_quantity_u64).await?;
        let body = rpc::body("eth_chainId", 2, |out| out.push_str(rpc::NO_PARAMS));
        let chain_id = self.typed(body, rpc::span_quantity_u64).await?;
        Ok((nonce, chain_id))
    }

    async fn submit(&self, key: &SecretKey, planned: &Planned) -> Result<[u8; 32]> {
        let failed =
            |e: String| Error::new(Kind::Transaction, format!("send the transaction: {e}"));
        let (nonce, chain_id) = self
            .nonce_and_chain(&planned.from)
            .await
            .map_err(|e| failed(e.to_string()))?;
        let transaction = Transaction {
            chain_id,
            nonce,
            gas_limit: planned.gas_limit,
            fees: planned.fees,
            to: planned.call.to,
            input: &planned.call.input,
        };
        let signed = transaction
            .sign(key)
            .map_err(|e| failed(format!("signing: {e}")))?;
        let body = rpc::body("eth_sendRawTransaction", 8 + 2 * signed.raw.len(), |out| {
            rpc::push_data_params(out, &signed.raw);
        });
        self.typed(body, rpc::hash)
            .await
            .map_err(|e| failed(e.to_string()))
    }

    pub(crate) async fn send(
        &self,
        key: &SecretKey,
        planned: &Planned,
    ) -> Result<([u8; 32], Option<Address>)> {
        let hash = self.submit(key, planned).await?;
        let shown = hex::prefixed(&hash);
        let failed = |message: String| {
            Error::new(Kind::Transaction, message)
                .with_result(json!({ "transaction": shown.clone() }))
        };
        let receipt = self
            .receipt_within(&hash)
            .await
            .map_err(|e| failed(format!("wait for the receipt of {shown}: {e}")))?;
        let status = match receipt.get("status") {
            None | Some(Value::Null) => Some(true),
            Some(status) => rpc::quantity_u64(status)
                .filter(|&s| s <= 1)
                .map(|s| s == 1),
        };
        let status = status.ok_or_else(|| {
            failed(format!(
                "wait for the receipt of {shown}: deserialization error: the receipt status is not 0 or 1"
            ))
        })?;
        if !status {
            return Err(failed(format!("transaction {shown} reverted")));
        }
        Ok((hash, contract_address(&receipt)))
    }

    async fn receipt_within(&self, hash: &[u8; 32]) -> std::result::Result<Value, String> {
        let net = self.http.net().clone();
        let deadline_ms = net.now_ms().saturating_add(RECEIPT_TIMEOUT_MS);
        for _ in 0..RECEIPT_POLLS_MAX {
            if let Some(receipt) = self.receipt(hash).await.map_err(|e| e.to_string())? {
                return Ok(receipt);
            }
            if net.now_ms() >= deadline_ms {
                break;
            }
            exec::sleep_ms(&*net, self.poll_interval_ms).await;
        }
        Err("Tx watcher error: transaction was not confirmed within the timeout".to_owned())
    }

    async fn receipt(&self, hash: &[u8; 32]) -> std::result::Result<Option<Value>, Failure> {
        let body = rpc::body("eth_getTransactionReceipt", 72, |out| {
            rpc::push_data_params(out, hash);
        });
        let value = self
            .request(body, rpc::value)
            .await
            .map_err(Failure::Server)?;
        match value {
            Some(Value::Null) => Ok(None),
            Some(receipt @ Value::Object(_)) => Ok(Some(receipt)),
            _ => Err(Failure::Decode("the receipt is not an object")),
        }
    }

    pub(crate) async fn creation(&self, hash: &[u8; 32]) -> Result<(Vec<u8>, Address)> {
        let shown = hex::prefixed(hash);
        let body = rpc::body("eth_getTransactionByHash", 72, |out| {
            rpc::push_data_params(out, hash);
        });
        let tx = self
            .request(body, rpc::value)
            .await
            .map_err(|e| chain_error("eth_getTransactionByHash", Failure::Server(e)))?;
        if matches!(tx, Some(Value::Null)) {
            return Err(Error::new(Kind::Chain, format!("no transaction {shown}")));
        }
        let input = tx
            .as_ref()
            .and_then(|tx| tx.get("input"))
            .and_then(rpc::value_data);
        let input = input.ok_or_else(|| {
            chain_error(
                "eth_getTransactionByHash",
                Failure::Decode("the transaction has no input"),
            )
        })?;
        let receipt = self
            .receipt(hash)
            .await
            .map_err(|e| chain_error("eth_getTransactionReceipt", e))?
            .ok_or_else(|| Error::new(Kind::Chain, format!("no receipt for {shown}")))?;
        let address = contract_address(&receipt)
            .ok_or_else(|| Error::new(Kind::Verification, format!("{shown} deployed nothing")))?;
        Ok((input, address))
    }
}

fn contract_address(receipt: &Value) -> Option<Address> {
    receipt.get("contractAddress").and_then(rpc::address)
}

pub(crate) fn deployment(hash: &[u8; 32], resolvers: &[String]) -> Result<Call> {
    Ok(Call {
        to: None,
        input: abi::deployment(&artifact()?.bytecode, hash, resolvers),
    })
}

pub(crate) fn set_worker(address: Address, hash: &[u8; 32], resolvers: &[String]) -> Call {
    Call {
        to: Some(address),
        input: abi::set_worker(hash, resolvers),
    }
}

pub(crate) fn transfer_ownership(address: Address, owner: &Address) -> Call {
    Call {
        to: Some(address),
        input: abi::address_call(abi::TRANSFER_OWNERSHIP, owner),
    }
}

pub(crate) fn renounce_ownership(address: Address) -> Call {
    Call {
        to: Some(address),
        input: abi::RENOUNCE_OWNERSHIP.to_vec(),
    }
}
