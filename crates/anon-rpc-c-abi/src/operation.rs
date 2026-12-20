use std::{
    future::Future,
    ptr::copy_nonoverlapping,
    thread::{self, Thread},
};

use anon_rpc::{Body, ErrorCode, LogEntry};
use anon_rpc_wire::host::{self, Canceller, Outcome, WAITERS_MAX};

use crate::{
    RUNTIME,
    error::{AbiError, Failure},
    handles, json,
};

pub(crate) enum Done {
    Ready,
    Log(LogEntry),
    Response(anon_rpc::Response),
    Buffered(anon_rpc::Parts, Vec<u8>),
    ProviderRequest {
        id: u64,
        method: String,
        params: anon_rpc_wire::Value,
    },
    RpcResult(anon_rpc_wire::Value),
}

fn crowded() -> AbiError {
    AbiError::new(
        ErrorCode::QueueFull,
        format!("more than {WAITERS_MAX} callers wait on one handle"),
    )
}

fn park_once(parked: &mut Vec<Thread>) -> Result<(), AbiError> {
    let current = thread::current();
    if parked.iter().any(|thread| thread.id() == current.id()) {
        return Ok(());
    }
    if parked.len() == WAITERS_MAX {
        return Err(crowded());
    }
    parked.push(current);
    Ok(())
}

fn unpark_all(parked: &mut Vec<Thread>) {
    // Bound: one pass per parked caller, at most WAITERS_MAX.
    for thread in parked.drain(..) {
        thread.unpark();
    }
}

enum Delivery {
    Waiting(Outcome<Done, AbiError>),
    Taken,
    Delivered(Result<Vec<u8>, AbiError>),
}

enum Claim {
    Outcome(Outcome<Done, AbiError>),
    Delivered(Result<Vec<u8>, AbiError>),
    Parked,
}

pub(crate) struct Operation {
    canceller: Canceller,
    delivery: Delivery,
    parked: Vec<Thread>,
}

impl Operation {
    pub(crate) fn start<F>(work: F) -> Self
    where
        F: Future<Output = Result<Done, AbiError>> + Send + 'static,
    {
        let operation = host::Operation::start(
            |task| {
                RUNTIME.spawn(task);
            },
            work,
        );
        let (canceller, outcome) = operation.into_parts();
        Self {
            canceller,
            delivery: Delivery::Waiting(outcome),
            parked: Vec::new(),
        }
    }

    pub(crate) fn cancel(&self) {
        self.canceller.cancel();
    }

    fn claim(&mut self) -> Claim {
        match &self.delivery {
            Delivery::Delivered(result) => Claim::Delivered(result.clone()),
            Delivery::Taken => match park_once(&mut self.parked) {
                Ok(()) => Claim::Parked,
                Err(error) => Claim::Delivered(Err(error)),
            },
            Delivery::Waiting(_) => match std::mem::replace(&mut self.delivery, Delivery::Taken) {
                Delivery::Waiting(outcome) => Claim::Outcome(outcome),
                Delivery::Taken | Delivery::Delivered(_) => Claim::Parked,
            },
        }
    }

    fn deliver(&mut self, result: &Result<Vec<u8>, AbiError>) {
        self.delivery = Delivery::Delivered(result.clone());
        unpark_all(&mut self.parked);
    }
}

impl Drop for Operation {
    fn drop(&mut self) {
        unpark_all(&mut self.parked);
    }
}

struct Lease<T> {
    handle: u64,
    held: Option<T>,
    restore: fn(&mut handles::Object, T) -> Option<()>,
}

impl<T> Lease<T> {
    fn held(&mut self) -> Option<&mut T> {
        self.held.as_mut()
    }
}

impl<T> Drop for Lease<T> {
    fn drop(&mut self) {
        if let Some(held) = self.held.take() {
            let restore = self.restore;
            let _ = handles::with(self.handle, |object| restore(object, held));
        }
    }
}

fn restore_outcome(object: &mut handles::Object, outcome: Outcome<Done, AbiError>) -> Option<()> {
    let operation = handles::operation(object)?;
    operation.delivery = Delivery::Waiting(outcome);
    unpark_all(&mut operation.parked);
    Some(())
}

fn settle(outcome: &mut Outcome<Done, AbiError>) -> Result<Vec<u8>, AbiError> {
    RUNTIME.block_on(outcome.finished());
    outcome.take().map_or_else(
        || {
            Err(AbiError::new(
                ErrorCode::InternalError,
                "the operation ended without a result",
            ))
        },
        |outcome| outcome.map(json::render),
    )
}

pub(crate) fn wait(handle: u64) -> Result<Vec<u8>, Failure> {
    // Bound: a pass returns, or parks until the caller that took the outcome delivers it,
    // gives it back, or the handle is freed; a spurious wake re-checks without parking twice.
    loop {
        let claim = handles::with(handle, |object| {
            handles::operation(object).map(Operation::claim)
        })?;
        let outcome = match claim {
            Claim::Delivered(result) => return Ok(result?),
            Claim::Parked => {
                thread::park();
                continue;
            }
            Claim::Outcome(outcome) => outcome,
        };
        let mut lease = Lease {
            handle,
            held: Some(outcome),
            restore: restore_outcome,
        };
        let outcome = lease.held().ok_or(Failure::InvalidHandle)?;
        let result = settle(outcome);
        lease.held = None;
        let _ = handles::with(handle, |object| {
            handles::operation(object).map(|operation| operation.deliver(&result))
        });
        return Ok(result?);
    }
}

#[derive(Default)]
struct Pending {
    bytes: Vec<u8>,
    at: usize,
}

impl Pending {
    fn held(&self) -> &[u8] {
        self.bytes.get(self.at..).unwrap_or_default()
    }
}

struct Reader {
    body: host::ResponseBody,
    pending: Pending,
}

impl Reader {
    fn fill(&mut self) -> Result<(), AbiError> {
        if self.pending.held().is_empty()
            && let Some(chunk) = RUNTIME.block_on(self.body.next())?
        {
            self.pending = Pending {
                bytes: chunk,
                at: 0,
            };
        }
        Ok(())
    }

    fn cancel(&mut self) {
        self.pending = Pending::default();
        self.body.cancel();
    }
}

pub(crate) struct ResponseBody {
    reader: Option<Reader>,
    canceller: Option<Canceller>,
    cancelled: bool,
    parked: Vec<Thread>,
}

impl ResponseBody {
    pub(crate) fn new(body: Body) -> Self {
        let mut body = host::ResponseBody::new(body);
        let canceller = body.canceller();
        Self {
            reader: Some(Reader {
                body,
                pending: Pending::default(),
            }),
            canceller,
            cancelled: false,
            parked: Vec::new(),
        }
    }

    pub(crate) fn cancel(&mut self) {
        self.cancelled = true;
        if let Some(canceller) = &self.canceller {
            canceller.cancel();
        }
        if let Some(reader) = &mut self.reader {
            reader.cancel();
        }
    }

    fn claim(&mut self) -> Result<Option<Reader>, AbiError> {
        if let Some(reader) = self.reader.take() {
            return Ok(Some(reader));
        }
        park_once(&mut self.parked).map(|()| None)
    }

    fn give_back(&mut self, mut reader: Reader) {
        if self.cancelled {
            reader.cancel();
        }
        self.reader = Some(reader);
        unpark_all(&mut self.parked);
    }
}

impl Drop for ResponseBody {
    fn drop(&mut self) {
        unpark_all(&mut self.parked);
    }
}

fn give_back(object: &mut handles::Object, reader: Reader) -> Option<()> {
    handles::body(object).map(|body| body.give_back(reader))
}

/// # Safety
///
/// `buffer` is valid for writes of `capacity` bytes.
pub(crate) unsafe fn read(handle: u64, buffer: *mut u8, capacity: usize) -> Result<usize, Failure> {
    // Bound: a pass returns the reader, or parks until the caller holding it gives it back
    // or the handle is freed; a spurious wake re-checks without parking twice.
    let reader = loop {
        match handles::with(handle, |object| {
            handles::body(object).map(ResponseBody::claim)
        })?? {
            Some(reader) => break reader,
            None => thread::park(),
        }
    };
    let mut lease = Lease {
        handle,
        held: Some(reader),
        restore: give_back,
    };
    let reader = lease.held().ok_or(Failure::InvalidHandle)?;
    reader.fill()?;
    let held = reader.pending.held();
    let n = held.len().min(capacity);
    // SAFETY: the caller guarantees `buffer` holds `capacity` bytes, and
    // `n <= capacity` and `n <= held.len()`.
    unsafe { copy_nonoverlapping(held.as_ptr(), buffer, n) };
    reader.pending.at += n;
    Ok(n)
}
