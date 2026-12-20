use std::{
    collections::HashMap,
    sync::{Arc, LazyLock, MutexGuard, PoisonError},
};

use anon_rpc::{AnonRpcWorker, HttpRpcProvider, WorkerPool};
use anon_rpc_wire::host;

use crate::{
    error::Failure,
    operation::{Operation, ResponseBody},
    provider::Provider,
};

pub(crate) enum Object {
    Worker(AnonRpcWorker),
    Group(AnonRpcWorker),
    Pool(WorkerPool),
    Operation(Operation),
    Body(ResponseBody),
    RequestBody(Arc<host::RequestBody>),
    Provider(Provider),
    HttpProvider(Arc<HttpRpcProvider>),
}

#[derive(Default)]
struct Table {
    last: u64,
    objects: HashMap<u64, Object>,
}

static TABLE: LazyLock<std::sync::Mutex<Table>> = LazyLock::new(Default::default);

fn table() -> MutexGuard<'static, Table> {
    TABLE.lock().unwrap_or_else(PoisonError::into_inner)
}

pub(crate) fn insert(object: Object) -> u64 {
    let mut table = table();
    table.last += 1;
    let handle = table.last;
    table.objects.insert(handle, object);
    handle
}

pub(crate) fn get<T>(handle: u64, pick: fn(&Object) -> Option<T>) -> Result<T, Failure> {
    with(handle, |object| pick(object))
}

pub(crate) fn with<T>(
    handle: u64,
    visit: impl FnOnce(&mut Object) -> Option<T>,
) -> Result<T, Failure> {
    table()
        .objects
        .get_mut(&handle)
        .and_then(visit)
        .ok_or(Failure::InvalidHandle)
}

pub(crate) fn remove<T>(
    handle: u64,
    pick: fn(Object) -> Result<T, Box<Object>>,
) -> Result<T, Failure> {
    let mut table = table();
    let object = table
        .objects
        .remove(&handle)
        .ok_or(Failure::InvalidHandle)?;
    match pick(object) {
        Ok(value) => {
            drop(table);
            Ok(value)
        }
        Err(object) => {
            table.objects.insert(handle, *object);
            Err(Failure::InvalidHandle)
        }
    }
}

pub(crate) fn worker(object: &Object) -> Option<AnonRpcWorker> {
    match object {
        Object::Worker(worker) | Object::Group(worker) => Some(worker.clone()),
        _ => None,
    }
}

pub(crate) fn worker_or_group(object: Object) -> Result<(AnonRpcWorker, bool), Box<Object>> {
    match object {
        Object::Worker(worker) => Ok((worker, false)),
        Object::Group(group) => Ok((group, true)),
        other => Err(Box::new(other)),
    }
}

pub(crate) fn pool(object: &Object) -> Option<WorkerPool> {
    match object {
        Object::Pool(pool) => Some(pool.clone()),
        _ => None,
    }
}

pub(crate) fn owned_pool(object: Object) -> Result<WorkerPool, Box<Object>> {
    match object {
        Object::Pool(pool) => Ok(pool),
        other => Err(Box::new(other)),
    }
}

pub(crate) fn operation(object: &mut Object) -> Option<&mut Operation> {
    match object {
        Object::Operation(operation) => Some(operation),
        _ => None,
    }
}

pub(crate) fn owned_operation(object: Object) -> Result<Operation, Box<Object>> {
    match object {
        Object::Operation(operation) => Ok(operation),
        other => Err(Box::new(other)),
    }
}

pub(crate) fn body(object: &mut Object) -> Option<&mut ResponseBody> {
    match object {
        Object::Body(body) => Some(body),
        _ => None,
    }
}

pub(crate) fn owned_body(object: Object) -> Result<ResponseBody, Box<Object>> {
    match object {
        Object::Body(body) => Ok(body),
        other => Err(Box::new(other)),
    }
}

pub(crate) fn request_body(object: &Object) -> Option<Arc<host::RequestBody>> {
    match object {
        Object::RequestBody(body) => Some(body.clone()),
        _ => None,
    }
}

pub(crate) fn owned_request_body(object: Object) -> Result<Arc<host::RequestBody>, Box<Object>> {
    match object {
        Object::RequestBody(body) => Ok(body),
        other => Err(Box::new(other)),
    }
}

pub(crate) fn provider(object: &mut Object) -> Option<&mut Provider> {
    match object {
        Object::Provider(provider) => Some(provider),
        _ => None,
    }
}

pub(crate) fn owned_provider(object: Object) -> Result<Provider, Box<Object>> {
    match object {
        Object::Provider(provider) => Ok(provider),
        other => Err(Box::new(other)),
    }
}

pub(crate) fn http_provider(object: &Object) -> Option<Arc<HttpRpcProvider>> {
    match object {
        Object::HttpProvider(provider) => Some(provider.clone()),
        _ => None,
    }
}

pub(crate) fn owned_http_provider(object: Object) -> Result<Arc<HttpRpcProvider>, Box<Object>> {
    match object {
        Object::HttpProvider(provider) => Ok(provider),
        other => Err(Box::new(other)),
    }
}
