use std::{
    collections::HashMap,
    sync::{Arc, LazyLock, Mutex},
};

use anon_rpc::{AnonRpcWorker, HttpRpcProvider, WorkerPool};

use crate::{
    error::{Failure, lock},
    operation::{Operation, RequestBody, ResponseBody},
    provider::Provider,
};

pub(crate) enum Object {
    Worker(AnonRpcWorker),
    Group(AnonRpcWorker),
    Pool(WorkerPool),
    Operation(Arc<Operation>),
    Body(Arc<ResponseBody>),
    RequestBody(Arc<RequestBody>),
    Provider(Arc<Provider>),
    HttpProvider(Arc<HttpRpcProvider>),
}

#[derive(Default)]
struct Table {
    last: u64,
    objects: HashMap<u64, Object>,
}

static TABLE: LazyLock<Mutex<Table>> = LazyLock::new(Mutex::default);

pub(crate) fn insert(object: Object) -> u64 {
    let mut table = lock(&TABLE);
    table.last += 1;
    let handle = table.last;
    table.objects.insert(handle, object);
    handle
}

pub(crate) fn get<T>(handle: u64, pick: fn(&Object) -> Option<T>) -> Result<T, Failure> {
    lock(&TABLE)
        .objects
        .get(&handle)
        .and_then(pick)
        .ok_or(Failure::InvalidHandle)
}

pub(crate) fn remove<T>(handle: u64, pick: fn(&Object) -> Option<T>) -> Result<T, Failure> {
    let mut table = lock(&TABLE);
    let value = table
        .objects
        .get(&handle)
        .and_then(pick)
        .ok_or(Failure::InvalidHandle)?;
    let removed = table.objects.remove(&handle);
    drop(table);
    drop(removed);
    Ok(value)
}

pub(crate) fn worker(object: &Object) -> Option<AnonRpcWorker> {
    match object {
        Object::Worker(worker) | Object::Group(worker) => Some(worker.clone()),
        _ => None,
    }
}

pub(crate) fn worker_or_group(object: &Object) -> Option<(AnonRpcWorker, bool)> {
    match object {
        Object::Worker(worker) => Some((worker.clone(), false)),
        Object::Group(group) => Some((group.clone(), true)),
        _ => None,
    }
}

pub(crate) fn pool(object: &Object) -> Option<WorkerPool> {
    match object {
        Object::Pool(pool) => Some(pool.clone()),
        _ => None,
    }
}

pub(crate) fn operation(object: &Object) -> Option<Arc<Operation>> {
    match object {
        Object::Operation(operation) => Some(operation.clone()),
        _ => None,
    }
}

pub(crate) fn body(object: &Object) -> Option<Arc<ResponseBody>> {
    match object {
        Object::Body(body) => Some(body.clone()),
        _ => None,
    }
}

pub(crate) fn request_body(object: &Object) -> Option<Arc<RequestBody>> {
    match object {
        Object::RequestBody(body) => Some(body.clone()),
        _ => None,
    }
}

pub(crate) fn provider(object: &Object) -> Option<Arc<Provider>> {
    match object {
        Object::Provider(provider) => Some(provider.clone()),
        _ => None,
    }
}

pub(crate) fn http_provider(object: &Object) -> Option<Arc<HttpRpcProvider>> {
    match object {
        Object::HttpProvider(provider) => Some(provider.clone()),
        _ => None,
    }
}
