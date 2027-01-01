use std::time::Duration;

use anon_rpc::{
    AnonRpcWorker, Error, ErrorCode, GroupOptions, ReplacingOptions, WorkerPool, WorkerPoolOptions,
};
use hyper::{StatusCode, body::Bytes};
use json::Value as Json;
use tokio::time::{sleep, timeout};

use super::{
    PROMPTLY, Server, get, ok_server, read_text,
    replacing::{Answer, Route, Workers, every, fetch, millis, route, streaming_server},
    serve, text,
};

const WORKER_POOL: &str = include_str!("../../../src/tests/fixtures/worker-pool.json");

fn pool(workers: &Workers, options: WorkerPoolOptions) -> WorkerPool {
    WorkerPool::new(workers.start(), options).unwrap()
}

fn budget(max_workers: usize, spare: usize) -> WorkerPoolOptions {
    let mut options = WorkerPoolOptions::new(max_workers);
    options.spare = spare;
    options
}

fn holding(held: &Server) -> Route {
    let port = held.port;
    route(move |to| if to == port { Answer::Hang } else { Answer::Ok })
}

fn spawn_fetch(
    worker: AnonRpcWorker,
    server: &Server,
) -> tokio::task::JoinHandle<Result<String, Error>> {
    let request = get(&server.url("/"));
    tokio::spawn(async move { Ok(read_text(worker.fetch(request).await?).await) })
}

struct Case<'c> {
    name: &'c str,
    workers: Workers,
    pool: WorkerPool,
    server: &'c Server,
    held: &'c Server,
    calls: Vec<tokio::task::JoinHandle<Result<String, Error>>>,
}

fn index(n: &Json) -> usize {
    usize::try_from(n.as_u64().unwrap()).unwrap()
}

async fn settle() {
    sleep(Duration::from_millis(50)).await;
}

impl Case<'_> {
    fn group(&self, key: &Json) -> Result<AnonRpcWorker, Error> {
        self.pool.group(key.as_str().unwrap())
    }

    async fn step(&mut self, step: &Json) {
        let context = format!("{}: {step}", self.name);
        if let Some(key) = step.get("call") {
            let to = if step["hold"] == true {
                self.held
            } else {
                self.server
            };
            let (group, request) = (self.group(key), get(&to.url("/")));
            self.calls.push(tokio::spawn(async move {
                Ok::<_, Error>(read_text(group?.fetch(request).await?).await)
            }));
            settle().await;
        } else if let Some(key) = step.get("group") {
            self.group(key).unwrap();
            settle().await;
        } else if let Some(key) = step.get("ready") {
            self.group(key).unwrap().ready().await.unwrap();
        } else if let Some(n) = step.get("abort") {
            self.calls[index(n)].abort();
            settle().await;
        } else if let Some(n) = step.get("answers") {
            let call = timeout(PROMPTLY, &mut self.calls[index(n)]).await;
            call.expect(&context).unwrap().expect(&context);
        } else if let Some(n) = step.get("fails") {
            let call = timeout(PROMPTLY, &mut self.calls[index(n)]).await;
            let error = call.expect(&context).unwrap().expect_err(&context);
            assert_eq!(error.code().as_str(), step["code"], "{context}");
        } else if let Some(fail) = step.get("failStarts") {
            self.workers.start_as(Some(*fail != true));
        } else if let Some(ms) = step["idle"].as_u64() {
            sleep(Duration::from_millis(ms)).await;
        } else if let Some(key) = step.get("closeGroup") {
            self.group(key).unwrap().close();
            settle().await;
        } else if step.get("closePool").is_some() {
            self.pool.close();
            settle().await;
        } else if let Some(n) = step.get("started") {
            assert_eq!(self.workers.count(), index(n), "{context}");
        } else {
            for (field, closed) in [("closed", true), ("open", false)] {
                for n in step[field].as_array().into_iter().flatten() {
                    let seen = if closed {
                        self.workers.closes(index(n), self.server).await
                    } else {
                        self.workers.closed(index(n), self.server).await
                    };
                    assert_eq!(seen, closed, "{context}");
                }
            }
        }
    }
}

#[tokio::test]
async fn worker_pools_match_the_shared_cases() {
    let fixture: Json = json::from_str(WORKER_POOL).unwrap();
    let cases = fixture["cases"].as_array().unwrap();
    assert_ne!(cases.len(), 0);
    println!("worker-pool.json: {} cases", cases.len());
    let server = ok_server().await;
    let held = ok_server().await;
    for case in cases {
        let workers = Workers::new(vec![holding(&held)]);
        let mut options = budget(
            index(&case["maxWorkers"]),
            index(&case.get("spare").cloned().unwrap_or(0.into())),
        );
        if let Some(ms) = case["idleCloseMs"].as_u64() {
            options.idle_close = Some(millis(ms));
        }
        let mut run = Case {
            name: case["name"].as_str().unwrap(),
            pool: pool(&workers, options),
            workers,
            server: &server,
            held: &held,
            calls: Vec::new(),
        };
        for step in case["steps"].as_array().unwrap() {
            run.step(step).await;
        }
    }
}

#[tokio::test]
async fn a_drained_worker_stays_open_while_a_response_body_is_still_being_read() {
    let server = ok_server().await;
    let (slow, chunks) = streaming_server().await;
    let workers = Workers::new(vec![every(Answer::Ok)]);
    let pool = pool(&workers, budget(1, 0));
    let a = pool.group("a").unwrap();
    let response = timeout(PROMPTLY, a.fetch(get(&slow.url("/"))))
        .await
        .unwrap()
        .unwrap();
    chunks.send(Bytes::from_static(b"part ")).await.unwrap();
    let b = spawn_fetch(pool.group("b").unwrap(), &server);
    sleep(Duration::from_millis(50)).await;
    assert_eq!(workers.count(), 1, "b waits while a's body arrives");
    assert_eq!(pool.waiting_for_tests().await, 1);
    chunks.send(Bytes::from_static(b"of a")).await.unwrap();
    drop(chunks);
    assert_eq!(read_text(response).await, "part of a");
    assert_eq!(timeout(PROMPTLY, b).await.unwrap().unwrap().unwrap(), "ok");
    assert!(workers.closes(0, &server).await);
    assert_eq!(pool.waiting_for_tests().await, 0);
    pool.close();
}

#[tokio::test]
async fn a_drained_worker_closes_call_timeout_after_it_was_drained_read_or_not() {
    let server = ok_server().await;
    let (slow, _chunks) = streaming_server().await;
    let workers = Workers::new(vec![every(Answer::Ok)]);
    let mut options = budget(1, 0);
    options.call_timeout = Some(millis(500));
    let pool = pool(&workers, options);
    let a = pool.group("a").unwrap();
    let _unread = timeout(PROMPTLY, a.fetch(get(&slow.url("/"))))
        .await
        .unwrap()
        .unwrap();
    let b = spawn_fetch(pool.group("b").unwrap(), &server);
    sleep(Duration::from_millis(100)).await;
    assert_eq!(workers.count(), 1, "open until the deadline");
    assert!(!workers.closed(0, &server).await);
    assert_eq!(timeout(PROMPTLY, b).await.unwrap().unwrap().unwrap(), "ok");
    assert!(workers.closes(0, &server).await);
    pool.close();
}

#[tokio::test]
async fn a_drained_worker_waits_for_no_body_an_ended_response_holds() {
    let server = serve(|request: hyper::Request<_>| async move {
        if request.uri().path() == "/empty" {
            text(StatusCode::NO_CONTENT, "")
        } else {
            text(StatusCode::OK, "ok")
        }
    })
    .await;
    let workers = Workers::new(vec![every(Answer::Ok)]);
    let pool = pool(&workers, budget(1, 0));
    let a = pool.group("a").unwrap();
    let _unread = timeout(PROMPTLY, a.fetch(get(&server.url("/empty"))))
        .await
        .unwrap()
        .unwrap();
    let b = spawn_fetch(pool.group("b").unwrap(), &server);
    assert_eq!(timeout(PROMPTLY, b).await.unwrap().unwrap().unwrap(), "ok");
    pool.close();
}

#[tokio::test]
async fn a_group_that_asks_while_a_spare_starts_takes_its_place() {
    let workers = Workers::new(vec![every(Answer::Ok)]);
    workers.start_as(None);
    let mut options = budget(1, 1);
    options.ready_timeout = Some(millis(2_000));
    let pool = pool(&workers, options);
    pool.group("first").unwrap();
    timeout(PROMPTLY, async {
        while workers.count() == 0 {
            sleep(Duration::from_millis(1)).await;
        }
    })
    .await
    .expect("the spare starts");

    let a = pool.group("a").unwrap();
    let ready = tokio::spawn(async move { a.ready().await });
    sleep(Duration::from_millis(50)).await;
    assert_eq!(pool.waiting_for_tests().await, 0, "the spare is a's place");
    workers.open(0);

    timeout(PROMPTLY, ready).await.unwrap().unwrap().unwrap();
    assert_eq!(workers.count(), 1);
    pool.close();
}

#[tokio::test]
async fn a_groups_idle_close_overrides_the_pools() {
    let server = ok_server().await;
    let workers = Workers::new(vec![every(Answer::Ok)]);
    let mut options = budget(2, 0);
    options.idle_close = Some(millis(50));
    let pool = pool(&workers, options);
    let mut kept = GroupOptions::default();
    kept.idle_close = Some(Duration::from_secs(10));
    pool.group_with("kept", kept)
        .unwrap()
        .ready()
        .await
        .unwrap();
    sleep(Duration::from_millis(150)).await;
    assert!(!workers.closed(0, &server).await);
    pool.close();
}

#[tokio::test]
async fn a_worker_retired_from_a_dead_route_frees_its_place_for_the_groups_next_worker() {
    let server = ok_server().await;
    let workers = Workers::new(vec![every(Answer::Fail), every(Answer::Ok)]);
    let pool = pool(&workers, budget(1, 0));
    let a = pool.group("a").unwrap();
    assert!(fetch(&a, &server).await.is_err());
    assert!(workers.closes(0, &server).await);
    assert_eq!(fetch(&a, &server).await.unwrap(), "ok");
    pool.close();
}

#[tokio::test]
async fn a_pool_refuses_a_budget_it_cannot_keep() {
    let workers = Workers::new(vec![every(Answer::Ok)]);
    for options in [budget(0, 0), budget(1, 2), budget(4097, 0)] {
        let error = WorkerPool::new(workers.start(), options).unwrap_err();
        assert_eq!(error.code(), ErrorCode::Unsupported);
    }
}

#[tokio::test]
async fn a_closed_pool_makes_no_group() {
    let workers = Workers::new(vec![every(Answer::Ok)]);
    let pool = pool(&workers, budget(1, 0));
    pool.close();
    assert_eq!(pool.group("a").unwrap_err().code(), ErrorCode::Closed);
}

#[tokio::test]
async fn every_call_carries_one_empty_user_agent_after_the_hosts_headers() {
    let server = serve(|request: hyper::Request<_>| async move {
        let seen: Vec<String> = request
            .headers()
            .iter()
            .map(|(name, value)| format!("{name}={}", value.to_str().unwrap()))
            .collect();
        text(StatusCode::OK, seen.join("\n"))
    })
    .await;
    let workers = Workers::new(vec![every(Answer::Ok)]);
    let pool = pool(&workers, budget(2, 0));
    let replacing = AnonRpcWorker::replacing(workers.start(), ReplacingOptions::default());
    let plain = workers.start()();
    for worker in [plain, replacing, pool.group("a").unwrap()] {
        let request = get(&server.url("/"))
            .header("x-first", "1")
            .and_then(|request| request.header("User-Agent", "host/1.0"))
            .and_then(|request| request.header("x-last", "2"))
            .and_then(|request| request.header("user-agent", "again"))
            .unwrap();
        let response = timeout(PROMPTLY, worker.fetch(request))
            .await
            .unwrap()
            .unwrap();
        let seen = read_text(response).await;
        let seen: Vec<&str> = seen.lines().collect();
        let agents: Vec<&&str> = seen
            .iter()
            .filter(|line| line.starts_with("user-agent="))
            .collect();
        assert_eq!(agents, [&"user-agent="], "{seen:?}");
        let at = |header: &str| seen.iter().position(|line| *line == header).unwrap();
        assert!(at("x-first=1") < at("x-last=2"), "{seen:?}");
        assert!(at("x-last=2") < at("user-agent="), "{seen:?}");
    }
    pool.close();
}
