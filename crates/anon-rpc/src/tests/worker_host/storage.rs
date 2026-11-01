//! The guest's storage: persistence, namespaces and prefixes.

use super::{ask, guest, guest_with, serving};

const STORAGE: &str = r#"(() => {
const { storage } = anonRpcWorker;
const text = (bytes) => new TextDecoder().decode(bytes);
async function handle(call) {
  const url = new URL(call.url);
  const key = url.searchParams.get("key");
  const prefix = url.searchParams.get("prefix") ?? undefined;
  switch (url.pathname) {
    case "/set": return storage.set(key, new TextEncoder().encode(url.searchParams.get("value"))).then(() => "ok");
    case "/get": { const value = await storage.get(key); return value === undefined ? "undefined" : text(value); }
    case "/has": return String(await storage.has(key));
    case "/delete": return storage.delete(key).then(() => "ok");
    case "/list": { const keys = []; for await (const k of storage.list({ prefix })) keys.push(k); return keys.join(","); }
    case "/clear": return storage.clear({ prefix }).then(() => "ok");
    case "/numeric": return storage.has(1).then(() => "accepted", (e) => e.name);
  }
}
return handle;
})()"#;

#[tokio::test]
async fn storage_persists_per_namespace_and_honours_prefixes() {
    let first = guest(&serving(STORAGE));
    let dir = first.storage.path().to_owned();
    let worker = &first.worker;
    assert_eq!(
        ask(worker, "http://s.invalid/get?key=absent").await,
        "undefined"
    );
    for key in ["a", "p/1", "p/2", "q/1"] {
        assert_eq!(
            ask(
                worker,
                &format!("http://s.invalid/set?key={key}&value=v{key}")
            )
            .await,
            "ok"
        );
    }
    assert_eq!(
        ask(worker, "http://s.invalid/list?prefix=p/").await,
        "p/1,p/2"
    );
    assert_eq!(ask(worker, "http://s.invalid/has?key=q/1").await, "true");
    worker.close();

    let reopened = guest_with(&serving(STORAGE), |init| init.storage_dir = dir.clone());
    let worker = &reopened.worker;
    assert_eq!(ask(worker, "http://s.invalid/get?key=a").await, "va");
    assert_eq!(ask(worker, "http://s.invalid/clear?prefix=p/").await, "ok");
    for key in ["n", "n%00a", "n%00b"] {
        let set = format!("http://s.invalid/set?key={key}&value=v");
        assert_eq!(ask(worker, &set).await, "ok");
    }
    assert_eq!(
        ask(worker, "http://s.invalid/list?prefix=n%00").await,
        "n\0a,n\0b"
    );
    assert_eq!(ask(worker, "http://s.invalid/clear?prefix=n").await, "ok");
    assert_eq!(ask(worker, "http://s.invalid/numeric").await, "TypeError");
    assert_eq!(ask(worker, "http://s.invalid/list").await, "a,q/1");
    assert_eq!(ask(worker, "http://s.invalid/delete?key=a").await, "ok");
    assert_eq!(ask(worker, "http://s.invalid/has?key=a").await, "false");

    let other = format!("{}\n// another bundle, another namespace", serving(STORAGE));
    let other = guest_with(&other, |init| init.storage_dir = dir.clone());
    assert_eq!(
        ask(&other.worker, "http://s.invalid/get?key=q/1").await,
        "undefined"
    );
    assert_eq!(ask(&other.worker, "http://s.invalid/list").await, "");
    assert_eq!(ask(worker, "http://s.invalid/get?key=q/1").await, "vq/1");
}
