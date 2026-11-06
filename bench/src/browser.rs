//! Stock browsers over their own debugging protocols: Chrome over CDP.

use crate::conn::Conn;
use serde_json::{Value, json};
use std::collections::HashMap;
use std::path::PathBuf;
use std::process::{Child, Command, Stdio};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

const CALL: Duration = Duration::from_secs(30);

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Engine {
    Chrome,
}

/// Lets WebRTC reach loopback, for a lane with a relay in front of its gateway. It
/// changes which candidates a browser offers, so only those lanes turn it on.
pub static LOOPBACK_ICE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

impl Engine {
    pub fn parse(name: &str) -> Result<Self, String> {
        match name {
            "chrome" => Ok(Self::Chrome),
            other => Err(format!("unknown browser {other}")),
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            Self::Chrome => "chrome",
        }
    }

    fn binary(self) -> &'static str {
        match self {
            Self::Chrome => "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome",
        }
    }
}

/// A request that a page or any of its frames and workers sent itself.
#[derive(Clone, Debug)]
pub struct Direct {
    pub method: String,
    pub url: String,
    pub body: Option<String>,
}

#[derive(Default)]
struct Captured {
    /// CDP: a child session's root session.
    roots: HashMap<String, String>,
    /// By root session, or `""` for BiDi, which runs one page per browser when
    /// capturing.
    requests: HashMap<String, Vec<Direct>>,
    /// Console errors and warnings, by the same key.
    console: HashMap<String, Vec<String>>,
}

pub struct Browser {
    pub engine: Engine,
    child: Option<Child>,
    profile: PathBuf,
    backend: Backend,
    captured: Arc<Mutex<Captured>>,
}

enum Backend {
    Debug(Arc<Conn>),
}

static PROFILE: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

fn new_profile() -> Result<PathBuf, String> {
    let n = PROFILE.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("anon-rpc-bench-{}-{n}", std::process::id()));
    std::fs::create_dir_all(&dir).map_err(|e| format!("profile: {e}"))?;
    Ok(dir)
}

impl Browser {
    pub fn launch(engine: Engine) -> Result<Self, String> {
        Self::launch_binary(engine, None)
    }

    /// `binary` replaces the stock build, for a lane that needs another one.
    pub fn launch_binary(engine: Engine, binary: Option<&str>) -> Result<Self, String> {
        match engine {
            Engine::Chrome => Self::launch_desktop(engine, binary),
        }
    }

    fn launch_desktop(engine: Engine, binary: Option<&str>) -> Result<Self, String> {
        let profile = new_profile()?;
        let mut command = Command::new(binary.unwrap_or(engine.binary()));
        match engine {
            Engine::Chrome => {
                command.args([
                    "--headless=new",
                    "--remote-debugging-port=0",
                    "--no-first-run",
                    "--no-default-browser-check",
                    "--use-mock-keychain",
                    "--password-store=basic",
                    "--disable-background-networking",
                    "--disable-background-timer-throttling",
                    "--disable-backgrounding-occluded-windows",
                    "--disable-renderer-backgrounding",
                    "--disable-component-update",
                    "--disable-sync",
                    "--window-size=1280,900",
                    "about:blank",
                ]);
                command.arg(format!("--user-data-dir={}", profile.display()));
                if LOOPBACK_ICE.load(std::sync::atomic::Ordering::SeqCst) {
                    command.arg("--allow-loopback-in-peer-connection");
                }
            }
        }
        let log = std::fs::File::create(profile.join("bench-stderr.log"))
            .map_err(|e| format!("log: {e}"))?;
        command
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(log);
        let child = command
            .spawn()
            .map_err(|e| format!("{}: {e}", binary.unwrap_or(engine.binary())))?;
        let mut guard = Guard {
            child: Some(child),
            profile: profile.clone(),
        };
        let url = wait_for_endpoint(engine, &profile)?;
        let captured = Arc::new(Mutex::new(Captured::default()));
        let conn = connect_events(&url, engine, &captured)?;
        Ok(Self {
            engine,
            child: guard.child.take(),
            profile,
            backend: Backend::Debug(conn),
            captured,
        })
    }

    /// A page in a context of its own, with `preload` set to run in each new
    /// document.
    pub fn new_page(&self, preload: &str, capture: bool) -> Result<Page, String> {
        match (&self.backend, self.engine) {
            (Backend::Debug(conn), _) => {
                let context = conn.call("Target.createBrowserContext", json!({}), None, CALL)?
                    ["browserContextId"]
                    .as_str()
                    .ok_or("no browserContextId")?
                    .to_owned();
                self.cdp_page_in(conn, Some(context), preload, capture)
            }
        }
    }

    fn cdp_page_in(
        &self,
        conn: &Arc<Conn>,
        context: Option<String>,
        preload: &str,
        capture: bool,
    ) -> Result<Page, String> {
        let mut target = json!({ "url": "about:blank" });
        if let Some(context) = &context {
            target["browserContextId"] = json!(context);
            target["newWindow"] = json!(true);
            target["width"] = json!(1280);
            target["height"] = json!(900);
        }
        let target = conn.call("Target.createTarget", target, None, CALL)?["targetId"]
            .as_str()
            .ok_or("no targetId")?
            .to_owned();
        let session = conn.call(
            "Target.attachToTarget",
            json!({ "targetId": target, "flatten": true }),
            None,
            CALL,
        )?["sessionId"]
            .as_str()
            .ok_or("no sessionId")?
            .to_owned();
        let on = Some(session.as_str());
        self.captured
            .lock()
            .unwrap()
            .roots
            .insert(session.clone(), session.clone());
        conn.call("Page.enable", json!({}), on, CALL)?;
        conn.call("Runtime.enable", json!({}), on, CALL)?;
        conn.call(
            "Page.addScriptToEvaluateOnNewDocument",
            json!({ "source": format!("({preload})()") }),
            on,
            CALL,
        )?;
        if capture {
            conn.call("Network.enable", json!({}), on, CALL)?;
        }
        // Child frames and workers log, and with `capture` send, on sessions of
        // their own.
        conn.call(
            "Target.setAutoAttach",
            json!({ "autoAttach": true, "waitForDebuggerOnStart": true, "flatten": true }),
            on,
            CALL,
        )?;
        Ok(Page {
            captured: self.captured.clone(),
            kind: PageKind::Cdp {
                conn: conn.clone(),
                session,
                context,
                capture,
                preload: preload.to_owned(),
            },
        })
    }

    /// Ends the browser at once: a sample is over, so nothing it holds matters.
    pub fn close(mut self) {
        if let Some(child) = &mut self.child {
            let _ = child.kill();
            let _ = child.wait();
        }
        if !self.profile.as_os_str().is_empty() {
            // Deleting a profile takes over a second, which a sample needn't wait
            // for. `sweep_profiles` catches any left at exit.
            let profile = std::mem::take(&mut self.profile);
            std::thread::spawn(move || remove_profile(&profile));
        }
    }
}

/// Removes what this process's browsers left behind.
pub fn sweep_profiles() {
    let prefix = format!("anon-rpc-bench-{}-", std::process::id());
    let Ok(entries) = std::fs::read_dir(std::env::temp_dir()) else {
        return;
    };
    for entry in entries.flatten() {
        if entry.file_name().to_string_lossy().starts_with(&prefix) {
            remove_profile(&entry.path());
        }
    }
}

/// A browser's helpers can write for a moment after it dies.
fn remove_profile(profile: &std::path::Path) {
    for _ in 0..5 {
        if std::fs::remove_dir_all(profile).is_ok() || !profile.exists() {
            return;
        }
        std::thread::sleep(Duration::from_millis(100));
    }
}

fn connect_events(
    url: &str,
    engine: Engine,
    captured: &Arc<Mutex<Captured>>,
) -> Result<Arc<Conn>, String> {
    let sink = captured.clone();
    Conn::connect(
        url,
        Box::new(move |conn, event| match engine {
            _ => cdp_event(conn, &sink, event),
        }),
    )
    .map_err(|e| format!("connect {url}: {e}"))
}

/// Stops a browser that never finished starting.
struct Guard {
    child: Option<Child>,
    profile: PathBuf,
}

impl Drop for Guard {
    fn drop(&mut self) {
        if let Some(child) = &mut self.child {
            let _ = child.kill();
            let _ = child.wait();
            remove_profile(&self.profile);
        }
    }
}

fn wait_for_endpoint(engine: Engine, profile: &std::path::Path) -> Result<String, String> {
    let began = Instant::now();
    while began.elapsed() < Duration::from_secs(60) {
        let found = match engine {
            Engine::Chrome => std::fs::read_to_string(profile.join("DevToolsActivePort"))
                .ok()
                .and_then(|text| parse_devtools_port(&text)),
        };
        if let Some(url) = found {
            return Ok(url);
        }
        std::thread::sleep(Duration::from_millis(50));
    }
    Err(format!("{} opened no debugging endpoint", engine.name()))
}

fn parse_devtools_port(text: &str) -> Option<String> {
    let mut lines = text.lines();
    let port = lines.next()?.trim();
    let path = lines.next()?.trim();
    (!port.is_empty() && !path.is_empty()).then(|| format!("ws://127.0.0.1:{port}{path}"))
}

fn cdp_event(conn: &Conn, captured: &Mutex<Captured>, event: Value) {
    let method = event["method"].as_str().unwrap_or("");
    let session = event["sessionId"].as_str().unwrap_or("");
    match method {
        "Target.attachedToTarget" => {
            let child = event["params"]["sessionId"].as_str().unwrap_or("");
            let mut state = captured.lock().unwrap();
            let Some(root) = state.roots.get(session).cloned() else {
                return;
            };
            state.roots.insert(child.to_owned(), root);
            drop(state);
            conn.post("Network.enable", json!({}), Some(child));
            conn.post("Runtime.enable", json!({}), Some(child));
            conn.post(
                "Target.setAutoAttach",
                json!({ "autoAttach": true, "waitForDebuggerOnStart": true, "flatten": true }),
                Some(child),
            );
            conn.post("Runtime.runIfWaitingForDebugger", json!({}), Some(child));
        }
        "Network.requestWillBeSent" => {
            let request = &event["params"]["request"];
            let direct = Direct {
                method: request["method"].as_str().unwrap_or("").to_owned(),
                url: request["url"].as_str().unwrap_or("").to_owned(),
                body: request["postData"].as_str().map(str::to_owned),
            };
            let mut state = captured.lock().unwrap();
            if let Some(root) = state.roots.get(session).cloned() {
                state.requests.entry(root).or_default().push(direct);
            }
        }
        // A WebSocket's handshake isn't a request here, though BiDi reports it as a GET.
        "Network.webSocketCreated" => {
            let direct = Direct {
                method: "GET".to_owned(),
                url: event["params"]["url"].as_str().unwrap_or("").to_owned(),
                body: None,
            };
            let mut state = captured.lock().unwrap();
            if let Some(root) = state.roots.get(session).cloned() {
                state.requests.entry(root).or_default().push(direct);
            }
        }
        "Runtime.consoleAPICalled" => {
            let kind = event["params"]["type"].as_str().unwrap_or("");
            if matches!(kind, "error" | "warning") {
                let parts: Vec<String> = event["params"]["args"]
                    .as_array()
                    .map(|args| {
                        args.iter()
                            .map(|a| {
                                a["value"].as_str().map_or_else(
                                    || a["description"].as_str().unwrap_or("").to_owned(),
                                    str::to_owned,
                                )
                            })
                            .collect()
                    })
                    .unwrap_or_default();
                keep_console(captured, session, &format!("{kind}: {}", parts.join(" ")));
            }
        }
        _ => {}
    }
}

fn keep_console(captured: &Mutex<Captured>, session: &str, text: &str) {
    let mut state = captured.lock().unwrap();
    let root = state
        .roots
        .get(session)
        .cloned()
        .unwrap_or_else(|| session.to_owned());
    let list = state.console.entry(root).or_default();
    if list.len() < 200 {
        list.push(text.chars().take(300).collect());
    }
}

enum PageKind {
    Cdp {
        conn: Arc<Conn>,
        session: String,
        context: Option<String>,
        capture: bool,
        preload: String,
    },
}

pub struct Page {
    captured: Arc<Mutex<Captured>>,
    kind: PageKind,
}

impl Page {
    pub fn navigate(&self, url: &str) -> Result<(), String> {
        match &self.kind {
            PageKind::Cdp { conn, session, .. } => {
                let reply =
                    conn.call("Page.navigate", json!({ "url": url }), Some(session), CALL)?;
                match reply["errorText"].as_str() {
                    Some(error) => Err(format!("navigate {url}: {error}")),
                    None => Ok(()),
                }
            }
        }
    }

    /// Evaluates an expression and returns its value, by way of JSON. A promise
    /// is awaited.
    pub fn eval(&self, expression: &str) -> Result<Value, String> {
        let wrapped = format!("(async () => JSON.stringify(await ({expression})))()");
        let text = match &self.kind {
            PageKind::Cdp { conn, session, .. } => {
                let reply = conn.call(
                    "Runtime.evaluate",
                    json!({ "expression": wrapped, "awaitPromise": true, "returnByValue": true }),
                    Some(session),
                    CALL,
                )?;
                if let Some(detail) = reply.get("exceptionDetails") {
                    return Err(format!(
                        "page threw: {}",
                        detail["exception"]["description"]
                            .as_str()
                            .or(detail["text"].as_str())
                            .unwrap_or("?")
                    ));
                }
                reply["result"]["value"].as_str().map(str::to_owned)
            }
        };
        let Some(text) = text else {
            return Ok(Value::Null);
        };
        let value: Value = serde_json::from_str(&text).map_err(|e| format!("eval result: {e}"))?;
        if let Some(thrown) = value.get("__thrown") {
            return Err(format!("page threw: {thrown}"));
        }
        Ok(value)
    }

    /// Another page in the same context, sharing this page's storage.
    pub fn sibling(&self) -> Result<Page, String> {
        match &self.kind {
            PageKind::Cdp {
                conn,
                context,
                capture,
                preload,
                ..
            } => {
                let mut target = json!({ "url": "about:blank" });
                if let Some(context) = context {
                    target["browserContextId"] = json!(context);
                    target["newWindow"] = json!(true);
                }
                let target = conn.call("Target.createTarget", target, None, CALL)?["targetId"]
                    .as_str()
                    .ok_or("no targetId")?
                    .to_owned();
                let session = conn.call(
                    "Target.attachToTarget",
                    json!({ "targetId": target, "flatten": true }),
                    None,
                    CALL,
                )?["sessionId"]
                    .as_str()
                    .ok_or("no sessionId")?
                    .to_owned();
                let on = Some(session.as_str());
                conn.call("Page.enable", json!({}), on, CALL)?;
                conn.call(
                    "Page.addScriptToEvaluateOnNewDocument",
                    json!({ "source": format!("({preload})()") }),
                    on,
                    CALL,
                )?;
                Ok(Page {
                    captured: self.captured.clone(),
                    kind: PageKind::Cdp {
                        conn: conn.clone(),
                        session,
                        context: context.clone(),
                        capture: *capture,
                        preload: preload.clone(),
                    },
                })
            }
        }
    }

    /// The requests captured so far for this page.
    pub fn requests(&self) -> Vec<Direct> {
        self.captured
            .lock()
            .unwrap()
            .requests
            .get(self.capture_key())
            .cloned()
            .unwrap_or_default()
    }

    /// The console errors and warnings so far.
    pub fn console(&self) -> Vec<String> {
        self.captured
            .lock()
            .unwrap()
            .console
            .get(self.capture_key())
            .cloned()
            .unwrap_or_default()
    }

    fn capture_key(&self) -> &str {
        match &self.kind {
            PageKind::Cdp { session, .. } => session,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reads_chromes_devtools_port_file() {
        let text = "60123\n/devtools/browser/8c1f2d0e-0d5a-4a2e-9a55-5b3c1d7a9e10\n";
        assert_eq!(
            parse_devtools_port(text).unwrap(),
            "ws://127.0.0.1:60123/devtools/browser/8c1f2d0e-0d5a-4a2e-9a55-5b3c1d7a9e10"
        );
        assert_eq!(parse_devtools_port("60123\n"), None);
    }
}
