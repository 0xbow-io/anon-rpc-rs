//! Stock browsers over their own debugging protocols: Chrome and Android Chrome
//! over CDP, Firefox over WebDriver BiDi, iOS Safari through `safaridriver`.

use crate::conn::Conn;
use serde_json::{Value, json};
use std::collections::HashMap;
use std::io::{Read, Write};
use std::path::PathBuf;
use std::process::{Child, Command, Stdio};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

const CALL: Duration = Duration::from_secs(30);

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Engine {
    Chrome,
    Firefox,
    /// Mobile Safari in the simulator named by `IOS_SIMULATOR`. One session at a
    /// time, so samples queue for it.
    IosSafari,
    /// Chrome on the device named by `ANDROID_SERIAL`. One page at a time, so
    /// samples queue for it.
    AndroidChrome,
}

/// The iOS simulator the device lanes use.
pub fn ios_simulator() -> String {
    std::env::var("IOS_SIMULATOR").unwrap_or_else(|_| "4DB6CDAE-2534-4EB8-8F18-A2ABBB2DBA67".into())
}

/// The Android device the device lanes use.
pub fn android_serial() -> String {
    std::env::var("ANDROID_SERIAL").unwrap_or_else(|_| "emulator-5554".into())
}

/// Lets WebRTC reach loopback, for a lane with a relay in front of its gateway. It
/// changes which candidates a browser offers, so only those lanes turn it on.
pub static LOOPBACK_ICE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

static SAFARI: Mutex<()> = Mutex::new(());
static ANDROID: Mutex<()> = Mutex::new(());

impl Engine {
    pub fn parse(name: &str) -> Result<Self, String> {
        match name {
            "chrome" => Ok(Self::Chrome),
            "firefox" => Ok(Self::Firefox),
            "ios-safari" => Ok(Self::IosSafari),
            "android-chrome" => Ok(Self::AndroidChrome),
            other => Err(format!("unknown browser {other}")),
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            Self::Chrome => "chrome",
            Self::Firefox => "firefox",
            Self::IosSafari => "ios-safari",
            Self::AndroidChrome => "android-chrome",
        }
    }

    fn binary(self) -> &'static str {
        match self {
            Self::Chrome => "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome",
            Self::Firefox => "/Applications/Firefox.app/Contents/MacOS/firefox",
            Self::IosSafari => "/usr/bin/safaridriver",
            Self::AndroidChrome => "adb",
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
    _turn: Option<std::sync::MutexGuard<'static, ()>>,
}

enum Backend {
    Debug(Arc<Conn>),
    Safari(Arc<SafariSession>),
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
            Engine::Chrome | Engine::Firefox => Self::launch_desktop(engine, binary),
            Engine::IosSafari => Self::launch_ios_safari(),
            Engine::AndroidChrome => Self::attach_android(),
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
            _ => {
                let mut prefs = FIREFOX_PREFS.to_owned();
                if LOOPBACK_ICE.load(std::sync::atomic::Ordering::SeqCst) {
                    prefs.push_str("user_pref(\"media.peerconnection.ice.loopback\", true);\nuser_pref(\"media.peerconnection.ice.obfuscate_host_addresses\", false);\n");
                }
                std::fs::write(profile.join("user.js"), prefs)
                    .map_err(|e| format!("user.js: {e}"))?;
                command.args(["--headless", "--no-remote", "--profile"]);
                command.arg(&profile);
                command.arg("--remote-debugging-port=0");
                // A Playwright build looks for its profile folder here on macOS.
                if binary.is_some() {
                    command.env("MOZ_APP_DATA", &profile);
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
        if engine == Engine::Firefox {
            conn.call("session.new", json!({ "capabilities": {} }), None, CALL)?;
        }
        Ok(Self {
            engine,
            child: guard.child.take(),
            profile,
            backend: Backend::Debug(conn),
            captured,
            _turn: None,
        })
    }

    fn launch_ios_safari() -> Result<Self, String> {
        let engine = Engine::IosSafari;
        let turn = SAFARI
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let port = free_port()?;
        let child = Command::new(engine.binary())
            .args(["-p", &port.to_string()])
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .spawn()
            .map_err(|e| format!("safaridriver: {e}"))?;
        let mut guard = Guard {
            child: Some(child),
            profile: PathBuf::new(),
        };
        let capabilities = json!({
            "browserName": "Safari", "platformName": "iOS",
            "safari:useSimulator": true, "safari:deviceUDID": ios_simulator(),
        });
        let began = Instant::now();
        let session = loop {
            match webdriver(
                port,
                "POST",
                "/session",
                &json!({ "capabilities": { "alwaysMatch": capabilities } }),
            ) {
                Ok(value) => break value["sessionId"].as_str().unwrap_or("").to_owned(),
                Err(error) if began.elapsed() > Duration::from_secs(60) => {
                    return Err(format!("safaridriver session: {error}"));
                }
                Err(_) => std::thread::sleep(Duration::from_millis(250)),
            }
        };
        let safari = Arc::new(SafariSession {
            port,
            session,
            focus: Mutex::new(String::new()),
        });
        Ok(Self {
            engine,
            child: guard.child.take(),
            profile: PathBuf::new(),
            backend: Backend::Safari(safari),
            captured: Arc::new(Mutex::new(Captured::default())),
            _turn: Some(turn),
        })
    }

    fn attach_android() -> Result<Self, String> {
        let turn = ANDROID
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let serial = android_serial();
        adb(
            &serial,
            &["shell", "am", "force-stop", "com.android.chrome"],
        )?;
        adb(
            &serial,
            &[
                "shell",
                "am",
                "start",
                "-a",
                "android.intent.action.VIEW",
                "-d",
                "http://127.0.0.1:1/",
                "com.android.chrome",
            ],
        )?;
        let port = free_port()?;
        adb(
            &serial,
            &[
                "forward",
                &format!("tcp:{port}"),
                "localabstract:chrome_devtools_remote",
            ],
        )?;
        let began = Instant::now();
        let url = loop {
            let found = http_get(port, "/json/version").ok().and_then(|text| {
                let value: Value = serde_json::from_str(&text).ok()?;
                value["webSocketDebuggerUrl"].as_str().map(str::to_owned)
            });
            if let Some(url) = found {
                break url;
            }
            if began.elapsed() > Duration::from_secs(60) {
                return Err("Android Chrome opened no debugging socket".into());
            }
            std::thread::sleep(Duration::from_millis(250));
        };
        let path = url.split_once("/devtools").map_or("", |(_, rest)| rest);
        let captured = Arc::new(Mutex::new(Captured::default()));
        let conn = connect_events(
            &format!("ws://127.0.0.1:{port}/devtools{path}"),
            Engine::Chrome,
            &captured,
        )?;
        Ok(Self {
            engine: Engine::AndroidChrome,
            child: None,
            profile: PathBuf::new(),
            backend: Backend::Debug(conn),
            captured,
            _turn: Some(turn),
        })
    }

    /// A page in a context of its own, with `preload` set to run in each new
    /// document.
    pub fn new_page(&self, preload: &str, capture: bool) -> Result<Page, String> {
        match (&self.backend, self.engine) {
            (Backend::Safari(session), _) => {
                let window = webdriver(
                    session.port,
                    "GET",
                    &format!("/session/{}/window", session.session),
                    &json!(null),
                )?;
                Ok(Page {
                    captured: self.captured.clone(),
                    kind: PageKind::Safari {
                        session: session.clone(),
                        window: window.as_str().unwrap_or("").to_owned(),
                        preload: preload.to_owned(),
                        seeded: Mutex::new(false),
                    },
                })
            }
            (Backend::Debug(conn), Engine::Firefox) => self.new_bidi_page(conn, preload, capture),
            (Backend::Debug(conn), Engine::AndroidChrome) => {
                self.cdp_page_in(conn, None, preload, capture)
            }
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
        let target = if self.engine == Engine::AndroidChrome {
            // Android Chrome has one profile and opens with a tab, which this uses.
            let targets = conn.call("Target.getTargets", json!({}), None, CALL)?;
            targets["targetInfos"]
                .as_array()
                .and_then(|list| list.iter().find(|t| t["type"] == "page"))
                .and_then(|t| t["targetId"].as_str())
                .ok_or("no tab open")?
                .to_owned()
        } else {
            let mut target = json!({ "url": "about:blank" });
            if let Some(context) = &context {
                target["browserContextId"] = json!(context);
                target["newWindow"] = json!(true);
                target["width"] = json!(1280);
                target["height"] = json!(900);
            }
            conn.call("Target.createTarget", target, None, CALL)?["targetId"]
                .as_str()
                .ok_or("no targetId")?
                .to_owned()
        };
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
                reverse: self.engine == Engine::AndroidChrome,
            },
        })
    }

    fn new_bidi_page(
        &self,
        conn: &Arc<Conn>,
        preload: &str,
        capture: bool,
    ) -> Result<Page, String> {
        let user = conn.call("browser.createUserContext", json!({}), None, CALL)?["userContext"]
            .as_str()
            .ok_or("no userContext")?
            .to_owned();
        conn.call(
            "script.addPreloadScript",
            json!({ "functionDeclaration": preload, "userContexts": [user] }),
            None,
            CALL,
        )?;
        let context = conn.call(
            "browsingContext.create",
            json!({ "type": "window", "userContext": user }),
            None,
            CALL,
        )?["context"]
            .as_str()
            .ok_or("no context")?
            .to_owned();
        let mut events = vec!["log.entryAdded"];
        if capture {
            events.push("network.beforeRequestSent");
        }
        conn.call(
            "session.subscribe",
            json!({ "events": events, "userContexts": [user] }),
            None,
            CALL,
        )?;
        Ok(Page {
            captured: self.captured.clone(),
            kind: PageKind::Bidi {
                conn: conn.clone(),
                context,
                user,
            },
        })
    }

    /// Ends the browser at once: a sample is over, so nothing it holds matters.
    pub fn close(mut self) {
        if let Backend::Safari(session) = &self.backend {
            let _ = webdriver(
                session.port,
                "DELETE",
                &format!("/session/{}", session.session),
                &json!(null),
            );
        }
        if self.engine == Engine::AndroidChrome {
            let _ = adb(
                &android_serial(),
                &["shell", "am", "force-stop", "com.android.chrome"],
            );
        }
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
            Engine::Firefox => bidi_event(&sink, event),
            _ => cdp_event(conn, &sink, event),
        }),
    )
    .map_err(|e| format!("connect {url}: {e}"))
}

fn free_port() -> Result<u16, String> {
    let listener = std::net::TcpListener::bind("127.0.0.1:0").map_err(|e| e.to_string())?;
    Ok(listener.local_addr().map_err(|e| e.to_string())?.port())
}

pub fn adb(serial: &str, args: &[&str]) -> Result<String, String> {
    let output = Command::new("adb")
        .args(["-s", serial])
        .args(args)
        .output()
        .map_err(|e| format!("adb: {e}"))?;
    if !output.status.success() {
        return Err(format!(
            "adb {}: {}",
            args.join(" "),
            String::from_utf8_lossy(&output.stderr).trim()
        ));
    }
    Ok(String::from_utf8_lossy(&output.stdout).into_owned())
}

fn http(port: u16, method: &str, path: &str, body: &str) -> Result<String, String> {
    let mut stream =
        std::net::TcpStream::connect(("127.0.0.1", port)).map_err(|e| e.to_string())?;
    stream
        .set_read_timeout(Some(Duration::from_secs(120)))
        .map_err(|e| e.to_string())?;
    write!(
        stream,
        "{method} {path} HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\nConnection: close\r\nContent-Type: application/json\r\nContent-Length: {}\r\n\r\n{body}",
        body.len()
    )
    .map_err(|e| e.to_string())?;
    read_response(&mut stream).map_err(|e| e.to_string())
}

/// A response's body. Some servers ignore `Connection: close`, so a stated length
/// ends the read.
fn read_response(stream: &mut impl Read) -> std::io::Result<String> {
    let mut data = Vec::new();
    let mut chunk = [0u8; 8192];
    loop {
        let at = data.windows(4).position(|w| w == b"\r\n\r\n");
        if let Some(at) = at {
            let head = String::from_utf8_lossy(&data[..at]).to_ascii_lowercase();
            let length = head.lines().find_map(|line| {
                line.strip_prefix("content-length:")
                    .and_then(|v| v.trim().parse::<usize>().ok())
            });
            if let Some(length) = length
                && data.len() >= at + 4 + length
            {
                return Ok(String::from_utf8_lossy(&data[at + 4..at + 4 + length]).into_owned());
            }
        }
        let read = stream.read(&mut chunk)?;
        if read == 0 {
            let text = String::from_utf8_lossy(&data);
            let Some((head, rest)) = text.split_once("\r\n\r\n") else {
                return Err(std::io::Error::other("no HTTP head"));
            };
            return Ok(
                if head
                    .to_ascii_lowercase()
                    .contains("transfer-encoding: chunked")
                {
                    unchunk(rest)
                } else {
                    rest.to_owned()
                },
            );
        }
        data.extend_from_slice(&chunk[..read]);
    }
}

fn unchunk(text: &str) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some((size, after)) = rest.split_once("\r\n") {
        let Ok(size) = usize::from_str_radix(size.trim(), 16) else {
            break;
        };
        if size == 0 || after.len() < size {
            break;
        }
        out.push_str(&after[..size]);
        rest = after[size..].trim_start_matches("\r\n");
    }
    out
}

fn http_get(port: u16, path: &str) -> Result<String, String> {
    http(port, "GET", path, "")
}

/// A WebDriver classic command, returning its `value`.
fn webdriver(port: u16, method: &str, path: &str, body: &Value) -> Result<Value, String> {
    let body = if body.is_null() {
        String::new()
    } else {
        body.to_string()
    };
    let text = http(port, method, path, &body)?;
    let value: Value = serde_json::from_str(&text).map_err(|e| format!("{path}: {e}: {text}"))?;
    let value = value["value"].clone();
    if let Some(error) = value.get("error").and_then(Value::as_str) {
        return Err(format!(
            "{error}: {}",
            value["message"].as_str().unwrap_or("")
        ));
    }
    Ok(value)
}

struct SafariSession {
    port: u16,
    session: String,
    /// The window the session is on. WebDriver has one focus per session.
    focus: Mutex<String>,
}

impl SafariSession {
    fn in_window(
        &self,
        window: &str,
        method: &str,
        path: &str,
        body: &Value,
    ) -> Result<Value, String> {
        let mut focus = self.focus.lock().unwrap();
        if *focus != window {
            webdriver(
                self.port,
                "POST",
                &format!("/session/{}/window", self.session),
                &json!({ "handle": window }),
            )?;
            window.clone_into(&mut focus);
        }
        webdriver(
            self.port,
            method,
            &format!("/session/{}{path}", self.session),
            body,
        )
    }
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

const FIREFOX_PREFS: &str = r#"user_pref("browser.shell.checkDefaultBrowser", false);
user_pref("datareporting.policy.dataSubmissionEnabled", false);
user_pref("app.update.enabled", false);
user_pref("browser.aboutwelcome.enabled", false);
"#;

fn wait_for_endpoint(engine: Engine, profile: &std::path::Path) -> Result<String, String> {
    let began = Instant::now();
    while began.elapsed() < Duration::from_secs(60) {
        let found = match engine {
            Engine::Chrome => std::fs::read_to_string(profile.join("DevToolsActivePort"))
                .ok()
                .and_then(|text| parse_devtools_port(&text)),
            _ => std::fs::read_to_string(profile.join("bench-stderr.log"))
                .ok()
                .and_then(|text| parse_bidi_line(&text)),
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

fn parse_bidi_line(text: &str) -> Option<String> {
    let at = text.find("WebDriver BiDi listening on ")?;
    let rest = &text[at + "WebDriver BiDi listening on ".len()..];
    let url = rest.split_whitespace().next()?;
    Some(format!("{url}/session"))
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

fn bidi_event(captured: &Mutex<Captured>, event: Value) {
    match event["method"].as_str() {
        Some("network.beforeRequestSent") => {
            let request = &event["params"]["request"];
            let direct = Direct {
                method: request["method"].as_str().unwrap_or("").to_owned(),
                url: request["url"].as_str().unwrap_or("").to_owned(),
                body: None,
            };
            captured
                .lock()
                .unwrap()
                .requests
                .entry(String::new())
                .or_default()
                .push(direct);
        }
        Some("log.entryAdded") => {
            let level = event["params"]["level"].as_str().unwrap_or("");
            if matches!(level, "error" | "warn") {
                let text = event["params"]["text"].as_str().unwrap_or("");
                keep_console(captured, "", &format!("{level}: {text}"));
            }
        }
        _ => {}
    }
}

enum PageKind {
    Cdp {
        conn: Arc<Conn>,
        session: String,
        context: Option<String>,
        capture: bool,
        preload: String,
        /// Whether the page's loopback is a device's, which needs the port carried over.
        reverse: bool,
    },
    Bidi {
        conn: Arc<Conn>,
        context: String,
        user: String,
    },
    Safari {
        session: Arc<SafariSession>,
        window: String,
        preload: String,
        seeded: Mutex<bool>,
    },
}

pub struct Page {
    captured: Arc<Mutex<Captured>>,
    kind: PageKind,
}

/// The origin of a URL, and whether it has one.
fn origin_of(url: &str) -> Option<&str> {
    let start = url.find("://")? + 3;
    let end = url[start..].find('/').map_or(url.len(), |at| start + at);
    Some(&url[..end])
}

impl Page {
    pub fn navigate(&self, url: &str) -> Result<(), String> {
        match &self.kind {
            PageKind::Cdp {
                conn,
                session,
                reverse,
                ..
            } => {
                if *reverse {
                    let port = origin_of(url)
                        .and_then(|origin| origin.rsplit(':').next())
                        .ok_or("no port")?;
                    let rule = format!("tcp:{port}");
                    adb(&android_serial(), &["reverse", &rule, &rule])?;
                }
                let reply =
                    conn.call("Page.navigate", json!({ "url": url }), Some(session), CALL)?;
                match reply["errorText"].as_str() {
                    Some(error) => Err(format!("navigate {url}: {error}")),
                    None => Ok(()),
                }
            }
            PageKind::Bidi { conn, context, .. } => conn
                .call(
                    "browsingContext.navigate",
                    json!({ "context": context, "url": url, "wait": "none" }),
                    None,
                    CALL,
                )
                .map(|_| ()),
            PageKind::Safari {
                session,
                window,
                preload,
                seeded,
            } => {
                // WebDriver classic has no preload, so the settings go in on a
                // page with no app, before the app's page loads. A small static
                // file is on every site: the server serves index.html otherwise,
                // which would start the app.
                let mut seeded = seeded.lock().unwrap();
                if !*seeded {
                    let origin = origin_of(url).ok_or("no origin")?;
                    session.in_window(
                        window,
                        "POST",
                        "/url",
                        &json!({ "url": format!("{origin}/robots.txt") }),
                    )?;
                    session.in_window(
                        window,
                        "POST",
                        "/execute/sync",
                        &json!({ "script": format!("({preload})()"), "args": [] }),
                    )?;
                    *seeded = true;
                }
                session
                    .in_window(window, "POST", "/url", &json!({ "url": url }))
                    .map(|_| ())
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
            PageKind::Bidi { conn, context, .. } => {
                let reply = conn.call(
                    "script.evaluate",
                    json!({ "expression": wrapped, "target": { "context": context }, "awaitPromise": true, "resultOwnership": "none" }),
                    None,
                    CALL,
                )?;
                if reply["type"].as_str() == Some("exception") {
                    return Err(format!("page threw: {}", reply["exceptionDetails"]["text"]));
                }
                reply["result"]["value"].as_str().map(str::to_owned)
            }
            PageKind::Safari {
                session, window, ..
            } => {
                let script = format!(
                    "const done = arguments[arguments.length - 1]; {wrapped}.then(done, (e) => done(JSON.stringify({{ __thrown: String(e) }})));"
                );
                let value = session.in_window(
                    window,
                    "POST",
                    "/execute/async",
                    &json!({ "script": script, "args": [] }),
                )?;
                value.as_str().map(str::to_owned)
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

    /// Slows this page's main thread and workers by `rate`, on Chrome. It stands
    /// in for a slow device, for one sample.
    pub fn throttle_cpu(&self, rate: f64) -> Result<(), String> {
        match &self.kind {
            PageKind::Cdp { conn, session, .. } => conn
                .call(
                    "Emulation.setCPUThrottlingRate",
                    json!({ "rate": rate }),
                    Some(session),
                    CALL,
                )
                .map(|_| ()),
            _ => Err("CPU throttling needs Chrome".into()),
        }
    }

    /// Another page in the same context, sharing this page's storage.
    pub fn sibling(&self) -> Result<Page, String> {
        match &self.kind {
            PageKind::Cdp {
                conn,
                context,
                capture,
                preload,
                reverse,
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
                        reverse: *reverse,
                    },
                })
            }
            PageKind::Bidi { conn, user, .. } => {
                let context = conn.call(
                    "browsingContext.create",
                    json!({ "type": "window", "userContext": user }),
                    None,
                    CALL,
                )?["context"]
                    .as_str()
                    .ok_or("no context")?
                    .to_owned();
                Ok(Page {
                    captured: self.captured.clone(),
                    kind: PageKind::Bidi {
                        conn: conn.clone(),
                        context,
                        user: user.clone(),
                    },
                })
            }
            PageKind::Safari {
                session, preload, ..
            } => {
                let reply = webdriver(
                    session.port,
                    "POST",
                    &format!("/session/{}/window/new", session.session),
                    &json!({ "type": "tab" }),
                )?;
                let window = reply["handle"]
                    .as_str()
                    .ok_or("no window handle")?
                    .to_owned();
                Ok(Page {
                    captured: self.captured.clone(),
                    kind: PageKind::Safari {
                        session: session.clone(),
                        window,
                        preload: preload.clone(),
                        seeded: Mutex::new(true),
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
            _ => "",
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

    #[test]
    fn reads_firefoxs_listening_line() {
        let text = "*** You are running in headless mode.\nWebDriver BiDi listening on ws://127.0.0.1:60503\n";
        assert_eq!(
            parse_bidi_line(text).unwrap(),
            "ws://127.0.0.1:60503/session"
        );
        assert_eq!(
            parse_bidi_line("*** You are running in headless mode.\n"),
            None
        );
    }

    #[test]
    fn reads_an_origin() {
        assert_eq!(
            origin_of("http://127.0.0.1:9200/explore?x=1"),
            Some("http://127.0.0.1:9200")
        );
        assert_eq!(
            origin_of("http://127.0.0.1:9200"),
            Some("http://127.0.0.1:9200")
        );
        assert_eq!(origin_of("about:blank"), None);
    }

    #[test]
    fn a_stated_length_ends_a_response() {
        let mut text: &[u8] = b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nokEXTRA";
        assert_eq!(read_response(&mut text).unwrap(), "ok");
        let mut chunked: &[u8] =
            b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n2\r\nok\r\n0\r\n\r\n";
        assert_eq!(read_response(&mut chunked).unwrap(), "ok");
    }

    #[test]
    fn joins_chunks() {
        assert_eq!(unchunk("3\r\nabc\r\n2\r\nde\r\n0\r\n\r\n"), "abcde");
    }
}
