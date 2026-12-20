use crate::conn::Conn;
use serde_json::{Value, json};
use std::collections::HashMap;
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::{Arc, Mutex, PoisonError};
use std::time::{Duration, Instant};

const CALL: Duration = Duration::from_secs(30);
const STARTUP_DEADLINE: Duration = Duration::from_secs(60);
const STARTUP_POLL: Duration = Duration::from_millis(250);
const ENDPOINT_POLL: Duration = Duration::from_millis(50);
const HTTP_READ_TIMEOUT: Duration = Duration::from_secs(120);
const PROFILE_REMOVE_TRIES_MAX: u32 = 5;
const PROFILE_REMOVE_RETRY: Duration = Duration::from_millis(100);
const CONSOLE_LINES_MAX: usize = 200;
const CONSOLE_LINE_CHARS_MAX: usize = 300;
const IOS_SIMULATOR_DEFAULT: &str = "4DB6CDAE-2534-4EB8-8F18-A2ABBB2DBA67";
const ANDROID_SERIAL_DEFAULT: &str = "emulator-5554";
const BIDI_CAPTURE_KEY: &str = "";
const BIDI_LISTENING: &str = "WebDriver BiDi listening on ";
const HEAD_END: &[u8] = b"\r\n\r\n";
const STDERR_LOG: &str = "bench-stderr.log";
const WINDOW_WIDTH: u32 = 1280;
const WINDOW_HEIGHT: u32 = 900;
const WEBSOCKET_HANDSHAKE_METHOD: &str = "GET";
const APPLESS_STATIC_PATH: &str = "/robots.txt";

#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) enum Engine {
    Chrome,
    Firefox,
    IosSafari,
    AndroidChrome,
}

pub(crate) fn ios_simulator() -> String {
    std::env::var("IOS_SIMULATOR").unwrap_or_else(|_| IOS_SIMULATOR_DEFAULT.into())
}

pub(crate) fn android_serial() -> String {
    std::env::var("ANDROID_SERIAL").unwrap_or_else(|_| ANDROID_SERIAL_DEFAULT.into())
}

pub(crate) static LOOPBACK_ICE: std::sync::atomic::AtomicBool =
    std::sync::atomic::AtomicBool::new(false);

static SAFARI_ONE_SESSION: Mutex<()> = Mutex::new(());
static ANDROID_ONE_PAGE: Mutex<()> = Mutex::new(());

impl Engine {
    pub(crate) fn parse(name: &str) -> Result<Self, String> {
        match name {
            "chrome" => Ok(Self::Chrome),
            "firefox" => Ok(Self::Firefox),
            "ios-safari" => Ok(Self::IosSafari),
            "android-chrome" => Ok(Self::AndroidChrome),
            other => Err(format!("unknown browser {other}")),
        }
    }

    pub(crate) fn name(self) -> &'static str {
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

#[derive(Clone, Debug)]
pub(crate) struct Direct {
    pub(crate) method: String,
    pub(crate) url: String,
    pub(crate) body: Option<String>,
}

#[derive(Default)]
struct Captured {
    root_of_session: HashMap<String, String>,
    requests: HashMap<String, Vec<Direct>>,
    console: HashMap<String, Vec<String>>,
}

pub(crate) struct Browser {
    pub(crate) engine: Engine,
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
    pub(crate) fn launch(engine: Engine) -> Result<Self, String> {
        Self::launch_binary(engine, None)
    }

    pub(crate) fn launch_binary(engine: Engine, binary: Option<&str>) -> Result<Self, String> {
        match engine {
            Engine::Chrome | Engine::Firefox => Self::launch_desktop(engine, binary),
            Engine::IosSafari => Self::launch_ios_safari(),
            Engine::AndroidChrome => Self::attach_android(),
        }
    }

    fn launch_desktop(engine: Engine, binary: Option<&str>) -> Result<Self, String> {
        let profile = new_profile()?;
        let program = binary.unwrap_or(engine.binary());
        let mut command = Command::new(program);
        if engine == Engine::Chrome {
            chrome_args(&mut command, &profile);
        } else {
            firefox_args(&mut command, &profile, binary.is_some())?;
        }
        let log =
            std::fs::File::create(profile.join(STDERR_LOG)).map_err(|e| format!("log: {e}"))?;
        command
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(log);
        let child = command.spawn().map_err(|e| format!("{program}: {e}"))?;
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
        let turn = SAFARI_ONE_SESSION
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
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
        let session = safari_session(port)?;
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
        let turn = ANDROID_ONE_PAGE
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        let port = open_android_chrome(&android_serial())?;
        let url = android_debugger_url(port)?;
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

    pub(crate) fn new_page(&self, preload: &str, capture: bool) -> Result<Page, String> {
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
                let tab = android_open_tab(conn)?;
                self.cdp_page_in(conn, &tab, None, preload, capture)
            }
            (Backend::Debug(conn), _) => {
                let reply = conn.call("Target.createBrowserContext", json!({}), None, CALL)?;
                let context = reply_str(&reply, "browserContextId")?;
                let target = create_target(conn, Some(context.as_str()), true)?;
                self.cdp_page_in(conn, &target, Some(context), preload, capture)
            }
        }
    }

    fn cdp_page_in(
        &self,
        conn: &Arc<Conn>,
        target: &str,
        context: Option<String>,
        preload: &str,
        capture: bool,
    ) -> Result<Page, String> {
        let session = attach_target(conn, target)?;
        let on = Some(session.as_str());
        self.captured
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .root_of_session
            .insert(session.clone(), session.clone());
        conn.call("Page.enable", json!({}), on, CALL)?;
        conn.call("Runtime.enable", json!({}), on, CALL)?;
        add_preload(conn, on, preload)?;
        if capture {
            conn.call("Network.enable", json!({}), on, CALL)?;
        }
        conn.call("Target.setAutoAttach", auto_attach(), on, CALL)?;
        Ok(Page {
            captured: self.captured.clone(),
            kind: PageKind::Cdp {
                conn: conn.clone(),
                session,
                context,
                capture,
                preload: preload.to_owned(),
                device_loopback: self.engine == Engine::AndroidChrome,
            },
        })
    }

    fn new_bidi_page(
        &self,
        conn: &Arc<Conn>,
        preload: &str,
        capture: bool,
    ) -> Result<Page, String> {
        let reply = conn.call("browser.createUserContext", json!({}), None, CALL)?;
        let user = reply_str(&reply, "userContext")?;
        conn.call(
            "script.addPreloadScript",
            json!({ "functionDeclaration": preload, "userContexts": [user] }),
            None,
            CALL,
        )?;
        let context = bidi_window(conn, &user)?;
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

    pub(crate) fn close(mut self) {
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
            let profile = std::mem::take(&mut self.profile);
            std::thread::spawn(move || remove_profile(&profile));
        }
    }
}

fn chrome_args(command: &mut Command, profile: &Path) {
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

fn firefox_args(
    command: &mut Command,
    profile: &Path,
    playwright_build: bool,
) -> Result<(), String> {
    let mut prefs = FIREFOX_PREFS.to_owned();
    if LOOPBACK_ICE.load(std::sync::atomic::Ordering::SeqCst) {
        prefs.push_str(FIREFOX_LOOPBACK_PREFS);
    }
    std::fs::write(profile.join("user.js"), prefs).map_err(|e| format!("user.js: {e}"))?;
    command.args(["--headless", "--no-remote", "--profile"]);
    command.arg(profile);
    command.arg("--remote-debugging-port=0");
    if playwright_build {
        command.env("MOZ_APP_DATA", profile);
    }
    Ok(())
}

fn safari_session(port: u16) -> Result<String, String> {
    let capabilities = json!({
        "browserName": "Safari", "platformName": "iOS",
        "safari:useSimulator": true, "safari:deviceUDID": ios_simulator(),
    });
    let body = json!({ "capabilities": { "alwaysMatch": capabilities } });
    let began = Instant::now();
    // Bound: ends when safaridriver opens a session or STARTUP_DEADLINE passes.
    loop {
        match webdriver(port, "POST", "/session", &body) {
            Ok(value) => return Ok(str_at(&value, "/sessionId").unwrap_or("").to_owned()),
            Err(error) if began.elapsed() > STARTUP_DEADLINE => {
                return Err(format!("safaridriver session: {error}"));
            }
            Err(_) => std::thread::sleep(STARTUP_POLL),
        }
    }
}

fn open_android_chrome(serial: &str) -> Result<u16, String> {
    adb(serial, &["shell", "am", "force-stop", "com.android.chrome"])?;
    adb(
        serial,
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
        serial,
        &[
            "forward",
            &format!("tcp:{port}"),
            "localabstract:chrome_devtools_remote",
        ],
    )?;
    Ok(port)
}

fn android_debugger_url(port: u16) -> Result<String, String> {
    let began = Instant::now();
    // Bound: ends when Android Chrome opens its debugging socket or STARTUP_DEADLINE passes.
    loop {
        let found = http_get(port, "/json/version").ok().and_then(|text| {
            let value: Value = serde_json::from_str(&text).ok()?;
            str_at(&value, "/webSocketDebuggerUrl").map(str::to_owned)
        });
        if let Some(url) = found {
            return Ok(url);
        }
        if began.elapsed() > STARTUP_DEADLINE {
            return Err("Android Chrome opened no debugging socket".into());
        }
        std::thread::sleep(STARTUP_POLL);
    }
}

fn str_at<'a>(value: &'a Value, pointer: &str) -> Option<&'a str> {
    value.pointer(pointer).and_then(Value::as_str)
}

fn reply_str(reply: &Value, key: &str) -> Result<String, String> {
    reply
        .get(key)
        .and_then(Value::as_str)
        .map(str::to_owned)
        .ok_or_else(|| format!("no {key}"))
}

fn auto_attach() -> Value {
    json!({ "autoAttach": true, "waitForDebuggerOnStart": true, "flatten": true })
}

fn android_open_tab(conn: &Conn) -> Result<String, String> {
    let targets = conn.call("Target.getTargets", json!({}), None, CALL)?;
    targets
        .get("targetInfos")
        .and_then(Value::as_array)
        .and_then(|list| list.iter().find(|t| str_at(t, "/type") == Some("page")))
        .and_then(|t| str_at(t, "/targetId"))
        .map(str::to_owned)
        .ok_or_else(|| "no tab open".to_owned())
}

fn create_target(conn: &Conn, context: Option<&str>, sized: bool) -> Result<String, String> {
    let target = match context {
        Some(context) if sized => json!({
            "url": "about:blank", "browserContextId": context, "newWindow": true,
            "width": WINDOW_WIDTH, "height": WINDOW_HEIGHT,
        }),
        Some(context) => {
            json!({ "url": "about:blank", "browserContextId": context, "newWindow": true })
        }
        None => json!({ "url": "about:blank" }),
    };
    let reply = conn.call("Target.createTarget", target, None, CALL)?;
    reply_str(&reply, "targetId")
}

fn attach_target(conn: &Conn, target: &str) -> Result<String, String> {
    let reply = conn.call(
        "Target.attachToTarget",
        json!({ "targetId": target, "flatten": true }),
        None,
        CALL,
    )?;
    reply_str(&reply, "sessionId")
}

fn add_preload(conn: &Conn, on: Option<&str>, preload: &str) -> Result<(), String> {
    conn.call(
        "Page.addScriptToEvaluateOnNewDocument",
        json!({ "source": format!("({preload})()") }),
        on,
        CALL,
    )
    .map(|_| ())
}

fn bidi_window(conn: &Conn, user: &str) -> Result<String, String> {
    let reply = conn.call(
        "browsingContext.create",
        json!({ "type": "window", "userContext": user }),
        None,
        CALL,
    )?;
    reply_str(&reply, "context")
}

pub(crate) fn sweep_profiles() {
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

fn remove_profile(profile: &Path) {
    for _ in 0..PROFILE_REMOVE_TRIES_MAX {
        if std::fs::remove_dir_all(profile).is_ok() || !profile.exists() {
            return;
        }
        std::thread::sleep(PROFILE_REMOVE_RETRY);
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
            Engine::Firefox => bidi_event(&sink, &event),
            _ => cdp_event(conn, &sink, &event),
        }),
    )
    .map_err(|e| format!("connect {url}: {e}"))
}

fn free_port() -> Result<u16, String> {
    let listener = std::net::TcpListener::bind("127.0.0.1:0").map_err(|e| e.to_string())?;
    Ok(listener.local_addr().map_err(|e| e.to_string())?.port())
}

pub(crate) fn adb(serial: &str, args: &[&str]) -> Result<String, String> {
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
        .set_read_timeout(Some(HTTP_READ_TIMEOUT))
        .map_err(|e| e.to_string())?;
    write!(
        stream,
        "{method} {path} HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\nConnection: close\r\nContent-Type: application/json\r\nContent-Length: {}\r\n\r\n{body}",
        body.len()
    )
    .map_err(|e| e.to_string())?;
    read_response(&mut stream).map_err(|e| e.to_string())
}

fn stated_body(data: &[u8]) -> Option<String> {
    let at = data.windows(HEAD_END.len()).position(|w| w == HEAD_END)?;
    let (head, rest) = data.split_at_checked(at)?;
    let head = String::from_utf8_lossy(head).to_ascii_lowercase();
    let length = head.lines().find_map(|line| {
        line.strip_prefix("content-length:")
            .and_then(|v| v.trim().parse::<usize>().ok())
    })?;
    let body = rest.get(HEAD_END.len()..)?.get(..length)?;
    Some(String::from_utf8_lossy(body).into_owned())
}

fn body_at_eof(data: &[u8]) -> std::io::Result<String> {
    let text = String::from_utf8_lossy(data);
    let Some((head, rest)) = text.split_once("\r\n\r\n") else {
        return Err(std::io::Error::other("no HTTP head"));
    };
    let chunked = head
        .to_ascii_lowercase()
        .contains("transfer-encoding: chunked");
    Ok(if chunked {
        unchunk(rest)
    } else {
        rest.to_owned()
    })
}

fn read_response(stream: &mut impl Read) -> std::io::Result<String> {
    let mut data = Vec::new();
    let mut chunk = [0u8; 8192];
    // Bound: ends at a stated length, at EOF, or at a read error such as the read timeout.
    loop {
        if let Some(body) = stated_body(&data) {
            return Ok(body);
        }
        let read = stream.read(&mut chunk)?;
        let Some(fresh) = chunk.get(..read).filter(|fresh| !fresh.is_empty()) else {
            return body_at_eof(&data);
        };
        data.extend_from_slice(fresh);
    }
}

fn unchunk(text: &str) -> String {
    let mut out = String::new();
    let mut rest = text;
    // Bound: each pass consumes one chunk of the finite text.
    while let Some((size, after)) = rest.split_once("\r\n") {
        let Ok(size) = usize::from_str_radix(size.trim(), 16) else {
            break;
        };
        if size == 0 {
            break;
        }
        let Some((chunk, next)) = after.split_at_checked(size) else {
            break;
        };
        out.push_str(chunk);
        rest = next.trim_start_matches("\r\n");
    }
    out
}

fn http_get(port: u16, path: &str) -> Result<String, String> {
    http(port, "GET", path, "")
}

fn webdriver(port: u16, method: &str, path: &str, body: &Value) -> Result<Value, String> {
    let body = if body.is_null() {
        String::new()
    } else {
        body.to_string()
    };
    let text = http(port, method, path, &body)?;
    let value: Value = serde_json::from_str(&text).map_err(|e| format!("{path}: {e}: {text}"))?;
    let value = value.get("value").cloned().unwrap_or_default();
    if let Some(error) = str_at(&value, "/error") {
        return Err(format!(
            "{error}: {}",
            str_at(&value, "/message").unwrap_or("")
        ));
    }
    Ok(value)
}

struct SafariSession {
    port: u16,
    session: String,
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
        let mut focus = self.focus.lock().unwrap_or_else(PoisonError::into_inner);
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

const FIREFOX_LOOPBACK_PREFS: &str = "user_pref(\"media.peerconnection.ice.loopback\", true);\nuser_pref(\"media.peerconnection.ice.obfuscate_host_addresses\", false);\n";

fn wait_for_endpoint(engine: Engine, profile: &Path) -> Result<String, String> {
    let began = Instant::now();
    // Bound: ends when the browser names its endpoint or STARTUP_DEADLINE passes.
    while began.elapsed() < STARTUP_DEADLINE {
        let found = match engine {
            Engine::Chrome => std::fs::read_to_string(profile.join("DevToolsActivePort"))
                .ok()
                .and_then(|text| parse_devtools_port(&text)),
            _ => std::fs::read_to_string(profile.join(STDERR_LOG))
                .ok()
                .and_then(|text| parse_bidi_line(&text)),
        };
        if let Some(url) = found {
            return Ok(url);
        }
        std::thread::sleep(ENDPOINT_POLL);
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
    let (_, rest) = text.split_once(BIDI_LISTENING)?;
    let url = rest.split_whitespace().next()?;
    Some(format!("{url}/session"))
}

fn cdp_event(conn: &Conn, captured: &Mutex<Captured>, event: &Value) {
    let session = str_at(event, "/sessionId").unwrap_or("");
    match str_at(event, "/method").unwrap_or("") {
        "Target.attachedToTarget" => {
            let child = str_at(event, "/params/sessionId").unwrap_or("");
            cdp_attached(conn, captured, session, child);
        }
        "Network.requestWillBeSent" => {
            let request = event.pointer("/params/request").unwrap_or(&Value::Null);
            let direct = Direct {
                method: str_at(request, "/method").unwrap_or("").to_owned(),
                url: str_at(request, "/url").unwrap_or("").to_owned(),
                body: str_at(request, "/postData").map(str::to_owned),
            };
            keep_request(captured, session, direct);
        }
        "Network.webSocketCreated" => {
            let direct = Direct {
                method: WEBSOCKET_HANDSHAKE_METHOD.to_owned(),
                url: str_at(event, "/params/url").unwrap_or("").to_owned(),
                body: None,
            };
            keep_request(captured, session, direct);
        }
        "Runtime.consoleAPICalled" => cdp_console(captured, session, event),
        _ => {}
    }
}

fn cdp_attached(conn: &Conn, captured: &Mutex<Captured>, session: &str, child: &str) {
    let mut state = captured.lock().unwrap_or_else(PoisonError::into_inner);
    let Some(root) = state.root_of_session.get(session).cloned() else {
        return;
    };
    state.root_of_session.insert(child.to_owned(), root);
    drop(state);
    conn.post("Network.enable", json!({}), Some(child));
    conn.post("Runtime.enable", json!({}), Some(child));
    conn.post("Target.setAutoAttach", auto_attach(), Some(child));
    conn.post("Runtime.runIfWaitingForDebugger", json!({}), Some(child));
}

fn keep_request(captured: &Mutex<Captured>, session: &str, direct: Direct) {
    let mut state = captured.lock().unwrap_or_else(PoisonError::into_inner);
    if let Some(root) = state.root_of_session.get(session).cloned() {
        state.requests.entry(root).or_default().push(direct);
    }
}

fn cdp_console(captured: &Mutex<Captured>, session: &str, event: &Value) {
    let kind = str_at(event, "/params/type").unwrap_or("");
    if !matches!(kind, "error" | "warning") {
        return;
    }
    let parts: Vec<String> = event
        .pointer("/params/args")
        .and_then(Value::as_array)
        .map(|args| {
            args.iter()
                .map(|a| {
                    str_at(a, "/value").map_or_else(
                        || str_at(a, "/description").unwrap_or("").to_owned(),
                        str::to_owned,
                    )
                })
                .collect()
        })
        .unwrap_or_default();
    keep_console(captured, session, &format!("{kind}: {}", parts.join(" ")));
}

fn keep_console(captured: &Mutex<Captured>, session: &str, text: &str) {
    let mut state = captured.lock().unwrap_or_else(PoisonError::into_inner);
    let root = state
        .root_of_session
        .get(session)
        .cloned()
        .unwrap_or_else(|| session.to_owned());
    let list = state.console.entry(root).or_default();
    if list.len() < CONSOLE_LINES_MAX {
        list.push(text.chars().take(CONSOLE_LINE_CHARS_MAX).collect());
    }
}

fn bidi_event(captured: &Mutex<Captured>, event: &Value) {
    match str_at(event, "/method") {
        Some("network.beforeRequestSent") => {
            let request = event.pointer("/params/request").unwrap_or(&Value::Null);
            let direct = Direct {
                method: str_at(request, "/method").unwrap_or("").to_owned(),
                url: str_at(request, "/url").unwrap_or("").to_owned(),
                body: None,
            };
            captured
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .requests
                .entry(BIDI_CAPTURE_KEY.to_owned())
                .or_default()
                .push(direct);
        }
        Some("log.entryAdded") => {
            let level = str_at(event, "/params/level").unwrap_or("");
            if matches!(level, "error" | "warn") {
                let text = str_at(event, "/params/text").unwrap_or("");
                keep_console(captured, BIDI_CAPTURE_KEY, &format!("{level}: {text}"));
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
        device_loopback: bool,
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

pub(crate) struct Page {
    captured: Arc<Mutex<Captured>>,
    kind: PageKind,
}

fn origin_of(url: &str) -> Option<&str> {
    let (scheme, rest) = url.split_once("://")?;
    let host_len = rest.find('/').unwrap_or(rest.len());
    url.get(..scheme.len() + "://".len() + host_len)
}

fn reverse_device_port(url: &str) -> Result<(), String> {
    let port = origin_of(url)
        .and_then(|origin| origin.rsplit(':').next())
        .ok_or("no port")?;
    let rule = format!("tcp:{port}");
    adb(&android_serial(), &["reverse", &rule, &rule]).map(|_| ())
}

fn safari_navigate(
    session: &SafariSession,
    window: &str,
    preload: &str,
    seeded: &Mutex<bool>,
    url: &str,
) -> Result<(), String> {
    let mut seeded = seeded.lock().unwrap_or_else(PoisonError::into_inner);
    if !*seeded {
        let origin = origin_of(url).ok_or("no origin")?;
        session.in_window(
            window,
            "POST",
            "/url",
            &json!({ "url": format!("{origin}{APPLESS_STATIC_PATH}") }),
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

fn safari_new_tab(session: &SafariSession) -> Result<String, String> {
    let reply = webdriver(
        session.port,
        "POST",
        &format!("/session/{}/window/new", session.session),
        &json!({ "type": "tab" }),
    )?;
    str_at(&reply, "/handle")
        .map(str::to_owned)
        .ok_or_else(|| "no window handle".to_owned())
}

impl Page {
    pub(crate) fn navigate(&self, url: &str) -> Result<(), String> {
        match &self.kind {
            PageKind::Cdp {
                conn,
                session,
                device_loopback,
                ..
            } => {
                if *device_loopback {
                    reverse_device_port(url)?;
                }
                let reply =
                    conn.call("Page.navigate", json!({ "url": url }), Some(session), CALL)?;
                match str_at(&reply, "/errorText") {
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
            } => safari_navigate(session, window, preload, seeded, url),
        }
    }

    pub(crate) fn eval(&self, expression: &str) -> Result<Value, String> {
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
                        str_at(detail, "/exception/description")
                            .or(str_at(detail, "/text"))
                            .unwrap_or("?")
                    ));
                }
                str_at(&reply, "/result/value").map(str::to_owned)
            }
            PageKind::Bidi { conn, context, .. } => {
                let reply = conn.call(
                    "script.evaluate",
                    json!({ "expression": wrapped, "target": { "context": context }, "awaitPromise": true, "resultOwnership": "none" }),
                    None,
                    CALL,
                )?;
                if str_at(&reply, "/type") == Some("exception") {
                    let thrown = reply
                        .pointer("/exceptionDetails/text")
                        .unwrap_or(&Value::Null);
                    return Err(format!("page threw: {thrown}"));
                }
                str_at(&reply, "/result/value").map(str::to_owned)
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

    pub(crate) fn throttle_cpu(&self, rate: f64) -> Result<(), String> {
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

    pub(crate) fn sibling(&self) -> Result<Page, String> {
        let kind = match &self.kind {
            PageKind::Cdp {
                conn,
                context,
                capture,
                preload,
                device_loopback,
                ..
            } => {
                let target = create_target(conn, context.as_deref(), false)?;
                let session = attach_target(conn, &target)?;
                let on = Some(session.as_str());
                conn.call("Page.enable", json!({}), on, CALL)?;
                add_preload(conn, on, preload)?;
                PageKind::Cdp {
                    conn: conn.clone(),
                    session,
                    context: context.clone(),
                    capture: *capture,
                    preload: preload.clone(),
                    device_loopback: *device_loopback,
                }
            }
            PageKind::Bidi { conn, user, .. } => PageKind::Bidi {
                conn: conn.clone(),
                context: bidi_window(conn, user)?,
                user: user.clone(),
            },
            PageKind::Safari {
                session, preload, ..
            } => PageKind::Safari {
                session: session.clone(),
                window: safari_new_tab(session)?,
                preload: preload.clone(),
                seeded: Mutex::new(true),
            },
        };
        Ok(Page {
            captured: self.captured.clone(),
            kind,
        })
    }

    pub(crate) fn requests(&self) -> Vec<Direct> {
        self.captured
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .requests
            .get(self.capture_key())
            .cloned()
            .unwrap_or_default()
    }

    pub(crate) fn console(&self) -> Vec<String> {
        self.captured
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .console
            .get(self.capture_key())
            .cloned()
            .unwrap_or_default()
    }

    fn capture_key(&self) -> &str {
        match &self.kind {
            PageKind::Cdp { session, .. } => session,
            _ => BIDI_CAPTURE_KEY,
        }
    }
}

#[cfg(test)]
mod tests {
    use serde_json::Value;

    use super::{origin_of, parse_bidi_line, parse_devtools_port, read_response, unchunk};

    fn cases<'a>(vectors: &'a Value, key: &str) -> &'a [Value] {
        let cases = vectors[key].as_array().unwrap();
        assert!(!cases.is_empty(), "browser.json has no {key} cases");
        cases
    }

    fn text<'a>(case: &'a Value, key: &str) -> &'a str {
        case[key].as_str().unwrap()
    }

    #[test]
    fn reads_what_browsers_print_and_serve() {
        let vectors: Value = serde_json::from_str(include_str!("../vectors/browser.json")).unwrap();
        for case in cases(&vectors, "devtools_port") {
            let url = parse_devtools_port(text(case, "text"));
            assert_eq!(url.as_deref(), case["url"].as_str(), "{}", case["name"]);
        }
        for case in cases(&vectors, "bidi_line") {
            let url = parse_bidi_line(text(case, "text"));
            assert_eq!(url.as_deref(), case["url"].as_str(), "{}", case["name"]);
        }
        for case in cases(&vectors, "origin") {
            let origin = origin_of(text(case, "url"));
            assert_eq!(origin, case["origin"].as_str(), "{}", case["name"]);
        }
        for case in cases(&vectors, "response") {
            let mut raw = text(case, "raw").as_bytes();
            let body = read_response(&mut raw).unwrap();
            assert_eq!(body, text(case, "body"), "{}", case["name"]);
        }
        for case in cases(&vectors, "unchunk") {
            assert_eq!(
                unchunk(text(case, "text")),
                text(case, "body"),
                "{}",
                case["name"]
            );
        }
    }
}
