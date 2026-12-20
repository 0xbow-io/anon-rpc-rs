use crate::conn::Conn;
use serde_json::{Value, json};
use std::cell::Cell;
use std::collections::{HashMap, HashSet, VecDeque};
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::OnceLock;
use std::sync::mpsc::{Receiver, SyncSender, sync_channel};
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
const RESPONSE_LEN_MAX: usize = 16 * 1024 * 1024;
const RESPONSE_CHUNK_LEN: usize = 8192;
const STDERR_LOG: &str = "bench-stderr.log";
const WINDOW_WIDTH: u32 = 1280;
const WINDOW_HEIGHT: u32 = 900;
const WEBSOCKET_HANDSHAKE_METHOD: &str = "GET";
const APPLESS_STATIC_PATH: &str = "/robots.txt";
const CAPTURE_MAILBOX_CAPACITY: usize = 256;
const SAFARI_MAILBOX_CAPACITY: usize = 16;
const TURN_MAILBOX_CAPACITY: usize = 16;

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

#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) enum Ice {
    Host,
    Loopback,
}

static SAFARI_TURNS: OnceLock<Turns> = OnceLock::new();
static ANDROID_TURNS: OnceLock<Turns> = OnceLock::new();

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
    captures: Captures,
    _turn: Option<Turn>,
}

enum Backend {
    Debug(Conn),
    Safari(SafariSession),
}

thread_local! {
    static PROFILES_MADE: Cell<u64> = const { Cell::new(0) };
}

fn new_profile() -> Result<PathBuf, String> {
    let n = PROFILES_MADE.with(|made| {
        let n = made.get();
        made.set(n + 1);
        n
    });
    let thread: String = format!("{:?}", std::thread::current().id())
        .chars()
        .filter(char::is_ascii_digit)
        .collect();
    let name = format!("anon-rpc-bench-{}-{thread}-{n}", std::process::id());
    let dir = std::env::temp_dir().join(name);
    std::fs::create_dir_all(&dir).map_err(|e| format!("profile: {e}"))?;
    Ok(dir)
}

impl Browser {
    pub(crate) fn launch(engine: Engine, ice: Ice) -> Result<Self, String> {
        Self::launch_binary(engine, None, ice)
    }

    pub(crate) fn launch_binary(
        engine: Engine,
        binary: Option<&str>,
        ice: Ice,
    ) -> Result<Self, String> {
        match engine {
            Engine::Chrome | Engine::Firefox => Self::launch_desktop(engine, binary, ice),
            Engine::IosSafari => Self::launch_ios_safari(),
            Engine::AndroidChrome => Self::attach_android(),
        }
    }

    fn launch_desktop(engine: Engine, binary: Option<&str>, ice: Ice) -> Result<Self, String> {
        let profile = new_profile()?;
        let program = binary.unwrap_or(engine.binary());
        let mut command = Command::new(program);
        if engine == Engine::Chrome {
            chrome_args(&mut command, &profile, ice);
        } else {
            firefox_args(&mut command, &profile, binary.is_some(), ice)?;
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
        let captures = Captures::start();
        let conn = connect_events(&url, engine, &captures)?;
        if engine == Engine::Firefox {
            conn.call("session.new", json!({ "capabilities": {} }), None, CALL)?;
        }
        Ok(Self {
            engine,
            child: guard.child.take(),
            profile,
            backend: Backend::Debug(conn),
            captures,
            _turn: None,
        })
    }

    fn launch_ios_safari() -> Result<Self, String> {
        let engine = Engine::IosSafari;
        let turn = SAFARI_TURNS.get_or_init(Turns::start).take();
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
        Ok(Self {
            engine,
            child: guard.child.take(),
            profile: PathBuf::new(),
            backend: Backend::Safari(SafariSession::start(port, session)),
            captures: Captures::start(),
            _turn: Some(turn),
        })
    }

    fn attach_android() -> Result<Self, String> {
        let turn = ANDROID_TURNS.get_or_init(Turns::start).take();
        let port = open_android_chrome(&android_serial())?;
        let url = android_debugger_url(port)?;
        let path = url.split_once("/devtools").map_or("", |(_, rest)| rest);
        let captures = Captures::start();
        let conn = connect_events(
            &format!("ws://127.0.0.1:{port}/devtools{path}"),
            Engine::Chrome,
            &captures,
        )?;
        Ok(Self {
            engine: Engine::AndroidChrome,
            child: None,
            profile: PathBuf::new(),
            backend: Backend::Debug(conn),
            captures,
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
                    captures: self.captures.clone(),
                    kind: PageKind::Safari {
                        session: session.clone(),
                        window: window.as_str().unwrap_or("").to_owned(),
                        preload: preload.to_owned(),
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
        conn: &Conn,
        target: &str,
        context: Option<String>,
        preload: &str,
        capture: bool,
    ) -> Result<Page, String> {
        let session = attach_target(conn, target)?;
        let on = Some(session.as_str());
        self.captures.tell(CaptureEvent::Root(session.clone()));
        conn.call("Page.enable", json!({}), on, CALL)?;
        conn.call("Runtime.enable", json!({}), on, CALL)?;
        add_preload(conn, on, preload)?;
        if capture {
            conn.call("Network.enable", json!({}), on, CALL)?;
        }
        conn.call("Target.setAutoAttach", auto_attach(), on, CALL)?;
        Ok(Page {
            captures: self.captures.clone(),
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

    fn new_bidi_page(&self, conn: &Conn, preload: &str, capture: bool) -> Result<Page, String> {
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
            captures: self.captures.clone(),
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

fn chrome_args(command: &mut Command, profile: &Path, ice: Ice) {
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
    if ice == Ice::Loopback {
        command.arg("--allow-loopback-in-peer-connection");
    }
}

fn firefox_args(
    command: &mut Command,
    profile: &Path,
    playwright_build: bool,
    ice: Ice,
) -> Result<(), String> {
    let mut prefs = FIREFOX_PREFS.to_owned();
    if ice == Ice::Loopback {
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

fn connect_events(url: &str, engine: Engine, captures: &Captures) -> Result<Conn, String> {
    let sink = captures.clone();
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

fn stated_body(data: &[u8], head_end: usize) -> Option<String> {
    let (head, rest) = data.split_at_checked(head_end)?;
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
    let mut chunk = [0u8; RESPONSE_CHUNK_LEN];
    let mut head_end = None;
    // Bound: ends at a stated length, at EOF, at a read error such as the read timeout, or at RESPONSE_LEN_MAX.
    loop {
        if let Some(at) = head_end
            && let Some(body) = stated_body(&data, at)
        {
            return Ok(body);
        }
        let read = stream.read(&mut chunk)?;
        let Some(fresh) = chunk.get(..read).filter(|fresh| !fresh.is_empty()) else {
            return body_at_eof(&data);
        };
        if data.len() + fresh.len() > RESPONSE_LEN_MAX {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidData,
                format!("HTTP response longer than {RESPONSE_LEN_MAX} bytes"),
            ));
        }
        let searched = data.len().saturating_sub(HEAD_END.len() - 1);
        data.extend_from_slice(fresh);
        head_end = head_end.or_else(|| {
            let fresh_start = data.get(searched..)?;
            let at = fresh_start
                .windows(HEAD_END.len())
                .position(|w| w == HEAD_END)?;
            Some(searched + at)
        });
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

#[derive(Clone)]
struct SafariSession {
    port: u16,
    session: String,
    mailbox: SyncSender<SafariCall>,
}

enum SafariCall {
    InWindow {
        window: String,
        method: &'static str,
        path: String,
        body: Value,
        reply: SyncSender<Result<Value, String>>,
    },
    Navigate {
        window: String,
        preload: String,
        url: String,
        reply: SyncSender<Result<(), String>>,
    },
    Seeded(String),
}

const SAFARI_GONE: &str = "the Safari session stopped";

impl SafariSession {
    fn start(port: u16, session: String) -> Self {
        let (mailbox, inbox) = sync_channel(SAFARI_MAILBOX_CAPACITY);
        let owner = SafariOwner {
            port,
            session: session.clone(),
            focus: String::new(),
            seeded: HashSet::new(),
        };
        std::thread::spawn(move || owner.serve(inbox));
        Self {
            port,
            session,
            mailbox,
        }
    }

    fn ask<T>(&self, call: SafariCall, answer: &Receiver<Result<T, String>>) -> Result<T, String> {
        self.mailbox
            .send(call)
            .map_err(|_| SAFARI_GONE.to_owned())?;
        answer
            .recv()
            .unwrap_or_else(|_| Err(SAFARI_GONE.to_owned()))
    }

    fn in_window(
        &self,
        window: &str,
        method: &'static str,
        path: &str,
        body: &Value,
    ) -> Result<Value, String> {
        let (reply, answer) = sync_channel(1);
        let call = SafariCall::InWindow {
            window: window.to_owned(),
            method,
            path: path.to_owned(),
            body: body.clone(),
            reply,
        };
        self.ask(call, &answer)
    }

    fn navigate(&self, window: &str, preload: &str, url: &str) -> Result<(), String> {
        let (reply, answer) = sync_channel(1);
        let call = SafariCall::Navigate {
            window: window.to_owned(),
            preload: preload.to_owned(),
            url: url.to_owned(),
            reply,
        };
        self.ask(call, &answer)
    }

    fn seeded(&self, window: &str) {
        let _ = self.mailbox.send(SafariCall::Seeded(window.to_owned()));
    }
}

struct SafariOwner {
    port: u16,
    session: String,
    focus: String,
    seeded: HashSet<String>,
}

impl SafariOwner {
    fn serve(mut self, inbox: Receiver<SafariCall>) {
        for call in inbox {
            match call {
                SafariCall::InWindow {
                    window,
                    method,
                    path,
                    body,
                    reply,
                } => {
                    let _ = reply.send(self.in_window(&window, method, &path, &body));
                }
                SafariCall::Navigate {
                    window,
                    preload,
                    url,
                    reply,
                } => {
                    let _ = reply.send(self.navigate(&window, &preload, &url));
                }
                SafariCall::Seeded(window) => {
                    self.seeded.insert(window);
                }
            }
        }
    }

    fn in_window(
        &mut self,
        window: &str,
        method: &str,
        path: &str,
        body: &Value,
    ) -> Result<Value, String> {
        if self.focus != window {
            webdriver(
                self.port,
                "POST",
                &format!("/session/{}/window", self.session),
                &json!({ "handle": window }),
            )?;
            window.clone_into(&mut self.focus);
        }
        webdriver(
            self.port,
            method,
            &format!("/session/{}{path}", self.session),
            body,
        )
    }

    fn navigate(&mut self, window: &str, preload: &str, url: &str) -> Result<(), String> {
        if !self.seeded.contains(window) {
            let origin = origin_of(url).ok_or("no origin")?;
            self.in_window(
                window,
                "POST",
                "/url",
                &json!({ "url": format!("{origin}{APPLESS_STATIC_PATH}") }),
            )?;
            self.in_window(
                window,
                "POST",
                "/execute/sync",
                &json!({ "script": format!("({preload})()"), "args": [] }),
            )?;
            self.seeded.insert(window.to_owned());
        }
        self.in_window(window, "POST", "/url", &json!({ "url": url }))
            .map(|_| ())
    }
}

struct Turns {
    mailbox: SyncSender<TurnRequest>,
}

enum TurnRequest {
    Take(SyncSender<()>),
    Give,
}

struct Turn {
    mailbox: SyncSender<TurnRequest>,
}

impl Turns {
    fn start() -> Self {
        let (mailbox, inbox) = sync_channel(TURN_MAILBOX_CAPACITY);
        std::thread::spawn(move || serve_turns(&inbox));
        Self { mailbox }
    }

    fn take(&self) -> Turn {
        let (granted, grant) = sync_channel(1);
        let sent = self.mailbox.send(TurnRequest::Take(granted));
        let got = sent.is_ok() && grant.recv().is_ok();
        assert!(got, "a device's turn owner stopped");
        Turn {
            mailbox: self.mailbox.clone(),
        }
    }
}

impl Drop for Turn {
    fn drop(&mut self) {
        let _ = self.mailbox.send(TurnRequest::Give);
    }
}

fn serve_turns(inbox: &Receiver<TurnRequest>) {
    let mut held = false;
    let mut waiting: VecDeque<SyncSender<()>> = VecDeque::new();
    for request in inbox {
        match request {
            TurnRequest::Take(granted) if !held => held = granted.send(()).is_ok(),
            TurnRequest::Take(granted) => waiting.push_back(granted),
            TurnRequest::Give => {
                held = false;
                // Bound: each pass pops one waiter, and the loop stops at the first that's still there.
                while let Some(next) = waiting.pop_front() {
                    if next.send(()).is_ok() {
                        held = true;
                        break;
                    }
                }
            }
        }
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

#[derive(Clone)]
struct Captures {
    mailbox: SyncSender<CaptureEvent>,
}

enum CaptureEvent {
    Root(String),
    Attached {
        parent: String,
        child: String,
        known: SyncSender<bool>,
    },
    Request {
        session: String,
        direct: Direct,
    },
    Keyed {
        key: String,
        direct: Direct,
    },
    Console {
        session: String,
        text: String,
    },
    Requests {
        key: String,
        reply: SyncSender<Vec<Direct>>,
    },
    Lines {
        key: String,
        reply: SyncSender<Vec<String>>,
    },
}

impl Captures {
    fn start() -> Self {
        let (mailbox, inbox) = sync_channel(CAPTURE_MAILBOX_CAPACITY);
        std::thread::spawn(move || {
            let mut captured = Captured::default();
            for event in inbox {
                captured.file(event);
            }
        });
        Self { mailbox }
    }

    fn tell(&self, event: CaptureEvent) {
        let _ = self.mailbox.send(event);
    }

    fn ask<T: Default>(&self, event: impl FnOnce(SyncSender<T>) -> CaptureEvent) -> T {
        let (reply, answer) = sync_channel(1);
        self.tell(event(reply));
        answer.recv().unwrap_or_default()
    }
}

impl Captured {
    fn root(&self, session: &str) -> Option<String> {
        self.root_of_session.get(session).cloned()
    }

    fn file(&mut self, event: CaptureEvent) {
        match event {
            CaptureEvent::Root(session) => {
                self.root_of_session.insert(session.clone(), session);
            }
            CaptureEvent::Attached {
                parent,
                child,
                known,
            } => {
                let root = self.root(&parent);
                let _ = known.send(root.is_some());
                if let Some(root) = root {
                    self.root_of_session.insert(child, root);
                }
            }
            CaptureEvent::Request { session, direct } => {
                if let Some(root) = self.root(&session) {
                    self.requests.entry(root).or_default().push(direct);
                }
            }
            CaptureEvent::Keyed { key, direct } => {
                self.requests.entry(key).or_default().push(direct);
            }
            CaptureEvent::Console { session, text } => {
                let root = self.root(&session).unwrap_or(session);
                let list = self.console.entry(root).or_default();
                if list.len() < CONSOLE_LINES_MAX {
                    list.push(text);
                }
            }
            CaptureEvent::Requests { key, reply } => {
                let _ = reply.send(self.requests.get(&key).cloned().unwrap_or_default());
            }
            CaptureEvent::Lines { key, reply } => {
                let _ = reply.send(self.console.get(&key).cloned().unwrap_or_default());
            }
        }
    }
}

fn cdp_event(conn: &Conn, captures: &Captures, event: &Value) {
    let session = str_at(event, "/sessionId").unwrap_or("");
    match str_at(event, "/method").unwrap_or("") {
        "Target.attachedToTarget" => {
            let child = str_at(event, "/params/sessionId").unwrap_or("");
            cdp_attached(conn, captures, session, child);
        }
        "Network.requestWillBeSent" => {
            let request = event.pointer("/params/request").unwrap_or(&Value::Null);
            let direct = Direct {
                method: str_at(request, "/method").unwrap_or("").to_owned(),
                url: str_at(request, "/url").unwrap_or("").to_owned(),
                body: str_at(request, "/postData").map(str::to_owned),
            };
            keep_request(captures, session, direct);
        }
        "Network.webSocketCreated" => {
            let direct = Direct {
                method: WEBSOCKET_HANDSHAKE_METHOD.to_owned(),
                url: str_at(event, "/params/url").unwrap_or("").to_owned(),
                body: None,
            };
            keep_request(captures, session, direct);
        }
        "Runtime.consoleAPICalled" => cdp_console(captures, session, event),
        _ => {}
    }
}

fn cdp_attached(conn: &Conn, captures: &Captures, session: &str, child: &str) {
    let known = captures.ask(|known| CaptureEvent::Attached {
        parent: session.to_owned(),
        child: child.to_owned(),
        known,
    });
    if !known {
        return;
    }
    conn.post("Network.enable", json!({}), Some(child));
    conn.post("Runtime.enable", json!({}), Some(child));
    conn.post("Target.setAutoAttach", auto_attach(), Some(child));
    conn.post("Runtime.runIfWaitingForDebugger", json!({}), Some(child));
}

fn keep_request(captures: &Captures, session: &str, direct: Direct) {
    captures.tell(CaptureEvent::Request {
        session: session.to_owned(),
        direct,
    });
}

fn cdp_console(captures: &Captures, session: &str, event: &Value) {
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
    keep_console(captures, session, &format!("{kind}: {}", parts.join(" ")));
}

fn keep_console(captures: &Captures, session: &str, text: &str) {
    captures.tell(CaptureEvent::Console {
        session: session.to_owned(),
        text: text.chars().take(CONSOLE_LINE_CHARS_MAX).collect(),
    });
}

fn bidi_event(captures: &Captures, event: &Value) {
    match str_at(event, "/method") {
        Some("network.beforeRequestSent") => {
            let request = event.pointer("/params/request").unwrap_or(&Value::Null);
            let direct = Direct {
                method: str_at(request, "/method").unwrap_or("").to_owned(),
                url: str_at(request, "/url").unwrap_or("").to_owned(),
                body: None,
            };
            captures.tell(CaptureEvent::Keyed {
                key: BIDI_CAPTURE_KEY.to_owned(),
                direct,
            });
        }
        Some("log.entryAdded") => {
            let level = str_at(event, "/params/level").unwrap_or("");
            if matches!(level, "error" | "warn") {
                let text = str_at(event, "/params/text").unwrap_or("");
                keep_console(captures, BIDI_CAPTURE_KEY, &format!("{level}: {text}"));
            }
        }
        _ => {}
    }
}

enum PageKind {
    Cdp {
        conn: Conn,
        session: String,
        context: Option<String>,
        capture: bool,
        preload: String,
        device_loopback: bool,
    },
    Bidi {
        conn: Conn,
        context: String,
        user: String,
    },
    Safari {
        session: SafariSession,
        window: String,
        preload: String,
    },
}

pub(crate) struct Page {
    captures: Captures,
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
            } => session.navigate(window, preload, url),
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
            } => {
                let window = safari_new_tab(session)?;
                session.seeded(&window);
                PageKind::Safari {
                    session: session.clone(),
                    window,
                    preload: preload.clone(),
                }
            }
        };
        Ok(Page {
            captures: self.captures.clone(),
            kind,
        })
    }

    pub(crate) fn requests(&self) -> Vec<Direct> {
        let key = self.capture_key().to_owned();
        self.captures
            .ask(|reply| CaptureEvent::Requests { key, reply })
    }

    pub(crate) fn console(&self) -> Vec<String> {
        let key = self.capture_key().to_owned();
        self.captures
            .ask(|reply| CaptureEvent::Lines { key, reply })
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
    use std::io::Read;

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
        for case in cases(&vectors, "response_cap") {
            let fill_len = case["fill_len"].as_u64().unwrap();
            let mut raw = text(case, "head")
                .as_bytes()
                .chain(std::io::repeat(b'x').take(fill_len));
            match (read_response(&mut raw), case["body_len"].as_u64()) {
                (Ok(body), Some(len)) => assert_eq!(body.len() as u64, len, "{}", case["name"]),
                (Err(error), None) => {
                    assert_eq!(error.to_string(), text(case, "error"), "{}", case["name"]);
                }
                (got, _) => panic!("{}: got {:?}", case["name"], got.map(|b| b.len())),
            }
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
