#![expect(dead_code, reason = "each test binary uses part of the support module")]

use std::{
    fmt::Write as _,
    io::{BufRead as _, BufReader, Read as _, Write as _},
    net::{TcpListener, TcpStream},
    path::{Path, PathBuf},
    process::{Child, Command, Stdio},
    sync::{
        Arc, Mutex,
        atomic::{AtomicUsize, Ordering},
        mpsc,
    },
    time::Duration,
};

use json::{Value, json};

pub const KEY_0: &str = "0xac0974bec39a17e36ba4a6b4d238ff944bacb478cbed5efcae784d7bf4f2ff80";
pub const ADDRESS_0: &str = "0xf39Fd6e51aad88F6F4ce6aB8827279cffFb92266";
pub const KEY_1: &str = "0x59c6995e998f97a5a0044966f0945389dc9e86dae88c7a8412f4603b6b78690d";
pub const ADDRESS_1: &str = "0x70997970C51812dc3A010C7d01b50e0d17dc79C8";
pub const API_KEY: &str = "TESTAPIKEY0123456789";

pub struct Run {
    pub code: i32,
    pub stdout: String,
    pub stderr: String,
}

impl Run {
    pub fn json(&self) -> Value {
        json::from_str(self.stdout.trim()).unwrap_or_else(|e| {
            panic!(
                "stdout is not one JSON object ({e}):\n{}\nstderr:\n{}",
                self.stdout, self.stderr
            )
        })
    }

    pub fn assert_code(&self, code: i32) -> Value {
        assert_eq!(
            self.code, code,
            "stdout:\n{}\nstderr:\n{}",
            self.stdout, self.stderr
        );
        self.json()
    }

    pub fn assert_no_secrets(&self) {
        for secret in [KEY_0, &KEY_0[2..], KEY_1, &KEY_1[2..], API_KEY] {
            assert!(
                !self.stdout.contains(secret),
                "stdout leaks a secret:\n{}",
                self.stdout
            );
            assert!(
                !self.stderr.contains(secret),
                "stderr leaks a secret:\n{}",
                self.stderr
            );
        }
    }
}

pub struct TempDir(PathBuf);

static TEMP_DIRS: AtomicUsize = AtomicUsize::new(0);

impl TempDir {
    pub fn new() -> Self {
        let index = TEMP_DIRS.fetch_add(1, Ordering::Relaxed);
        let name = format!("anon-rpc-specifier-{}-{index}", std::process::id());
        let path = std::env::temp_dir().join(name);
        let _ = std::fs::remove_dir_all(&path);
        std::fs::create_dir_all(&path).unwrap();
        Self(path)
    }

    pub fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn form_decode(text: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(text.len());
    let mut at = 0;
    // Bound: `at` rises by one or three each pass and stops at `text.len()`.
    while at < text.len() {
        match text[at] {
            b'+' => out.push(b' '),
            b'%' => {
                let digits = std::str::from_utf8(&text[at + 1..at + 3]).unwrap();
                out.push(u8::from_str_radix(digits, 16).unwrap());
                at += 2;
            }
            byte => out.push(byte),
        }
        at += 1;
    }
    out
}

pub struct Sandbox {
    pub dir: TempDir,
    bin: PathBuf,
}

impl Sandbox {
    pub fn new() -> Self {
        let dir = TempDir::new();
        let git = which("git").expect("git on PATH");
        #[cfg(unix)]
        let bin = {
            let bin = dir.path().join("bin");
            std::fs::create_dir(&bin).unwrap();
            std::os::unix::fs::symlink(git, bin.join("git")).unwrap();
            bin
        };
        #[cfg(windows)]
        let bin = git.parent().unwrap().to_path_buf();
        for tool in ["node", "forge", "cast"] {
            assert!(!bin.join(executable(tool)).exists());
        }
        std::fs::create_dir(dir.path().join("home")).unwrap();
        Self { dir, bin }
    }

    pub fn path(&self) -> &Path {
        self.dir.path()
    }

    pub fn file(&self, name: &str, bytes: &[u8]) -> PathBuf {
        let path = self.path().join(name);
        std::fs::write(&path, bytes).unwrap();
        path
    }

    pub fn command(&self, args: &[&str]) -> Command {
        let mut command = Command::new(env!("CARGO_BIN_EXE_anon-rpc-specifier"));
        command
            .args(args)
            .env_clear()
            .env("PATH", &self.bin)
            .env("HOME", self.path().join("home"))
            .env("GIT_CONFIG_NOSYSTEM", "1")
            .current_dir(self.path())
            .stdin(Stdio::null());
        #[cfg(windows)]
        command.env("SystemRoot", std::env::var_os("SystemRoot").unwrap());
        command
    }

    pub fn run(&self, args: &[&str], env: &[(&str, &str)]) -> Run {
        self.run_in(self.path(), args, env)
    }

    pub fn run_in(&self, dir: &Path, args: &[&str], env: &[(&str, &str)]) -> Run {
        let output = self
            .command(args)
            .current_dir(dir)
            .envs(env.iter().copied())
            .output()
            .unwrap();
        Run {
            code: output.status.code().unwrap_or(-1),
            stdout: String::from_utf8_lossy(&output.stdout).into_owned(),
            stderr: String::from_utf8_lossy(&output.stderr).into_owned(),
        }
    }
}

pub fn which(tool: &str) -> Option<PathBuf> {
    std::env::split_paths(&std::env::var_os("PATH")?)
        .map(|dir| dir.join(executable(tool)))
        .find(|path| path.is_file())
}

fn executable(tool: &str) -> String {
    format!("{tool}{}", std::env::consts::EXE_SUFFIX)
}

#[derive(Clone, Debug)]
pub struct Request {
    pub method: String,
    pub target: String,
    pub body: Vec<u8>,
}

impl Request {
    pub fn json(&self) -> Value {
        json::from_slice(&self.body).unwrap()
    }

    pub fn form(&self, key: &str) -> Option<String> {
        self.body.split(|&b| b == b'&').find_map(|pair| {
            let (name, value) = pair.split_at(pair.iter().position(|&b| b == b'=')?);
            (form_decode(name) == key.as_bytes())
                .then(|| String::from_utf8(form_decode(&value[1..])).unwrap())
        })
    }
}

pub type Reply = (u16, Vec<(&'static str, String)>, Vec<u8>);

pub fn ok_json(value: &Value) -> Reply {
    (200, Vec::new(), value.to_string().into_bytes())
}

pub struct Server {
    pub url: String,
    pub requests: Arc<Mutex<Vec<Request>>>,
}

impl Server {
    pub fn received(&self) -> Vec<Request> {
        self.requests.lock().unwrap().clone()
    }
}

pub fn serve(handler: impl Fn(&Request) -> Reply + Send + Sync + 'static) -> Server {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let url = format!("http://{}", listener.local_addr().unwrap());
    let requests = Arc::new(Mutex::new(Vec::new()));
    let handler = Arc::new(handler);
    let log = requests.clone();
    std::thread::spawn(move || {
        for stream in listener.incoming().flatten() {
            let handler = handler.clone();
            let log = log.clone();
            std::thread::spawn(move || {
                if let Some(request) = read_request(&stream) {
                    log.lock().unwrap().push(request.clone());
                    let (status, headers, body) = handler(&request);
                    let mut out = format!(
                        "HTTP/1.1 {status} Status\r\nContent-Length: {}\r\nContent-Type: application/json\r\nConnection: close\r\n",
                        body.len()
                    );
                    for (name, value) in headers {
                        let _ = write!(out, "{name}: {value}\r\n");
                    }
                    out.push_str("\r\n");
                    let mut stream = stream;
                    let _ = stream.write_all(out.as_bytes());
                    let _ = stream.write_all(&body);
                }
            });
        }
    });
    Server { url, requests }
}

fn read_request(stream: &TcpStream) -> Option<Request> {
    let mut reader = BufReader::new(stream);
    let mut line = String::new();
    reader.read_line(&mut line).ok()?;
    let mut parts = line.split_whitespace();
    let method = parts.next()?.to_owned();
    let target = parts.next()?.to_owned();
    let mut length = 0;
    loop {
        let mut header = String::new();
        reader.read_line(&mut header).ok()?;
        let header = header.trim_end();
        if header.is_empty() {
            break;
        }
        if let Some((name, value)) = header.split_once(':')
            && name.eq_ignore_ascii_case("content-length")
        {
            length = value.trim().parse().ok()?;
        }
    }
    let mut body = vec![0; length];
    reader.read_exact(&mut body).ok()?;
    Some(Request {
        method,
        target,
        body,
    })
}

pub fn resolver(bytes: Vec<u8>) -> Server {
    serve(move |_| (200, Vec::new(), bytes.clone()))
}

pub fn post(url: &str, body: &[u8]) -> Vec<u8> {
    let address = url.trim_start_matches("http://");
    let mut stream = TcpStream::connect(address).unwrap();
    write!(
        stream,
        "POST / HTTP/1.1\r\nHost: {address}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
        body.len()
    )
    .unwrap();
    stream.write_all(body).unwrap();
    let mut response = Vec::new();
    stream.read_to_end(&mut response).unwrap();
    let end = response.windows(4).position(|w| w == b"\r\n\r\n").unwrap() + 4;
    response.split_off(end)
}

pub fn rpc(url: &str, method: &str, params: &Value) -> Value {
    let body = json!({ "jsonrpc": "2.0", "id": 1, "method": method, "params": params });
    let reply: Value = json::from_slice(&post(url, body.to_string().as_bytes())).unwrap();
    reply["result"].clone()
}

pub struct Anvil {
    child: Child,
    pub url: String,
}

impl Drop for Anvil {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

impl Anvil {
    pub fn start() -> Option<Anvil> {
        let Some(anvil) = which("anvil") else {
            assert!(std::env::var_os("CI").is_none(), "anvil is required in CI");
            eprintln!("skipped: anvil is not on PATH");
            return None;
        };
        let mut child = Command::new(anvil)
            .args(["--port", "0"])
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .unwrap();
        let stdout = BufReader::new(child.stdout.take().unwrap());
        let (listening, address) = mpsc::channel();
        std::thread::spawn(move || {
            for line in stdout.lines().map_while(Result::ok) {
                if let Some(address) = line.strip_prefix("Listening on ") {
                    let _ = listening.send(address.to_owned());
                }
            }
        });
        if let Ok(address) = address.recv_timeout(Duration::from_secs(10)) {
            Some(Anvil {
                child,
                url: format!("http://{address}"),
            })
        } else {
            let _ = child.kill();
            let _ = child.wait();
            panic!("anvil did not start");
        }
    }

    pub fn nonce(&self, address: &str) -> Value {
        rpc(
            &self.url,
            "eth_getTransactionCount",
            &json!([address, "latest"]),
        )
    }
}
