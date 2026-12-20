use std::collections::HashMap;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::path::{Component, Path, PathBuf};
use std::sync::Arc;
use std::sync::mpsc::{Receiver, Sender, channel};
use std::time::Duration;

const IDLE_TIMEOUT: Duration = Duration::from_secs(30);

#[derive(Default)]
pub(crate) struct Site {
    pub(crate) dir: Option<PathBuf>,
    pub(crate) routes: HashMap<String, (&'static str, Vec<u8>)>,
}

pub(crate) fn serve(site: Site, port: u16) -> Result<String, String> {
    let listener =
        TcpListener::bind(("127.0.0.1", port)).map_err(|e| format!("bind {port}: {e}"))?;
    let port = listener.local_addr().map_err(|e| e.to_string())?.port();
    if let Some(dir) = &site.dir
        && !dir.join("index.html").exists()
    {
        return Err(format!("no index.html in {}", dir.display()));
    }
    let site = Arc::new(site);
    std::thread::spawn(move || {
        for stream in listener.incoming().flatten() {
            let site = site.clone();
            std::thread::spawn(move || {
                let _ = connection(stream, &site, None);
            });
        }
    });
    Ok(format!("http://127.0.0.1:{port}"))
}

pub(crate) fn serve_reports(port: u16) -> Result<Receiver<String>, String> {
    let listener =
        TcpListener::bind(("127.0.0.1", port)).map_err(|e| format!("bind {port}: {e}"))?;
    let (tx, rx) = channel();
    std::thread::spawn(move || {
        for stream in listener.incoming().flatten() {
            let tx = tx.clone();
            std::thread::spawn(move || {
                let _ = connection(stream, &Site::default(), Some(&tx));
            });
        }
    });
    Ok(rx)
}

fn connection(
    stream: TcpStream,
    site: &Site,
    reports: Option<&Sender<String>>,
) -> std::io::Result<()> {
    stream.set_read_timeout(Some(IDLE_TIMEOUT))?;
    stream.set_nodelay(true)?;
    let mut reader = BufReader::new(stream.try_clone()?);
    let mut writer = stream;
    // Bound: ends at EOF or a read error, which IDLE_TIMEOUT forces on a quiet client.
    loop {
        let mut line = String::new();
        if reader.read_line(&mut line)? == 0 {
            return Ok(());
        }
        let mut parts = line.split_whitespace();
        let method = parts.next().unwrap_or("").to_owned();
        let target = parts.next().unwrap_or("/").to_owned();
        let mut length: u64 = 0;
        // Bound: ends at the blank line that closes the head, at EOF, or at a read error.
        loop {
            let mut header = String::new();
            if reader.read_line(&mut header)? == 0 {
                return Ok(());
            }
            if header.trim().is_empty() {
                break;
            }
            if let Some((name, value)) = header.split_once(':')
                && name.eq_ignore_ascii_case("content-length")
            {
                length = value.trim().parse().unwrap_or(0);
            }
        }
        let mut posted = Vec::new();
        (&mut reader).take(length).read_to_end(&mut posted)?;
        if let Some(reports) = reports {
            if method == "POST" {
                let _ = reports.send(String::from_utf8_lossy(&posted).into_owned());
            }
            writer.write_all(b"HTTP/1.1 204 No Content\r\naccess-control-allow-origin: *\r\naccess-control-allow-headers: *\r\n\r\n")?;
            continue;
        }
        let path = target.split(['?', '#']).next().unwrap_or("");
        let (body, kind) = if let Some((kind, body)) = site.routes.get(path) {
            (body.clone(), *kind)
        } else {
            match site.dir.as_deref().and_then(|dir| resolve(dir, &target)) {
                Some(path) => {
                    let body = std::fs::read(&path)?;
                    (body, mime(&path))
                }
                None => (Vec::new(), "text/plain"),
            }
        };
        let head = format!(
            "HTTP/1.1 200 OK\r\ncontent-type: {kind}\r\ncontent-length: {}\r\ncache-control: no-cache\r\n\r\n",
            body.len()
        );
        writer.write_all(head.as_bytes())?;
        if method != "HEAD" {
            writer.write_all(&body)?;
        }
    }
}

fn resolve(dir: &Path, target: &str) -> Option<PathBuf> {
    let path = target.split(['?', '#']).next().unwrap_or("");
    let decoded = percent_decode(path);
    let relative = Path::new(decoded.trim_start_matches('/'));
    let safe = relative
        .components()
        .all(|part| matches!(part, Component::Normal(_)));
    if safe && !relative.as_os_str().is_empty() {
        let direct = dir.join(relative);
        let html = dir.join(format!("{}.html", relative.display()));
        let index = direct.join("index.html");
        for candidate in [direct, html, index] {
            if candidate.is_file() {
                return Some(candidate);
            }
        }
    }
    let index = dir.join("index.html");
    index.is_file().then_some(index)
}

fn percent_decode(text: &str) -> String {
    let mut out = Vec::with_capacity(text.len());
    let mut rest = text.as_bytes();
    // Bound: each pass consumes one or three bytes of the finite text.
    while let Some((&first, tail)) = rest.split_first() {
        if first == b'%'
            && let Some((hex, after)) = tail.split_at_checked(2)
            && let Ok(value) = u8::from_str_radix(std::str::from_utf8(hex).unwrap_or(""), 16)
        {
            out.push(value);
            rest = after;
            continue;
        }
        out.push(first);
        rest = tail;
    }
    String::from_utf8_lossy(&out).into_owned()
}

fn mime(path: &Path) -> &'static str {
    match path.extension().and_then(|e| e.to_str()).unwrap_or("") {
        "html" => "text/html;charset=utf-8",
        "js" | "mjs" => "text/javascript;charset=utf-8",
        "css" => "text/css;charset=utf-8",
        "json" | "map" => "application/json;charset=utf-8",
        "wasm" => "application/wasm",
        "png" => "image/png",
        "jpg" | "jpeg" => "image/jpeg",
        "gif" => "image/gif",
        "webp" => "image/webp",
        "svg" => "image/svg+xml",
        "ico" => "image/x-icon",
        "ttf" => "font/ttf",
        "otf" => "font/otf",
        "woff" => "font/woff",
        "woff2" => "font/woff2",
        "txt" => "text/plain;charset=utf-8",
        "xml" => "application/xml",
        _ => "application/octet-stream",
    }
}

#[cfg(test)]
mod tests {
    use serde_json::Value;
    use std::path::Path;

    use super::{mime, resolve};

    fn cases<'a>(vectors: &'a Value, key: &str) -> &'a [Value] {
        let cases = vectors[key].as_array().unwrap();
        assert!(!cases.is_empty(), "serve.json has no {key} cases");
        cases
    }

    #[test]
    fn serves_as_the_site_host_does() {
        let vectors: Value = serde_json::from_str(include_str!("../vectors/serve.json")).unwrap();
        let dir = std::env::temp_dir().join(format!("bench-site-{}", std::process::id()));
        for file in cases(&vectors, "files") {
            let name = file.as_str().unwrap();
            let path = dir.join(name);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(&path, name).unwrap();
        }
        for case in cases(&vectors, "resolve") {
            let found = resolve(&dir, case["target"].as_str().unwrap()).unwrap();
            let relative = found.strip_prefix(&dir).unwrap().display().to_string();
            assert_eq!(relative, case["path"].as_str().unwrap(), "{}", case["name"]);
        }
        for case in cases(&vectors, "mime") {
            let path = Path::new(case["path"].as_str().unwrap());
            assert_eq!(
                mime(path),
                case["type"].as_str().unwrap(),
                "{}",
                case["name"]
            );
        }
    }
}
