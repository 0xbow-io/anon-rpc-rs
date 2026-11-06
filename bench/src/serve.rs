//! Serves a built site: a file, `<path>.html`, `<path>/index.html`, or else the
//! site's `index.html`, as a single-page app's host does. Fixed routes serve
//! what the bench itself generates, and `serve_reports` takes what a page posts.

use std::collections::HashMap;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::path::{Component, Path, PathBuf};
use std::sync::Arc;
use std::sync::mpsc::{Receiver, Sender, channel};
use std::time::Duration;

/// What a server answers with.
#[derive(Default)]
pub struct Site {
    pub dir: Option<PathBuf>,
    /// By path: a content type and a body.
    pub routes: HashMap<String, (&'static str, Vec<u8>)>,
}

/// Starts the server on `port`, or a free port for 0, and returns the origin.
pub fn serve(site: Site, port: u16) -> Result<String, String> {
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

/// Listens on `port` for pages that post a report, and yields each body.
pub fn serve_reports(port: u16) -> Result<Receiver<String>, String> {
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
    stream.set_read_timeout(Some(Duration::from_secs(30)))?;
    stream.set_nodelay(true)?;
    let mut reader = BufReader::new(stream.try_clone()?);
    let mut writer = stream;
    loop {
        let mut line = String::new();
        if reader.read_line(&mut line)? == 0 {
            return Ok(());
        }
        let mut parts = line.split_whitespace();
        let method = parts.next().unwrap_or("").to_owned();
        let target = parts.next().unwrap_or("/").to_owned();
        let mut length = 0usize;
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
        (&mut reader).take(length as u64).read_to_end(&mut posted)?;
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

/// The file a request names. The site's `index.html` stands in for an unknown
/// path.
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
    let bytes = text.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'%' && i + 2 < bytes.len() {
            let hex = std::str::from_utf8(&bytes[i + 1..i + 3]).unwrap_or("");
            if let Ok(value) = u8::from_str_radix(hex, 16) {
                out.push(value);
                i += 3;
                continue;
            }
        }
        out.push(bytes[i]);
        i += 1;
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
    use super::*;

    fn site() -> PathBuf {
        let dir = std::env::temp_dir().join(format!("bench-site-{}", std::process::id()));
        std::fs::create_dir_all(dir.join("explore")).unwrap();
        std::fs::write(dir.join("index.html"), "root").unwrap();
        std::fs::write(dir.join("about.html"), "about").unwrap();
        std::fs::write(dir.join("explore/index.html"), "explore").unwrap();
        std::fs::write(dir.join("a b.wasm"), "w").unwrap();
        dir
    }

    #[test]
    fn resolves_as_the_site_host_does() {
        let dir = site();
        let name = |t: &str| {
            resolve(&dir, t)
                .unwrap()
                .strip_prefix(&dir)
                .unwrap()
                .display()
                .to_string()
        };
        assert_eq!(name("/"), "index.html");
        assert_eq!(name("/about"), "about.html");
        assert_eq!(name("/explore?x=1"), "explore/index.html");
        assert_eq!(name("/a%20b.wasm"), "a b.wasm");
        assert_eq!(name("/nowhere"), "index.html");
        assert_eq!(name("/../secret"), "index.html");
    }

    #[test]
    fn wasm_has_the_type_streaming_needs() {
        assert_eq!(mime(Path::new("x.wasm")), "application/wasm");
    }
}
