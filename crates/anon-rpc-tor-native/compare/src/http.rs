pub const HEAD_BYTES_MAX: usize = 64 * 1024;
const CHUNKS_MAX: usize = 4_096;

pub struct Response {
    pub status: u16,
    pub close: bool,
    pub body: Vec<u8>,
}

pub enum Framing {
    Partial,
    Done(Response),
    Bad(String),
}

pub fn request(host: &str, body: &str) -> String {
    format!(
        "POST / HTTP/1.1\r\nHost: {host}\r\nContent-Type: application/json\r\n\
         Content-Length: {}\r\nConnection: keep-alive\r\n\r\n{body}",
        body.len()
    )
}

pub fn get(host: &str, path: &str) -> String {
    format!("GET {path} HTTP/1.1\r\nHost: {host}\r\nConnection: keep-alive\r\n\r\n")
}

fn find(haystack: &[u8], needle: &[u8]) -> Option<usize> {
    haystack
        .windows(needle.len())
        .position(|window| window == needle)
}

struct Head {
    status: u16,
    close: bool,
    length: Option<usize>,
    chunked: bool,
    body_at: usize,
}

fn head(buf: &[u8]) -> Result<Option<Head>, String> {
    let Some(end) = find(buf, b"\r\n\r\n") else {
        if buf.len() > HEAD_BYTES_MAX {
            return Err(String::from("head too long"));
        }
        return Ok(None);
    };
    let text = String::from_utf8_lossy(&buf[..end]).to_ascii_lowercase();
    let mut lines = text.split("\r\n");
    let status = lines
        .next()
        .and_then(|line| line.split_whitespace().nth(1))
        .and_then(|code| code.parse().ok())
        .ok_or_else(|| String::from("no status line"))?;
    let mut head = Head {
        status,
        close: false,
        length: None,
        chunked: false,
        body_at: end + 4,
    };
    for line in lines {
        let Some((name, value)) = line.split_once(':') else {
            continue;
        };
        match (name.trim(), value.trim()) {
            ("content-length", value) => head.length = value.parse().ok(),
            ("transfer-encoding", value) => head.chunked = value.contains("chunked"),
            ("connection", value) => head.close = value.contains("close"),
            _ => {}
        }
    }
    Ok(Some(head))
}

fn chunked(buf: &[u8]) -> Result<Option<Vec<u8>>, String> {
    let mut body = Vec::new();
    let mut at = 0;
    for _ in 0..CHUNKS_MAX {
        let Some(line_end) = find(&buf[at..], b"\r\n") else {
            return Ok(None);
        };
        let size_text = String::from_utf8_lossy(&buf[at..at + line_end]);
        let size_text = size_text.split(';').next().unwrap_or_default().trim();
        let size = usize::from_str_radix(size_text, 16).map_err(|e| e.to_string())?;
        at += line_end + 2;
        if size == 0 {
            return Ok(find(&buf[at..], b"\r\n").map(|_| body));
        }
        if buf.len() < at + size + 2 {
            return Ok(None);
        }
        body.extend_from_slice(&buf[at..at + size]);
        at += size + 2;
    }
    Err(String::from("too many chunks"))
}

pub fn frame(buf: &[u8], ended: bool) -> Framing {
    let head = match head(buf) {
        Ok(Some(head)) => head,
        Ok(None) if ended => return Framing::Bad(String::from("closed before the head")),
        Ok(None) => return Framing::Partial,
        Err(error) => return Framing::Bad(error),
    };
    let rest = &buf[head.body_at..];
    let body = if head.chunked {
        match chunked(rest) {
            Ok(Some(body)) => body,
            Ok(None) if ended => return Framing::Bad(String::from("closed in a chunk")),
            Ok(None) => return Framing::Partial,
            Err(error) => return Framing::Bad(error),
        }
    } else if let Some(length) = head.length {
        if rest.len() < length {
            if ended {
                return Framing::Bad(String::from("closed in the body"));
            }
            return Framing::Partial;
        }
        rest[..length].to_vec()
    } else if ended {
        rest.to_vec()
    } else {
        return Framing::Partial;
    };
    Framing::Done(Response {
        status: head.status,
        close: head.close || !(head.chunked || head.length.is_some()),
        body,
    })
}
