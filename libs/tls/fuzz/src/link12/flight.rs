use crate::link12::scenario::{Change, Layout, Scenario};
use crate::wire::ct;

const HEADER_LEN: usize = 5;
const MESSAGE_HEADER_LEN: usize = 4;
const MAX_FRAGMENT: usize = 16_384;
const MAX_RECORDS: usize = 4_096;
const SERVER_HELLO: u8 = 2;
const SERVER_KEY_EXCHANGE: u8 = 12;
const SESSION_ID_AT: usize = MESSAGE_HEADER_LEN + 2 + 32;

const SUITES: [u16; 11] = [
    0xc02b, 0xc02f, 0xc02c, 0xc030, 0xcca8, 0xcca9, 0xc013, 0x009c, 0x1301, 0x00ff, 0x0000,
];
const VERSIONS: [u16; 6] = [0x0303, 0x0302, 0x0301, 0x0304, 0x0300, 0x7f1c];
const CURVES: [u16; 6] = [0x001d, 0x0017, 0x0018, 0x0019, 0x001e, 0x0100];
const SCHEMES: [u16; 12] = [
    0x0403, 0x0503, 0x0807, 0x0804, 0x0805, 0x0806, 0x0401, 0x0501, 0x0601, 0x0603, 0x0201, 0x0808,
];
const EXTENSIONS: [(u16, &[u8]); 8] = [
    (0x0017, &[]),
    (0xfe00, &[1, 2]),
    (0x002b, &[3, 4]),
    (0xff01, &[1, 0x41]),
    (0x0023, &[]),
    (0x0010, &[0, 3, 2, b'h', b'2']),
    (0x000b, &[1, 1]),
    (0x0005, &[]),
];
const INSERTS: [&[u8]; 9] = [
    &[ct::CHANGE_CIPHER_SPEC, 3, 3, 0, 1, 1],
    &[ct::ALERT, 3, 3, 0, 2, 1, 90],
    &[ct::ALERT, 3, 3, 0, 2, 2, 40],
    &[ct::ALERT, 3, 3, 0, 2, 1, 0],
    &[ct::HANDSHAKE, 3, 3, 0, 0],
    &[ct::APPLICATION_DATA, 3, 3, 0, 1, 0],
    &[99, 3, 3, 0, 1, 0],
    &[24, 3, 3, 0, 1, 0],
    HELLO_REQUEST_RECORD,
];
const EMPTY_RUNS: [usize; 4] = [1, 2, 3, tls_client::MAX_EMPTY_RECORDS + 1];
const KEY_SHARE: u16 = 51;
const COOKIE: u16 = 44;
const RETRY_RANDOM: [u8; 32] = [
    0xcf, 0x21, 0xad, 0x74, 0xe5, 0x9a, 0x61, 0x11, 0xbe, 0x1d, 0x8c, 0x02, 0x1e, 0x65, 0xb8, 0x91,
    0xc2, 0xa2, 0x11, 0x16, 0x7a, 0xbb, 0x8c, 0x5e, 0x07, 0x9e, 0x09, 0xe2, 0xc8, 0xa8, 0x33, 0x9c,
];
const HELLO_REQUEST: [u8; MESSAGE_HEADER_LEN] = [0; MESSAGE_HEADER_LEN];
const HELLO_REQUEST_RECORD: &[u8] = &[ct::HANDSHAKE, 3, 3, 0, 4, 0, 0, 0, 0];
const HELD: u8 = 0x80;
const BIG_COOKIE: usize = 15_600;
const COOKIE_STEP: usize = 8;
const EMPTY_HANDSHAKE: &[u8] = &[ct::HANDSHAKE, 3, 3, 0, 0];

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Flight {
    version: [u8; 2],
    pub(crate) messages: Vec<Vec<u8>>,
    rest: Vec<Vec<u8>>,
}

fn split_records(bytes: &[u8]) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    let mut at = 0;
    for _ in 0..MAX_RECORDS {
        if bytes.len() - at < HEADER_LEN {
            break;
        }
        let len = usize::from(u16::from_be_bytes([bytes[at + 3], bytes[at + 4]]));
        let end = (at + HEADER_LEN + len).min(bytes.len());
        out.push(bytes[at..end].to_vec());
        at = end;
    }
    assert_eq!(at, bytes.len(), "the server's flight is whole records");
    out
}

fn split_messages(hs: &[u8]) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    let mut at = 0;
    for _ in 0..MAX_RECORDS {
        if hs.len() - at < MESSAGE_HEADER_LEN {
            break;
        }
        let len = (usize::from(hs[at + 1]) << 16)
            | (usize::from(hs[at + 2]) << 8)
            | usize::from(hs[at + 3]);
        let end = at + MESSAGE_HEADER_LEN + len;
        assert!(end <= hs.len(), "the server's messages are whole");
        out.push(hs[at..end].to_vec());
        at = end;
    }
    assert_eq!(at, hs.len(), "the server's messages are whole");
    out
}

impl Flight {
    pub(crate) fn parse(bytes: &[u8]) -> Self {
        let records = split_records(bytes);
        let plain = records.iter().take_while(|r| r[0] == ct::HANDSHAKE).count();
        let version = records.first().map_or([3, 3], |r| [r[1], r[2]]);
        let hs: Vec<u8> = records[..plain]
            .iter()
            .flat_map(|r| r[HEADER_LEN..].to_vec())
            .collect();
        Self {
            version,
            messages: split_messages(&hs),
            rest: records[plain..].to_vec(),
        }
    }

    fn frame(&self, layout: Layout) -> Vec<Vec<u8>> {
        let chunks: Vec<Vec<u8>> = match layout {
            Layout::Joined => self
                .messages
                .concat()
                .chunks(MAX_FRAGMENT)
                .map(<[u8]>::to_vec)
                .collect(),
            Layout::PerMessage => self
                .messages
                .iter()
                .flat_map(|m| m.chunks(MAX_FRAGMENT).map(<[u8]>::to_vec))
                .collect(),
            Layout::Split(n) => self
                .messages
                .concat()
                .chunks(n)
                .map(<[u8]>::to_vec)
                .collect(),
        };
        let mut records: Vec<Vec<u8>> = chunks
            .iter()
            .map(|c| record(ct::HANDSHAKE, self.version, c))
            .collect();
        records.extend(self.rest.iter().cloned());
        records
    }
}

fn record(t: u8, version: [u8; 2], body: &[u8]) -> Vec<u8> {
    let len = u16::try_from(body.len()).expect("a fragment fits a record");
    let mut out = vec![t, version[0], version[1]];
    out.extend_from_slice(&len.to_be_bytes());
    out.extend_from_slice(body);
    out
}

fn set_len24(m: &mut [u8]) {
    let len = u32::try_from(m.len() - MESSAGE_HEADER_LEN).expect("a message length");
    m[1..MESSAGE_HEADER_LEN].copy_from_slice(&len.to_be_bytes()[1..]);
}

fn pick<T: Copy>(list: &[T], value: u8) -> T {
    list[usize::from(value) % list.len()]
}

pub(crate) fn inserted(sc: &Scenario) -> &'static [u8] {
    pick(&INSERTS, sc.value)
}

pub(crate) fn record_version(sc: &Scenario) -> u16 {
    pick(&VERSIONS, sc.value)
}

pub(crate) struct Shape {
    messages: Vec<usize>,
    records: Vec<usize>,
    plain_records: usize,
}

fn shortest<'a>(lists: impl Iterator<Item = &'a [Vec<u8>]>) -> Vec<usize> {
    let mut out: Option<Vec<usize>> = None;
    for list in lists {
        let lens = list.iter().map(Vec::len);
        out = Some(match out {
            Some(prev) => prev.iter().zip(lens).map(|(x, y)| (*x).min(y)).collect(),
            None => lens.collect(),
        });
    }
    out.unwrap_or_default()
}

pub(crate) fn even(flights: &[&Flight]) -> bool {
    let lens = |f: &Flight| f.messages.iter().map(Vec::len).collect::<Vec<_>>();
    flights.windows(2).all(|w| lens(w[0]) == lens(w[1]))
}

pub(crate) fn message_shape(flights: &[&Flight]) -> Shape {
    Shape {
        messages: shortest(flights.iter().map(|f| f.messages.as_slice())),
        records: Vec::new(),
        plain_records: 0,
    }
}

pub(crate) fn record_shape(framed: &[&Framed]) -> Shape {
    Shape {
        messages: Vec::new(),
        records: shortest(framed.iter().map(|f| f.records.as_slice())),
        plain_records: framed.iter().map(|f| f.plain).min().unwrap_or(0),
    }
}

pub(crate) struct Framed {
    pub(crate) records: Vec<Vec<u8>>,
    plain: usize,
}

impl Framed {
    pub(crate) fn new(f: &Flight, layout: Layout) -> Self {
        let records = f.frame(layout);
        let plain = records.len() - f.rest.len();
        Self { records, plain }
    }

    pub(crate) fn bytes(&self) -> Vec<u8> {
        self.records.concat()
    }
}

pub(crate) fn find(f: &Flight, t: u8) -> Option<usize> {
    f.messages.iter().position(|m| m[0] == t)
}

fn server_hello(f: &mut Flight) -> Option<&mut Vec<u8>> {
    f.messages.iter_mut().find(|m| m[0] == SERVER_HELLO)
}

fn sh_suite_at(sh: &[u8]) -> Option<usize> {
    let sid = usize::from(*sh.get(SESSION_ID_AT)?);
    let at = SESSION_ID_AT + 1 + sid;
    (at + 2 <= sh.len()).then_some(at)
}

fn sh_extensions(sh: &[u8]) -> Option<(usize, usize)> {
    let at = sh_suite_at(sh)? + 3;
    let len = usize::from(u16::from_be_bytes([*sh.get(at)?, *sh.get(at + 1)?]));
    (at + 2 + len == sh.len()).then_some((at, len))
}

fn set_extensions(sh: &mut Vec<u8>, at: usize, list: &[u8]) {
    sh.truncate(at);
    let len = u16::try_from(list.len()).expect("an extension list");
    sh.extend_from_slice(&len.to_be_bytes());
    sh.extend_from_slice(list);
    set_len24(sh);
}

fn extension_spans(list: &[u8]) -> Vec<(usize, usize)> {
    let mut spans = Vec::new();
    let mut i = 0;
    for _ in 0..list.len() {
        if list.len() - i < 4 {
            break;
        }
        let len = 4 + usize::from(u16::from_be_bytes([list[i + 2], list[i + 3]]));
        spans.push((i, (i + len).min(list.len())));
        i += len;
    }
    spans
}

fn drop_extension(sh: &mut Vec<u8>, value: u8) -> bool {
    let Some((at, len)) = sh_extensions(sh) else {
        return false;
    };
    let mut list = sh[at + 2..at + 2 + len].to_vec();
    let spans = extension_spans(&list);
    if spans.is_empty() {
        return false;
    }
    let (s, e) = pick(&spans, value);
    list.drain(s..e);
    set_extensions(sh, at, &list);
    true
}

fn add_extension(sh: &mut Vec<u8>, value: u8) -> bool {
    let (t, body) = pick(&EXTENSIONS, value);
    let (at, mut list) = match sh_extensions(sh) {
        Some((at, len)) => (at, sh[at + 2..at + 2 + len].to_vec()),
        None if sh_suite_at(sh).is_some_and(|s| s + 3 == sh.len()) => (sh.len(), Vec::new()),
        None => return false,
    };
    list.extend_from_slice(&t.to_be_bytes());
    let len = u16::try_from(body.len()).expect("a short body");
    list.extend_from_slice(&len.to_be_bytes());
    list.extend_from_slice(body);
    set_extensions(sh, at, &list);
    true
}

fn set_u16(m: &mut [u8], at: usize, v: u16) -> bool {
    if at + 2 > m.len() {
        return false;
    }
    m[at..at + 2].copy_from_slice(&v.to_be_bytes());
    true
}

fn ske_scheme_at(ske: &[u8]) -> Option<usize> {
    let point = usize::from(*ske.get(MESSAGE_HEADER_LEN + 3)?);
    Some(MESSAGE_HEADER_LEN + 4 + point)
}

fn change_server_hello(sc: &Scenario, f: &mut Flight) -> bool {
    let Some(sh) = server_hello(f) else {
        return false;
    };
    match sc.change {
        Change::ShSuite => {
            sh_suite_at(sh).is_some_and(|at| set_u16(sh, at, pick(&SUITES, sc.value)))
        }
        Change::ShVersion => set_u16(sh, MESSAGE_HEADER_LEN, pick(&VERSIONS, sc.value)),
        Change::ShDropExtension => drop_extension(sh, sc.value),
        Change::ShAddExtension => add_extension(sh, sc.value),
        _ => false,
    }
}

fn change_key_exchange(sc: &Scenario, f: &mut Flight) -> bool {
    let Some(i) = find(f, SERVER_KEY_EXCHANGE) else {
        return false;
    };
    let ske = &mut f.messages[i];
    match sc.change {
        Change::SkeCurve => set_u16(ske, MESSAGE_HEADER_LEN + 1, pick(&CURVES, sc.value)),
        Change::SkeScheme => {
            ske_scheme_at(ske).is_some_and(|at| set_u16(ske, at, pick(&SCHEMES, sc.value)))
        }
        Change::SigFlip => {
            let last = ske.len() - 1;
            ske[last] ^= sc.value | 1;
            true
        }
        _ => false,
    }
}

pub(crate) fn change_messages(sc: &Scenario, f: &mut Flight, shape: &Shape) -> bool {
    let n = shape.messages.len();
    if n == 0 {
        return false;
    }
    let i = sc.msg % n;
    let len = shape.messages[i];
    match sc.change {
        Change::Flip => {
            f.messages[i][sc.at % len] ^= sc.value | 1;
            true
        }
        Change::Drop => {
            f.messages.remove(i);
            true
        }
        Change::Duplicate => {
            let m = f.messages[i].clone();
            f.messages.insert(i, m);
            true
        }
        Change::Swap if i + 1 < n => {
            f.messages.swap(i, i + 1);
            true
        }
        Change::Truncate => {
            f.messages[i].truncate(MESSAGE_HEADER_LEN + sc.at % (len - MESSAGE_HEADER_LEN + 1));
            set_len24(&mut f.messages[i]);
            true
        }
        Change::Trailing => {
            f.messages[i].push(sc.value);
            set_len24(&mut f.messages[i]);
            true
        }
        Change::ShSuite | Change::ShVersion | Change::ShDropExtension | Change::ShAddExtension => {
            change_server_hello(sc, f)
        }
        Change::SkeCurve | Change::SkeScheme | Change::SigFlip => change_key_exchange(sc, f),
        Change::Insert if inserted(sc) == HELLO_REQUEST_RECORD => {
            f.messages.insert(sc.msg % (n + 1), HELLO_REQUEST.to_vec());
            true
        }
        Change::RetryCookie => retry_cookie(f, sc.value),
        _ => false,
    }
}

pub(crate) fn empty_run(sc: &Scenario) -> usize {
    match sc.change {
        Change::Empty => pick(&EMPTY_RUNS, sc.value),
        Change::RetryCookie => usize::from(sc.value) % 3,
        _ => 0,
    }
}

pub(crate) fn holds(sc: &Scenario) -> bool {
    sc.change == Change::RetryCookie && sc.value >= HELD
}

fn cookie_len(value: u8) -> usize {
    if value >= HELD {
        BIG_COOKIE - usize::from(value - HELD) * COOKIE_STEP
    } else {
        1 + usize::from(value) % 16
    }
}

fn retry_cookie(f: &mut Flight, value: u8) -> bool {
    let Some(hrr) = f
        .messages
        .iter_mut()
        .find(|m| m[0] == SERVER_HELLO && m.get(6..38) == Some(&RETRY_RANDOM[..]))
    else {
        return false;
    };
    let Some((at, len)) = sh_extensions(hrr) else {
        return false;
    };
    let old = hrr[at + 2..at + 2 + len].to_vec();
    let mut list = Vec::new();
    for (s, e) in extension_spans(&old) {
        if u16::from_be_bytes([old[s], old[s + 1]]) != KEY_SHARE {
            list.extend_from_slice(&old[s..e]);
        }
    }
    let cookie = vec![value; cookie_len(value)];
    list.extend_from_slice(&COOKIE.to_be_bytes());
    let body = crate::wire::vector(2, &cookie);
    let n = u16::try_from(body.len()).expect("a cookie under 64 KiB");
    list.extend_from_slice(&n.to_be_bytes());
    list.extend_from_slice(&body);
    set_extensions(hrr, at, &list);
    true
}

pub(crate) fn change_records(sc: &Scenario, f: &mut Framed, shape: &Shape) -> bool {
    let n = shape.records.len();
    let rest = n.saturating_sub(shape.plain_records);
    let r = shape.plain_records + if rest == 0 { 0 } else { sc.msg % rest };
    match sc.change {
        Change::Insert if inserted(sc) == HELLO_REQUEST_RECORD && shape.plain_records > 0 => false,
        Change::Insert => {
            let at = sc.msg % (n + 1);
            f.records.insert(at, inserted(sc).to_vec());
            true
        }
        Change::Empty | Change::RetryCookie if empty_run(sc) > 0 => {
            let at = sc.msg % (shape.plain_records + 1);
            for _ in 0..empty_run(sc) {
                f.records.insert(at, EMPTY_HANDSHAKE.to_vec());
            }
            sc.change == Change::Empty
        }
        Change::RecordVersion if n > 0 => set_u16(&mut f.records[0], 1, record_version(sc)),
        Change::RestFlip if rest > 0 && shape.records[r] > HEADER_LEN => {
            let body = shape.records[r] - HEADER_LEN;
            f.records[r][HEADER_LEN + sc.at % body] ^= sc.value | 1;
            true
        }
        Change::RestDrop if rest > 0 => {
            f.records.remove(r);
            true
        }
        Change::RestDuplicate if rest > 0 => {
            let rec = f.records[r].clone();
            f.records.insert(r, rec);
            true
        }
        Change::Cut if n > 0 => {
            f.records.truncate(sc.msg % n);
            true
        }
        _ => false,
    }
}
