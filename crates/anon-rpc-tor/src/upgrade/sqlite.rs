use alloc::vec::Vec;

pub const DB_BYTES_MAX: u64 = 64 << 20;
pub const DEPTH_MAX: usize = 20;
pub const ROWS_MAX: usize = 1 << 17;
pub const RECORD_BYTES_MAX: usize = 1 << 16;
pub const COLUMNS_MAX: usize = 16;
const HEADER_BYTES: usize = 100;
const MAGIC: &[u8; 16] = b"SQLite format 3\0";
const PAGE_BYTES_MIN: usize = 512;
const PAGE_BYTES_MAX: usize = 65_536;
const USABLE_BYTES_MIN: usize = 480;
const ROLLBACK_FORMAT: u8 = 1;
const UTF8_ENCODING: u32 = 1;
const SCHEMA_ROOT_PAGE: u32 = 1;
const INTERIOR_TABLE: u8 = 0x05;
const LEAF_TABLE: u8 = 0x0d;
const VARINT_BYTES_MAX: usize = 9;
const OVERFLOW_POINTER_BYTES: usize = 4;
const SCHEMA_COLUMNS: usize = 5;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DbError {
    TooLarge,
    Unreadable,
    BadHeader,
    BadPageSize,
    NotRollbackJournal,
    NotUtf8,
    BadPageNumber { page: u32 },
    PageRevisited { page: u32 },
    BadPage { page: u32 },
    TooDeep,
    TooManyRows,
    RecordTooLarge,
    BadRecord,
    NoTable,
}

pub trait PageSource {
    fn len_bytes(&self) -> u64;

    fn read_exact_at(&mut self, offset: u64, out: &mut [u8]) -> Result<(), DbError>;
}

impl<T: PageSource + ?Sized> PageSource for alloc::boxed::Box<T> {
    fn len_bytes(&self) -> u64 {
        (**self).len_bytes()
    }

    fn read_exact_at(&mut self, offset: u64, out: &mut [u8]) -> Result<(), DbError> {
        (**self).read_exact_at(offset, out)
    }
}

impl PageSource for Vec<u8> {
    fn len_bytes(&self) -> u64 {
        self.as_slice().len_bytes()
    }

    fn read_exact_at(&mut self, offset: u64, out: &mut [u8]) -> Result<(), DbError> {
        self.as_slice().read_exact_at(offset, out)
    }
}

impl PageSource for &[u8] {
    fn len_bytes(&self) -> u64 {
        u64::try_from(self.len()).unwrap_or(u64::MAX)
    }

    fn read_exact_at(&mut self, offset: u64, out: &mut [u8]) -> Result<(), DbError> {
        let start = usize::try_from(offset).map_err(|_| DbError::Unreadable)?;
        let end = start.checked_add(out.len()).ok_or(DbError::Unreadable)?;
        out.copy_from_slice(self.get(start..end).ok_or(DbError::Unreadable)?);
        Ok(())
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Value<'a> {
    Null,
    Int(i64),
    Real(u64),
    Text(&'a [u8]),
    Blob(&'a [u8]),
}

impl<'a> Value<'a> {
    pub fn bytes(&self) -> Option<&'a [u8]> {
        match *self {
            Value::Text(bytes) | Value::Blob(bytes) => Some(bytes),
            Value::Null | Value::Int(_) | Value::Real(_) => None,
        }
    }

    pub fn int(&self) -> Option<i64> {
        match *self {
            Value::Int(value) => Some(value),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug)]
struct Geometry {
    page_bytes: usize,
    usable_bytes: usize,
    pages: u32,
}

pub struct Db<S> {
    source: S,
    geometry: Geometry,
    page: Vec<u8>,
    chunk: Vec<u8>,
    overflow: Vec<u8>,
}

fn be16(bytes: &[u8], at: usize) -> Option<usize> {
    let pair = bytes.get(at..at.checked_add(2)?)?;
    Some(usize::from(u16::from_be_bytes(pair.try_into().ok()?)))
}

fn be32(bytes: &[u8], at: usize) -> Option<u32> {
    let quad = bytes.get(at..at.checked_add(4)?)?;
    Some(u32::from_be_bytes(quad.try_into().ok()?))
}

fn varint(bytes: &[u8], at: usize) -> Option<(u64, usize)> {
    let mut value = 0u64;
    for index in 0..VARINT_BYTES_MAX {
        let byte = *bytes.get(at.checked_add(index)?)?;
        if index == VARINT_BYTES_MAX - 1 {
            return Some(((value << 8) | u64::from(byte), at + VARINT_BYTES_MAX));
        }
        value = (value << 7) | u64::from(byte & 0x7f);
        if byte & 0x80 == 0 {
            return Some((value, at + index + 1));
        }
    }
    None
}

fn geometry(header: &[u8], len_bytes: u64) -> Result<Geometry, DbError> {
    if header.get(..MAGIC.len()) != Some(MAGIC.as_slice()) {
        return Err(DbError::BadHeader);
    }
    let page_bytes = match be16(header, 16).ok_or(DbError::BadHeader)? {
        1 => PAGE_BYTES_MAX,
        size => size,
    };
    if !page_bytes.is_power_of_two() || !(PAGE_BYTES_MIN..=PAGE_BYTES_MAX).contains(&page_bytes) {
        return Err(DbError::BadPageSize);
    }
    if header.get(18..20) != Some([ROLLBACK_FORMAT, ROLLBACK_FORMAT].as_slice()) {
        return Err(DbError::NotRollbackJournal);
    }
    let reserved = usize::from(*header.get(20).ok_or(DbError::BadHeader)?);
    let usable_bytes = page_bytes - reserved.min(page_bytes);
    if usable_bytes < USABLE_BYTES_MIN {
        return Err(DbError::BadPageSize);
    }
    if be32(header, 56) != Some(UTF8_ENCODING) {
        return Err(DbError::NotUtf8);
    }
    let page_bytes_u64 = u64::try_from(page_bytes).map_err(|_| DbError::BadPageSize)?;
    let pages = u32::try_from(len_bytes / page_bytes_u64).map_err(|_| DbError::TooLarge)?;
    Ok(Geometry {
        page_bytes,
        usable_bytes,
        pages,
    })
}

impl<S: PageSource> Db<S> {
    pub fn open(mut source: S) -> Result<Db<S>, DbError> {
        let len_bytes = source.len_bytes();
        if len_bytes > DB_BYTES_MAX {
            return Err(DbError::TooLarge);
        }
        let mut header = [0u8; HEADER_BYTES];
        source
            .read_exact_at(0, &mut header)
            .map_err(|_| DbError::BadHeader)?;
        let geometry = geometry(&header, len_bytes)?;
        let mut page = Vec::new();
        page.try_reserve_exact(geometry.page_bytes)
            .map_err(|_| DbError::TooLarge)?;
        page.resize(geometry.page_bytes, 0);
        let mut chunk = Vec::new();
        chunk
            .try_reserve_exact(geometry.page_bytes)
            .map_err(|_| DbError::TooLarge)?;
        chunk.resize(geometry.page_bytes, 0);
        Ok(Db {
            source,
            geometry,
            page,
            chunk,
            overflow: Vec::new(),
        })
    }

    pub fn pages(&self) -> u32 {
        self.geometry.pages
    }

    pub fn table_root(&mut self, name: &str) -> Result<u32, DbError> {
        let mut root = None;
        self.scan(SCHEMA_ROOT_PAGE, |row| {
            let [kind, row_name, _, page, ..] = row.columns::<SCHEMA_COLUMNS>()?;
            if kind.bytes() == Some(b"table") && row_name.bytes() == Some(name.as_bytes()) {
                let page = page.int().ok_or(DbError::BadRecord)?;
                root = Some(u32::try_from(page).map_err(|_| DbError::BadRecord)?);
            }
            Ok(())
        })?;
        root.ok_or(DbError::NoTable)
    }
}

fn read_page<S: PageSource>(
    source: &mut S,
    geometry: Geometry,
    page: u32,
    out: &mut [u8],
) -> Result<(), DbError> {
    if page == 0 || page > geometry.pages {
        return Err(DbError::BadPageNumber { page });
    }
    let offset = u64::from(page - 1)
        .checked_mul(u64::try_from(geometry.page_bytes).map_err(|_| DbError::BadPageSize)?)
        .ok_or(DbError::BadPageNumber { page })?;
    source
        .read_exact_at(offset, out)
        .map_err(|_| DbError::BadPageNumber { page })
}

#[derive(Clone, Copy, Debug)]
pub struct Row<'a> {
    pub rowid: i64,
    pub payload: &'a [u8],
}

fn serial_len(serial: u64) -> Option<usize> {
    match serial {
        0 | 8 | 9 => Some(0),
        1 => Some(1),
        2 => Some(2),
        3 => Some(3),
        4 => Some(4),
        5 => Some(6),
        6 | 7 => Some(8),
        10 | 11 => None,
        n => usize::try_from((n - 12) / 2).ok(),
    }
}

fn signed(bytes: &[u8]) -> i64 {
    let negative = bytes.first().is_some_and(|byte| byte & 0x80 != 0);
    let start = if negative { -1i64 } else { 0 };
    bytes
        .iter()
        .fold(start, |value, byte| (value << 8) | i64::from(*byte))
}

fn value(serial: u64, body: &[u8]) -> Value<'_> {
    match serial {
        0 => Value::Null,
        1..=6 => Value::Int(signed(body)),
        7 => Value::Real(body.iter().fold(0u64, |v, b| (v << 8) | u64::from(*b))),
        8 => Value::Int(0),
        9 => Value::Int(1),
        n if n % 2 == 0 => Value::Blob(body),
        _ => Value::Text(body),
    }
}

impl<'a> Row<'a> {
    pub fn columns<const N: usize>(&self) -> Result<[Value<'a>; N], DbError> {
        decode(self.payload)
    }
}

pub fn decode<const N: usize>(payload: &[u8]) -> Result<[Value<'_>; N], DbError> {
    assert!(N <= COLUMNS_MAX);
    let (header_len, mut at) = varint(payload, 0).ok_or(DbError::BadRecord)?;
    let header_end = usize::try_from(header_len)
        .ok()
        .filter(|end| *end <= payload.len() && *end >= at)
        .ok_or(DbError::BadRecord)?;
    let mut body_at = header_end;
    let mut out: [Value<'_>; N] = core::array::from_fn(|_| Value::Null);
    for slot in &mut out {
        if at >= header_end {
            break;
        }
        let (serial, next) = varint(payload, at).ok_or(DbError::BadRecord)?;
        if next > header_end {
            return Err(DbError::BadRecord);
        }
        at = next;
        let len = serial_len(serial).ok_or(DbError::BadRecord)?;
        let end = body_at.checked_add(len).ok_or(DbError::BadRecord)?;
        let body = payload.get(body_at..end).ok_or(DbError::BadRecord)?;
        *slot = value(serial, body);
        body_at = end;
    }
    Ok(out)
}

struct Frame {
    children: Vec<u32>,
    next: usize,
}

struct Visited {
    bits: Vec<u64>,
}

impl Visited {
    fn new(pages: u32) -> Visited {
        let words = usize::try_from(pages / 64 + 1).unwrap_or(0);
        Visited {
            bits: alloc::vec![0; words],
        }
    }

    fn insert(&mut self, page: u32) -> Result<(), DbError> {
        let word = usize::try_from(page / 64).map_err(|_| DbError::BadPageNumber { page })?;
        let bit = 1u64 << (page % 64);
        let slot = self
            .bits
            .get_mut(word)
            .ok_or(DbError::BadPageNumber { page })?;
        if *slot & bit != 0 {
            return Err(DbError::PageRevisited { page });
        }
        *slot |= bit;
        Ok(())
    }
}

struct PageView {
    page: u32,
    kind: u8,
    cells: usize,
    pointers_at: usize,
    right: u32,
}

fn view(bytes: &[u8], page: u32) -> Result<PageView, DbError> {
    let bad = DbError::BadPage { page };
    let header_at = if page == SCHEMA_ROOT_PAGE {
        HEADER_BYTES
    } else {
        0
    };
    let kind = *bytes.get(header_at).ok_or(bad)?;
    let cells = be16(bytes, header_at + 3).ok_or(bad)?;
    let (pointers_at, right) = match kind {
        INTERIOR_TABLE => (header_at + 12, be32(bytes, header_at + 8).ok_or(bad)?),
        LEAF_TABLE => (header_at + 8, 0),
        _ => return Err(bad),
    };
    if pointers_at + 2 * cells > bytes.len() {
        return Err(bad);
    }
    Ok(PageView {
        page,
        kind,
        cells,
        pointers_at,
        right,
    })
}

fn cell_at(bytes: &[u8], view: &PageView, cell: usize) -> Result<usize, DbError> {
    let bad = DbError::BadPage { page: view.page };
    let at = be16(bytes, view.pointers_at + 2 * cell).ok_or(bad)?;
    if at < view.pointers_at + 2 * view.cells || at >= bytes.len() {
        return Err(bad);
    }
    Ok(at)
}

fn children(bytes: &[u8], view: &PageView) -> Result<Vec<u32>, DbError> {
    let mut out = Vec::new();
    for cell in 0..view.cells {
        let at = cell_at(bytes, view, cell)?;
        out.push(be32(bytes, at).ok_or(DbError::BadPage { page: view.page })?);
    }
    out.push(view.right);
    Ok(out)
}

fn local_len(usable: usize, payload_len: usize) -> usize {
    let max_local = usable - 35;
    if payload_len <= max_local {
        return payload_len;
    }
    let min_local = (usable - 12) * 32 / 255 - 23;
    let local = min_local + (payload_len - min_local) % (usable - 4);
    if local <= max_local { local } else { min_local }
}

impl<S: PageSource> Db<S> {
    pub fn scan(
        &mut self,
        root: u32,
        mut visit: impl FnMut(Row<'_>) -> Result<(), DbError>,
    ) -> Result<(), DbError> {
        let geometry = self.geometry;
        let mut visited = Visited::new(geometry.pages);
        let mut stack: Vec<Frame> = Vec::new();
        let mut rows = 0usize;
        let mut next = Some(root);
        // Bound: each turn reads a page not read before or pops a frame; pages are read once.
        loop {
            if let Some(page) = next.take() {
                visited.insert(page)?;
                read_page(&mut self.source, geometry, page, &mut self.page)?;
                let view = view(&self.page, page)?;
                if view.kind == INTERIOR_TABLE {
                    if stack.len() >= DEPTH_MAX {
                        return Err(DbError::TooDeep);
                    }
                    let children = children(&self.page, &view)?;
                    stack.push(Frame { children, next: 0 });
                } else {
                    rows = rows.checked_add(view.cells).ok_or(DbError::TooManyRows)?;
                    if rows > ROWS_MAX {
                        return Err(DbError::TooManyRows);
                    }
                    self.leaf(&view, &mut visit)?;
                }
            }
            let Some(frame) = stack.last_mut() else {
                return Ok(());
            };
            match frame.children.get(frame.next) {
                Some(child) => {
                    next = Some(*child);
                    frame.next += 1;
                }
                None => {
                    stack.pop();
                }
            }
        }
    }

    fn leaf(
        &mut self,
        view: &PageView,
        visit: &mut impl FnMut(Row<'_>) -> Result<(), DbError>,
    ) -> Result<(), DbError> {
        let bad = DbError::BadPage { page: view.page };
        for cell in 0..view.cells {
            let at = cell_at(&self.page, view, cell)?;
            let (payload_len, at) = varint(&self.page, at).ok_or(bad)?;
            let (rowid, at) = varint(&self.page, at).ok_or(bad)?;
            let payload_len = usize::try_from(payload_len).map_err(|_| DbError::RecordTooLarge)?;
            if payload_len > RECORD_BYTES_MAX {
                return Err(DbError::RecordTooLarge);
            }
            let local = local_len(self.geometry.usable_bytes, payload_len);
            let rowid = rowid.cast_signed();
            let usable = self.geometry.usable_bytes;
            let local_bytes = self
                .page
                .get(at..at + local)
                .filter(|_| at + local <= usable);
            let local_bytes = local_bytes.ok_or(bad)?;
            if local == payload_len {
                visit(Row {
                    rowid,
                    payload: local_bytes,
                })?;
                continue;
            }
            let first = be32(&self.page, at + local).ok_or(bad)?;
            self.overflow.clear();
            self.overflow
                .try_reserve_exact(payload_len)
                .map_err(|_| DbError::RecordTooLarge)?;
            self.overflow.extend_from_slice(local_bytes);
            self.follow(payload_len, first)?;
            visit(Row {
                rowid,
                payload: &self.overflow,
            })?;
        }
        Ok(())
    }

    fn follow(&mut self, payload_len: usize, first: u32) -> Result<(), DbError> {
        let geometry = self.geometry;
        let chunk_bytes = geometry.usable_bytes - OVERFLOW_POINTER_BYTES;
        let pages_max = (payload_len - self.overflow.len()).div_ceil(chunk_bytes);
        let mut next = first;
        for _ in 0..pages_max {
            read_page(&mut self.source, geometry, next, &mut self.chunk)?;
            let take = chunk_bytes.min(payload_len - self.overflow.len());
            let bytes = self
                .chunk
                .get(OVERFLOW_POINTER_BYTES..OVERFLOW_POINTER_BYTES + take)
                .ok_or(DbError::BadPage { page: next })?;
            self.overflow.extend_from_slice(bytes);
            next = be32(&self.chunk, 0).ok_or(DbError::BadPage { page: next })?;
        }
        if self.overflow.len() != payload_len || next != 0 {
            return Err(DbError::BadRecord);
        }
        Ok(())
    }
}
