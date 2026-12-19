use alloc::vec::Vec;

pub const ENTRIES_MAX: u16 = 16;
pub const COMMENT_LEN_MAX: usize = 0xffff;

const END_SIGNATURE: u32 = 0x0605_4b50;
const CENTRAL_SIGNATURE: u32 = 0x0201_4b50;
const LOCAL_SIGNATURE: u32 = 0x0403_4b50;
const END_LEN: usize = 22;
const CENTRAL_LEN: usize = 46;
const LOCAL_LEN: usize = 30;
const METHOD_STORED: u16 = 0;
const FLAG_ENCRYPTED: u16 = 1;
const ZIP64_U16: u16 = 0xffff;
const ZIP64_U32: u32 = 0xffff_ffff;

const _: () = assert!(COMMENT_LEN_MAX == u16::MAX as usize);
const _: () = assert!(ENTRIES_MAX < ZIP64_U16);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ZipError {
    NoEnd,
    MultipleDisks,
    EntryCounts,
    TooManyEntries,
    Zip64,
    CentralDirectory,
    Method(u16),
    Encrypted,
    SizeMismatch,
    LocalHeader,
    NameMismatch,
    Name,
    DuplicateName,
    Truncated,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Entry<'a> {
    pub name: &'a str,
    pub data: &'a [u8],
    pub data_at: usize,
}

struct End {
    entries: u16,
    directory_at: usize,
}

struct Central<'a> {
    name: &'a [u8],
    data_len: usize,
    local_at: usize,
    header_len: usize,
}

fn u16_at(bytes: &[u8], at: usize) -> Option<u16> {
    let end = at.checked_add(2)?;
    let field: [u8; 2] = bytes.get(at..end)?.try_into().ok()?;
    Some(u16::from_le_bytes(field))
}

fn u32_at(bytes: &[u8], at: usize) -> Option<u32> {
    let end = at.checked_add(4)?;
    let field: [u8; 4] = bytes.get(at..end)?.try_into().ok()?;
    Some(u32::from_le_bytes(field))
}

fn usize_of(value: u32) -> Result<usize, ZipError> {
    usize::try_from(value).map_err(|_| ZipError::Truncated)
}

fn find_end(archive: &[u8]) -> Result<usize, ZipError> {
    let last = archive.len().checked_sub(END_LEN).ok_or(ZipError::NoEnd)?;
    let first = last.saturating_sub(COMMENT_LEN_MAX);
    for at in (first..=last).rev() {
        if u32_at(archive, at) != Some(END_SIGNATURE) {
            continue;
        }
        let comment_len = usize::from(u16_at(archive, at + 20).ok_or(ZipError::NoEnd)?);
        if at + END_LEN + comment_len == archive.len() {
            return Ok(at);
        }
    }
    Err(ZipError::NoEnd)
}

fn read_end(archive: &[u8], at: usize) -> Result<End, ZipError> {
    let field = |offset: usize| u16_at(archive, at + offset).ok_or(ZipError::NoEnd);
    let word = |offset: usize| u32_at(archive, at + offset).ok_or(ZipError::NoEnd);
    if field(4)? != 0 || field(6)? != 0 {
        return Err(ZipError::MultipleDisks);
    }
    let on_disk = field(8)?;
    let entries = field(10)?;
    let directory_len = word(12)?;
    let directory_at = word(16)?;
    if entries == ZIP64_U16 || directory_len == ZIP64_U32 || directory_at == ZIP64_U32 {
        return Err(ZipError::Zip64);
    }
    if on_disk != entries {
        return Err(ZipError::EntryCounts);
    }
    if entries > ENTRIES_MAX {
        return Err(ZipError::TooManyEntries);
    }
    let directory_at = usize_of(directory_at)?;
    let directory_end = directory_at
        .checked_add(usize_of(directory_len)?)
        .ok_or(ZipError::CentralDirectory)?;
    if directory_end != at {
        return Err(ZipError::CentralDirectory);
    }
    Ok(End {
        entries,
        directory_at,
    })
}

fn read_central(directory: &[u8], at: usize) -> Result<Central<'_>, ZipError> {
    let field = |offset: usize| u16_at(directory, at + offset).ok_or(ZipError::CentralDirectory);
    let word = |offset: usize| u32_at(directory, at + offset).ok_or(ZipError::CentralDirectory);
    if word(0)? != CENTRAL_SIGNATURE {
        return Err(ZipError::CentralDirectory);
    }
    let flags = field(8)?;
    let method = field(10)?;
    let packed_len = word(20)?;
    let data_len = word(24)?;
    let name_len = usize::from(field(28)?);
    let extra_len = usize::from(field(30)?);
    let comment_len = usize::from(field(32)?);
    let local_at = word(42)?;
    if packed_len == ZIP64_U32 || data_len == ZIP64_U32 || local_at == ZIP64_U32 {
        return Err(ZipError::Zip64);
    }
    if field(34)? != 0 {
        return Err(ZipError::MultipleDisks);
    }
    if flags & FLAG_ENCRYPTED != 0 {
        return Err(ZipError::Encrypted);
    }
    if method != METHOD_STORED {
        return Err(ZipError::Method(method));
    }
    if packed_len != data_len {
        return Err(ZipError::SizeMismatch);
    }
    let name_at = at + CENTRAL_LEN;
    let name = directory
        .get(name_at..name_at + name_len)
        .ok_or(ZipError::CentralDirectory)?;
    Ok(Central {
        name,
        data_len: usize_of(data_len)?,
        local_at: usize_of(local_at)?,
        header_len: CENTRAL_LEN + name_len + extra_len + comment_len,
    })
}

fn local_data<'a>(
    archive: &'a [u8],
    central: &Central<'_>,
    data_end_max: usize,
) -> Result<(&'a [u8], usize), ZipError> {
    let at = central.local_at;
    if u32_at(archive, at) != Some(LOCAL_SIGNATURE) {
        return Err(ZipError::LocalHeader);
    }
    let field = |offset: usize| u16_at(archive, at + offset).ok_or(ZipError::LocalHeader);
    if field(6)? & FLAG_ENCRYPTED != 0 {
        return Err(ZipError::Encrypted);
    }
    if field(8)? != METHOD_STORED {
        return Err(ZipError::LocalHeader);
    }
    let name_len = usize::from(field(26)?);
    let extra_len = usize::from(field(28)?);
    let name_at = at + LOCAL_LEN;
    let name = archive
        .get(name_at..name_at + name_len)
        .ok_or(ZipError::LocalHeader)?;
    if name != central.name {
        return Err(ZipError::NameMismatch);
    }
    let data_at = name_at + name_len + extra_len;
    let data_end = data_at
        .checked_add(central.data_len)
        .ok_or(ZipError::Truncated)?;
    if data_end > data_end_max {
        return Err(ZipError::Truncated);
    }
    let data = archive.get(data_at..data_end).ok_or(ZipError::Truncated)?;
    Ok((data, data_at))
}

pub fn entries(archive: &[u8]) -> Result<Vec<Entry<'_>>, ZipError> {
    let end_at = find_end(archive)?;
    let end = read_end(archive, end_at)?;
    let directory = archive
        .get(end.directory_at..end_at)
        .ok_or(ZipError::CentralDirectory)?;
    let mut found: Vec<Entry<'_>> = Vec::new();
    let mut at = 0;
    for _ in 0..end.entries {
        let central = read_central(directory, at)?;
        at += central.header_len;
        let name = core::str::from_utf8(central.name).map_err(|_| ZipError::Name)?;
        if found.iter().any(|entry| entry.name == name) {
            return Err(ZipError::DuplicateName);
        }
        let (data, data_at) = local_data(archive, &central, end.directory_at)?;
        assert!(data.len() == central.data_len, "an entry holds its size");
        found.push(Entry {
            name,
            data,
            data_at,
        });
    }
    if at != directory.len() {
        return Err(ZipError::CentralDirectory);
    }
    assert!(
        found.len() == usize::from(end.entries),
        "one entry per central header"
    );
    Ok(found)
}

pub fn find<'a, 'e>(entries: &'e [Entry<'a>], name: &str) -> Option<&'e Entry<'a>> {
    entries.iter().find(|entry| entry.name == name)
}
