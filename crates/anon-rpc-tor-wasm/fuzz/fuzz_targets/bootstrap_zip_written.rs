#![no_main]

use std::io::{Cursor, Write};

use ::zip::write::SimpleFileOptions;
use ::zip::{CompressionMethod, ZipWriter};
use anon_rpc_tor_wasm::zip::{self, ENTRIES_MAX, ZipError};
use libfuzzer_sys::fuzz_target;

fn files(data: &[u8]) -> Vec<(String, Vec<u8>)> {
    let mut files = Vec::new();
    let mut rest = data;
    // Bound: each pass consumes at least three bytes of the input.
    while let [name_len, len_low, len_high, tail @ ..] = rest {
        let name_len = usize::from(*name_len % 64);
        let len = usize::from(u16::from_le_bytes([*len_low, *len_high]) % 4_096);
        let Some((name, tail)) = tail.split_at_checked(name_len.min(tail.len())) else {
            break;
        };
        let (contents, tail) = tail.split_at(len.min(tail.len()));
        files.push((
            String::from_utf8_lossy(name).into_owned(),
            contents.to_vec(),
        ));
        rest = tail;
    }
    files
}

fn written(files: &[(String, Vec<u8>)]) -> Option<Vec<u8>> {
    let mut writer = ZipWriter::new(Cursor::new(Vec::new()));
    let options = SimpleFileOptions::default().compression_method(CompressionMethod::Stored);
    for (name, contents) in files {
        writer.start_file(name.as_str(), options).ok()?;
        writer.write_all(contents).ok()?;
    }
    Some(writer.finish().ok()?.into_inner())
}

fuzz_target!(|data: &[u8]| {
    let files = files(data);
    let Some(archive) = written(&files) else {
        return;
    };
    match zip::entries(&archive) {
        Ok(entries) => {
            assert_eq!(entries.len(), files.len());
            for (entry, (name, contents)) in entries.iter().zip(&files) {
                assert_eq!(entry.name, name);
                assert_eq!(entry.data, contents.as_slice());
            }
        }
        Err(ZipError::TooManyEntries) => assert!(files.len() > usize::from(ENTRIES_MAX)),
        Err(ZipError::DuplicateName) => {
            let mut names: Vec<&str> = files.iter().map(|(name, _)| name.as_str()).collect();
            names.sort_unstable();
            assert!(names.windows(2).any(|pair| pair[0] == pair[1]));
        }
        Err(error) => panic!("we refuse an archive the zip crate wrote: {error:?}"),
    }
});
