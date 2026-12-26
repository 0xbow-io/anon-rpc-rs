#![no_main]

use std::io::{Cursor, Read};

use anon_rpc_tor_wasm::zip;
use libfuzzer_sys::fuzz_target;

type Entry = (String, Result<Vec<u8>, String>);

fn theirs(data: &[u8]) -> Option<Vec<Entry>> {
    let mut archive = ::zip::ZipArchive::new(Cursor::new(data)).ok()?;
    let mut entries = Vec::new();
    for index in 0..archive.len() {
        let mut file = archive.by_index(index).ok()?;
        let name = file.name().ok()?.into_owned();
        let mut contents = Vec::new();
        let read = file
            .read_to_end(&mut contents)
            .map(|_| contents)
            .map_err(|error| error.to_string());
        entries.push((name, read));
    }
    Some(entries)
}

fuzz_target!(|data: &[u8]| {
    let ours = zip::entries(data);
    let theirs = theirs(data);
    match (&ours, &theirs) {
        (Ok(ours), Some(theirs)) => {
            assert_eq!(ours.len(), theirs.len());
            for (entry, (name, read)) in ours.iter().zip(theirs) {
                assert_eq!(entry.name, name);
                match read {
                    Ok(contents) => assert_eq!(entry.data, contents.as_slice()),
                    Err(error) => assert!(error.contains("checksum"), "{error}"),
                }
            }
        }
        (Ok(ours), None) => panic!("ours read {} entries the oracle refuses", ours.len()),
        (Err(_), _) => {}
    }
});
