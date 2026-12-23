#![no_main]

use anon_rpc_tor::client::md_file_lines;
use anon_rpc_tor::dir::{microdesc_digest, microdescs};
use libfuzzer_sys::fuzz_target;

const KEPT: &str = concat!(
    "onion-key\n",
    "-----BEGIN RSA PUBLIC KEY-----\n",
    "MIGJAoGBAKQZ1kmo8X2H9dJeAiGmm2Oi0XMVYKXrFMnG9g3YnoTWO1nr03lJPvnM\n",
    "JXj4hxx9XBHKkwr4bG2KeT8umxTVd2r/LOUxkgu/0nizaCs4tBqsauH6hL81tXSi\n",
    "0vxYhR7Vvtt4K3idvlMvzDit+l8LseT4foqz2DDAAOO2noy6LjCvAgMBAAE=\n",
    "-----END RSA PUBLIC KEY-----\n",
    "ntor-onion-key 9ZKXxUHTPHb2eh+blYaGWuNmzm9zMkNdhvNbD4bsESI\n",
    "family-ids ed25519:Fcia+i67++04kJC0e8p+bptCGSlm3RIB96muSwqkUHk\n",
    "id ed25519 GmW8Ek+T9iRRnR6DpyYwGEYulhobUgc1vwCPoBolVmI\n",
);
const TORN: &str = concat!(
    "onion-key\n",
    "-----BEGIN RSA PUBLIC KEY-----\n",
    "MIGJAoGBAKQZ1kmo8X2H9dJeAiGmm2Oi0XMVYKXrFMnG9g3YnoTWO1nr03lJPvnM\n",
    "JXj4hxx9XBHKkwr4bG2KeT8umxTVd2r/LOUxkgu/0nizaCs4tBqsauH6hL81tXSi\n",
    "0vxYhR7Vvtt4K3idvlMvzDit+l8LseT4foqz2DDAAOO2noy6LjCvAgMBAAE=\n",
    "-----END RSA PUBLIC KEY-----\n",
    "ntor-onion-key LsZt0ezsm2rMsGFVLEj7fdMQuyiOr6F+q8L57wvgojY\n",
    "id ed25519 9d6z8hTTM0GBkbI2Va82/GuRjEjW9tK0maw2octf/ws\n",
);
const APPENDED: &str = concat!(
    "onion-key\n",
    "-----BEGIN RSA PUBLIC KEY-----\n",
    "MIGJAoGBAKQZ1kmo8X2H9dJeAiGmm2Oi0XMVYKXrFMnG9g3YnoTWO1nr03lJPvnM\n",
    "JXj4hxx9XBHKkwr4bG2KeT8umxTVd2r/LOUxkgu/0nizaCs4tBqsauH6hL81tXSi\n",
    "0vxYhR7Vvtt4K3idvlMvzDit+l8LseT4foqz2DDAAOO2noy6LjCvAgMBAAE=\n",
    "-----END RSA PUBLIC KEY-----\n",
    "ntor-onion-key Bl65gUjkYgvlnnNDb+XylV/SrE1Jh+g8wXNoRm6xLgA\n",
    "id ed25519 /j++356wbUYQPFdlm1gyNBG834e21GBu78fahxwZ3fI\n",
);

fn reads_back(file: &str, doc: &str) -> bool {
    let want = microdesc_digest(doc);
    microdescs(file)
        .any(|document| document.parsed.is_ok() && microdesc_digest(document.text) == want)
}

fuzz_target!(|data: &[u8]| {
    let (text, kept_len) = md_file_lines(data.to_vec());
    assert!(kept_len <= data.len() && text.len() == kept_len);
    assert!(kept_len == 0 || data[kept_len - 1] == b'\n');
    assert_eq!(text.as_bytes(), &data[..kept_len]);

    let cut = data
        .first()
        .map_or(0, |&byte| usize::from(byte) * TORN.len() / 255);
    let torn = [KEPT, TORN.get(..cut).unwrap_or(TORN)].concat();
    let (mut file, _) = md_file_lines(torn.into_bytes());
    assert!(
        file.len() >= KEPT.len(),
        "a torn tail never costs a whole entry"
    );
    file.push_str(APPENDED);
    assert!(
        reads_back(&file, KEPT),
        "the whole entry before a torn tail reads back"
    );
    assert!(
        reads_back(&file, APPENDED),
        "an append after a torn tail reads back"
    );
    assert_eq!(reads_back(&file, TORN), cut == TORN.len());
});
