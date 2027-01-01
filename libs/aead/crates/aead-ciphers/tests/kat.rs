use std::collections::BTreeMap;

use aes_gcm::gcm::{Aes128Gcm, Aes256Gcm};
use aes_gcm::polyval::Uhf;
use aes_gcm_siv::Aes256GcmSiv;
use chacha20_poly1305::chacha20poly1305::{ChaCha20Poly1305, XChaCha20Poly1305};
use chacha20_poly1305::{chacha20, poly1305};
use kat::{Backends, Step, Width};

mod kat {
    pub use aes_gcm::kat::*;
    pub use chacha20_poly1305::kat::*;
}

const EXPECTED_COUNTS: [(&str, usize); 12] = [
    ("fips197.txt", 764),
    ("gcm-spec.txt", 267),
    ("go-stdlib.txt", 188),
    ("oracle.txt", 555),
    ("refusals.txt", 28),
    ("rfc8439.txt", 70),
    ("rfc8448.txt", 108),
    ("rfc8452.txt", 92),
    ("ring.txt", 678),
    ("rustcrypto-aes.txt", 6936),
    ("rustcrypto.txt", 3927),
    ("xchacha-draft03.txt", 17),
];

const FLIPPABLE: [&str; 6] = [
    "chacha-aead-open",
    "xchacha-aead-open",
    "aead-open",
    "gcm-ad",
    "gcm-siv-open",
    "tls13-deprotect",
];

type Fields = BTreeMap<String, String>;
type FileResult = (String, BTreeMap<String, (usize, usize)>, Vec<String>, usize);
type Value = Option<Vec<u8>>;

fn parse_hex(text: &str) -> Result<Vec<u8>, String> {
    let mut out = Vec::new();
    for part in text.split('+') {
        let pieces: Vec<&str> = part.split(':').collect();
        match pieces.as_slice() {
            ["rep", count, hex] => {
                let n: usize = count
                    .parse()
                    .map_err(|_| format!("bad count in '{text}'"))?;
                let unit = plain_hex(hex)?;
                for _ in 0..n {
                    out.extend_from_slice(&unit);
                }
            }
            ["seq", count] => {
                let n: usize = count
                    .parse()
                    .map_err(|_| format!("bad length in '{text}'"))?;
                out.extend((0..n).map(|i| i.to_le_bytes()[0]));
            }
            [hex] => out.extend(plain_hex(hex)?),
            _ => return Err(format!("bad field '{text}'")),
        }
    }
    Ok(out)
}

fn plain_hex(text: &str) -> Result<Vec<u8>, String> {
    ct_hex::decode(text.as_bytes(), ct_hex::Alphabet::Either)
        .map_err(|e| format!("bad hex '{text}': {e}"))
}

fn hex_number17(text: &str) -> Result<Vec<u8>, String> {
    let digits = text.trim_start_matches('0');
    if digits.len() > 34 {
        return Err(format!("{text} is over 136 bits"));
    }
    plain_hex(&format!("{digits:0>34}"))
}

struct Line<'a> {
    fields: Fields,
    name: &'a str,
}

impl Line<'_> {
    fn str(&self, key: &str) -> Result<&str, String> {
        self.fields
            .get(key)
            .map(String::as_str)
            .ok_or_else(|| format!("missing field '{key}'"))
    }

    fn hex(&self, key: &str) -> Result<Vec<u8>, String> {
        parse_hex(self.str(key)?)
    }

    fn hex_or_error(&self, key: &str) -> Result<Value, String> {
        let v = self.str(key)?;
        if v == "error" {
            Ok(None)
        } else {
            parse_hex(v).map(Some)
        }
    }

    fn nat(&self, key: &str) -> Result<u64, String> {
        let v = self.str(key)?;
        v.parse()
            .map_err(|_| format!("field '{key}' is not a number: '{v}'"))
    }

    fn array<const N: usize>(&self, key: &str) -> Result<[u8; N], String> {
        let b = self.hex(key)?;
        b.as_slice()
            .try_into()
            .map_err(|_| format!("field '{key}' is {} octets, not {N}", b.len()))
    }

    fn counter(&self) -> Result<u32, String> {
        u32::try_from(self.nat("counter")?).map_err(|_| "counter is not a 32-bit value".to_owned())
    }
}

fn words_be(words: &[u32]) -> Vec<u8> {
    words.iter().flat_map(|w| w.to_be_bytes()).collect()
}

fn state_of(bytes: &[u8]) -> Result<[u32; 16], String> {
    if bytes.len() != 64 {
        return Err("state is not 16 words".to_owned());
    }
    let mut s = [0u32; 16];
    for (i, w) in s.iter_mut().enumerate() {
        *w = u32::from_be_bytes(bytes[4 * i..4 * i + 4].try_into().expect("four octets"));
    }
    Ok(s)
}

struct Outcome {
    got: Value,
    expected: Value,
}

fn same(got: Vec<u8>, expected: Vec<u8>) -> Outcome {
    Outcome {
        got: Some(got),
        expected: Some(expected),
    }
}

fn flip_tag_bit(b: &mut [u8], tag_len: usize, i: usize) {
    if b.len() < tag_len || tag_len == 0 {
        return;
    }
    let j = b.len() - tag_len + i / 8 % tag_len;
    b[j] ^= 1 << (i % 8);
}

fn chacha_quarter_round(line: &Line<'_>) -> Result<Outcome, String> {
    let w = |k| -> Result<u32, String> {
        let b = line.hex(k)?;
        Ok(u32::from_be_bytes(
            b.as_slice()
                .try_into()
                .map_err(|_| format!("{k} is not one word"))?,
        ))
    };
    Ok(same(
        words_be(&kat::chacha_quarter_round(
            w("a")?,
            w("b")?,
            w("c")?,
            w("d")?,
        )),
        line.hex("out")?,
    ))
}

fn chacha_qround_state(line: &Line<'_>) -> Result<Outcome, String> {
    let s = state_of(&line.hex("state")?)?;
    let idx: Vec<usize> = line
        .str("idx")?
        .split(',')
        .map(|x| x.parse().map_err(|_| "bad idx"))
        .collect::<Result<_, _>>()?;
    let idx: [usize; 4] = idx.try_into().map_err(|_| "bad idx")?;
    if idx.iter().any(|&i| i >= 16) {
        return Err("index out of range".to_owned());
    }
    Ok(same(
        words_be(&kat::chacha_qround_state(s, idx)),
        line.hex("out")?,
    ))
}

fn chacha(line: &Line<'_>) -> Result<Outcome, String> {
    let key = || line.array::<32>("key");
    let nonce = || line.array::<12>("nonce");
    Ok(match line.name {
        "chacha-qround" => chacha_quarter_round(line)?,
        "chacha-qround-state" => chacha_qround_state(line)?,
        "chacha-setup" => same(
            words_be(&kat::chacha_setup(&key()?, line.counter()?, &nonce()?)),
            line.hex("state")?,
        ),
        "chacha-rounds" => same(
            words_be(&kat::chacha_rounds(&key()?, line.counter()?, &nonce()?)),
            line.hex("state")?,
        ),
        "chacha-block-state" => same(
            words_be(&kat::chacha_block_state(
                &key()?,
                line.counter()?,
                &nonce()?,
            )),
            line.hex("state")?,
        ),
        "chacha-block" => same(
            kat::chacha_block(&key()?, line.counter()?, &nonce()?).to_vec(),
            line.hex("out")?,
        ),
        "chacha20" => {
            let mut buffer = line.hex("pt")?;
            let mut portable = buffer.clone();
            let got = chacha20::apply_keystream(&key()?, line.counter()?, &nonce()?, &mut buffer)
                .ok()
                .map(|()| buffer);
            let scalar = kat::chacha20_portable(&key()?, line.counter()?, &nonce()?, &mut portable)
                .ok()
                .map(|()| portable);
            let got = if got == scalar { got } else { Some(Vec::new()) };
            Outcome {
                got,
                expected: line.hex_or_error("ct")?,
            }
        }
        _ => return Err(format!("unknown function '{}'", line.name)),
    })
}

fn poly(line: &Line<'_>) -> Result<Outcome, String> {
    let key = line.array::<32>("key")?;
    let both = |f: &dyn Fn(Width) -> Vec<u8>| {
        let wide = f(Width::Limbs64);
        if wide == f(Width::Limbs26) {
            wide
        } else {
            Vec::new()
        }
    };
    Ok(match line.name {
        "poly1305" => {
            let msg = line.hex("msg")?;
            let tag = both(&|w| kat::poly1305_mac(w, &key, &msg).to_vec());
            assert_eq!(
                poly1305::mac(&key, &msg).to_vec(),
                tag,
                "the public mac agrees"
            );
            same(tag, line.hex("tag")?)
        }
        "poly1305-r" => same(
            both(&|w| kat::poly1305_r(w, &key).to_vec()),
            hex_number17(line.str("r")?)?,
        ),
        "poly1305-s" => {
            let mut s = key[16..].to_vec();
            s.reverse();
            same([vec![0], s].concat(), hex_number17(line.str("s")?)?)
        }
        "poly1305-acc" => {
            let msg = line.hex("msg")?;
            same(
                both(&|w| kat::poly1305_accumulator(w, &key, &msg).to_vec()),
                hex_number17(line.str("acc")?)?,
            )
        }
        "poly1305-keygen" => same(
            {
                let nonce = line.array("nonce")?;
                let simd = kat::poly1305_key_gen(&key, &nonce);
                if simd == kat::poly1305_key_gen_portable(&key, &nonce) {
                    simd.to_vec()
                } else {
                    Vec::new()
                }
            },
            line.hex("otk")?,
        ),
        _ => return Err(format!("unknown function '{}'", line.name)),
    })
}

fn chacha_nonce(line: &Line<'_>) -> Result<[u8; 12], String> {
    if line.fields.contains_key("nonce") {
        line.array("nonce")
    } else {
        Ok([line.hex("constant")?, line.hex("iv")?]
            .concat()
            .try_into()
            .map_err(|_| "constant and iv are not 12 octets")?)
    }
}

fn read_tag(line: &Line<'_>, flip: Option<usize>) -> Result<[u8; 16], String> {
    let mut tag = line.array::<16>("tag")?;
    if let Some(i) = flip {
        tag[i / 8 % 16] ^= 1 << (i % 8);
    }
    Ok(tag)
}

fn chacha_aead(line: &Line<'_>, flip: Option<usize>) -> Result<Outcome, String> {
    let aad = line.hex("aad")?;
    if line.name == "chacha-aead-macdata" {
        return Ok(same(
            kat::chacha_mac_data(&aad, &line.hex("ct")?),
            line.hex("data")?,
        ));
    }
    let key = line.array::<32>("key")?;
    Ok(match line.name {
        "chacha-aead-seal" => Outcome {
            got: ChaCha20Poly1305::new(&key)
                .seal(&chacha_nonce(line)?, &aad, &line.hex("pt")?)
                .ok(),
            expected: line.hex_or_error("out")?,
        },
        "chacha-aead-open" => {
            let tag = read_tag(line, flip)?;
            let mut buffer = line.hex("ct")?;
            let got = ChaCha20Poly1305::new(&key)
                .open_in_place_detached(&chacha_nonce(line)?, &aad, &mut buffer, &tag)
                .ok()
                .map(|()| buffer);
            Outcome {
                got,
                expected: if flip.is_some() {
                    None
                } else {
                    line.hex_or_error("pt")?
                },
            }
        }
        "xchacha-aead-seal" => Outcome {
            got: XChaCha20Poly1305::new(&key)
                .seal(&line.array("nonce")?, &aad, &line.hex("pt")?)
                .ok(),
            expected: line.hex_or_error("out")?,
        },
        "xchacha-aead-open" => {
            let tag = read_tag(line, flip)?;
            let mut buffer = line.hex("ct")?;
            let got = XChaCha20Poly1305::new(&key)
                .open_in_place_detached(&line.array("nonce")?, &aad, &mut buffer, &tag)
                .ok()
                .map(|()| buffer);
            Outcome {
                got,
                expected: if flip.is_some() {
                    None
                } else {
                    line.hex_or_error("pt")?
                },
            }
        }
        _ => return Err(format!("unknown function '{}'", line.name)),
    })
}

fn xchacha(line: &Line<'_>) -> Result<Outcome, String> {
    let key = line.array::<32>("key")?;
    Ok(match line.name {
        "xchacha-hchacha" => same(
            kat::hchacha20(&key, &line.array("nonce")?).to_vec(),
            line.hex("out")?,
        ),
        "xchacha20" => {
            let mut buffer = line.hex("pt")?;
            let got = kat::xchacha20(&key, line.counter()?, &line.array("nonce")?, &mut buffer)
                .ok()
                .map(|()| buffer);
            Outcome {
                got,
                expected: line.hex_or_error("ct")?,
            }
        }
        _ => return Err(format!("unknown function '{}'", line.name)),
    })
}

fn both_backends(f: &dyn Fn(Backends) -> Value) -> Value {
    let detected = f(Backends::Detected);
    if detected == f(Backends::Portable) {
        detected
    } else {
        Some(Vec::new())
    }
}

fn rfc5116_seal(
    alg: &str,
    key: &[u8],
    nonce: &[u8],
    aad: &[u8],
    pt: &[u8],
) -> Result<Value, String> {
    let Ok(nonce) = <[u8; 12]>::try_from(nonce) else {
        return Ok(None);
    };
    Ok(match alg {
        "chacha20-poly1305" => <[u8; 32]>::try_from(key)
            .ok()
            .and_then(|k| ChaCha20Poly1305::new(&k).seal(&nonce, aad, pt).ok()),
        "aes-128-gcm" => <[u8; 16]>::try_from(key).ok().and_then(|k| {
            let portable = Aes128Gcm::new_portable(&k).seal(&nonce, aad, pt).ok();
            let detected = Aes128Gcm::new(&k).seal(&nonce, aad, pt).ok();
            if portable == detected {
                detected
            } else {
                Some(Vec::new())
            }
        }),
        "aes-256-gcm" => <[u8; 32]>::try_from(key).ok().and_then(|k| {
            let portable = Aes256Gcm::new_portable(&k).seal(&nonce, aad, pt).ok();
            let detected = Aes256Gcm::new(&k).seal(&nonce, aad, pt).ok();
            if portable == detected {
                detected
            } else {
                Some(Vec::new())
            }
        }),
        _ => return Err(format!("unknown algorithm '{alg}'")),
    })
}

fn rfc5116_open(
    alg: &str,
    key: &[u8],
    nonce: &[u8],
    aad: &[u8],
    sealed: &[u8],
) -> Result<Value, String> {
    let Ok(nonce) = <[u8; 12]>::try_from(nonce) else {
        return Ok(None);
    };
    Ok(match alg {
        "chacha20-poly1305" => <[u8; 32]>::try_from(key)
            .ok()
            .and_then(|k| ChaCha20Poly1305::new(&k).open(&nonce, aad, sealed).ok()),
        "aes-128-gcm" => <[u8; 16]>::try_from(key).ok().and_then(|k| {
            let portable = Aes128Gcm::new_portable(&k).open(&nonce, aad, sealed).ok();
            let detected = Aes128Gcm::new(&k).open(&nonce, aad, sealed).ok();
            if portable == detected {
                detected
            } else {
                Some(Vec::new())
            }
        }),
        "aes-256-gcm" => <[u8; 32]>::try_from(key).ok().and_then(|k| {
            let portable = Aes256Gcm::new_portable(&k).open(&nonce, aad, sealed).ok();
            let detected = Aes256Gcm::new(&k).open(&nonce, aad, sealed).ok();
            if portable == detected {
                detected
            } else {
                Some(Vec::new())
            }
        }),
        _ => return Err(format!("unknown algorithm '{alg}'")),
    })
}

fn aead(line: &Line<'_>, flip: Option<usize>) -> Result<Outcome, String> {
    let alg = line.str("alg")?;
    let (key, nonce, aad) = (line.hex("key")?, line.hex("nonce")?, line.hex("aad")?);
    Ok(match line.name {
        "aead-seal" => Outcome {
            got: rfc5116_seal(alg, &key, &nonce, &aad, &line.hex("pt")?)?,
            expected: line.hex_or_error("out")?,
        },
        "aead-open" => {
            let mut ct = line.hex("ct")?;
            if let Some(i) = flip {
                flip_tag_bit(&mut ct, 16, i);
            }
            Outcome {
                got: rfc5116_open(alg, &key, &nonce, &aad, &ct)?,
                expected: if flip.is_some() {
                    None
                } else {
                    line.hex_or_error("pt")?
                },
            }
        }
        _ => return Err(format!("unknown function '{}'", line.name)),
    })
}

fn gcm_siv(line: &Line<'_>, flip: Option<usize>) -> Result<Outcome, String> {
    let key = line.array("key")?;
    let nonce = line.array("nonce")?;
    let aad = line.hex("aad")?;
    let ciphers = [Aes256GcmSiv::new(&key), Aes256GcmSiv::new_portable(&key)];
    let both = |run: &dyn Fn(&Aes256GcmSiv) -> Value| {
        let [detected, portable] = ciphers.each_ref().map(run);
        if detected == portable {
            detected
        } else {
            Some(Vec::new())
        }
    };
    match line.name {
        "gcm-siv-seal" => {
            let pt = line.hex("pt")?;
            Ok(Outcome {
                got: both(&|cipher| cipher.seal(&nonce, &aad, &pt).ok()),
                expected: line.hex_or_error("out")?,
            })
        }
        "gcm-siv-open" => {
            let mut sealed = line.hex("out")?;
            if let Some(i) = flip {
                flip_tag_bit(&mut sealed, 16, i);
            }
            Ok(Outcome {
                got: both(&|cipher| cipher.open(&nonce, &aad, &sealed).ok()),
                expected: if flip.is_some() {
                    None
                } else {
                    line.hex_or_error("pt")?
                },
            })
        }
        _ => Err(format!("unknown function '{}'", line.name)),
    }
}

fn block(bytes: Vec<u8>) -> Result<[u8; 16], String> {
    bytes
        .try_into()
        .map_err(|_| "not a 16-octet block".to_owned())
}

fn aes_key(line: &Line<'_>) -> Result<Vec<u8>, String> {
    let key = line.hex("key")?;
    if ![16, 24, 32].contains(&key.len()) {
        return Err(format!("no AES variant has a {}-octet key", key.len()));
    }
    Ok(key)
}

fn encrypt(key: &[u8], x: &[u8; 16]) -> Vec<u8> {
    both_backends(&|b| Some(kat::aes_encrypt(b, key, x).to_vec())).expect("a block")
}

fn gf_mul(a: u8, b: u8) -> u8 {
    let (mut a, mut b, mut p) = (a, b, 0u8);
    while b != 0 {
        if b & 1 == 1 {
            p ^= a;
        }
        let high = a & 0x80;
        a <<= 1;
        if high != 0 {
            a ^= 0x1b;
        }
        b >>= 1;
    }
    p
}

fn mix_with(s: &[u8; 16], m: [u8; 4]) -> [u8; 16] {
    let mut out = [0u8; 16];
    for c in 0..4 {
        let col = &s[4 * c..4 * c + 4];
        for r in 0..4 {
            out[4 * c + r] = (0..4).fold(0, |acc, i| acc ^ gf_mul(m[i], col[(r + i) % 4]));
        }
    }
    out
}

fn mix_columns(s: &[u8; 16]) -> [u8; 16] {
    mix_with(s, [2, 3, 1, 1])
}

fn inv_mix_columns(s: &[u8; 16]) -> [u8; 16] {
    mix_with(s, [0x0e, 0x0b, 0x0d, 0x09])
}

fn inv_shift_rows(s: &[u8; 16]) -> [u8; 16] {
    let mut out = [0u8; 16];
    for c in 0..4 {
        for r in 0..4 {
            out[4 * ((c + r) % 4) + r] = s[4 * c + r];
        }
    }
    out
}

fn aes(line: &Line<'_>) -> Result<Outcome, String> {
    Ok(match line.name {
        "constant" => {
            let got = match line.str("name")? {
                "sbox" => kat::aes_sbox().to_vec(),
                "invsbox" => {
                    let sbox = kat::aes_sbox();
                    let mut inv = vec![0u8; 256];
                    for (x, &y) in sbox.iter().enumerate() {
                        inv[usize::from(y)] = u8::try_from(x).expect("below 256");
                    }
                    inv
                }
                "rcon" => kat::aes_rcon().to_vec(),
                n => return Err(format!("unknown constant '{n}'")),
            };
            same(got, line.hex("bytes")?)
        }
        "aes-keyexp" => {
            let words = kat::aes_key_expansion(&aes_key(line)?);
            let got = match line.fields.get("i") {
                Some(_) => {
                    let i = usize::try_from(line.nat("i")?).map_err(|_| "bad i")?;
                    words.get(i).copied().unwrap_or([0; 4]).to_vec()
                }
                None => words.concat(),
            };
            same(got, line.hex("w")?)
        }
        "aes-encrypt" => same(
            encrypt(&aes_key(line)?, &block(line.hex("in")?)?),
            line.hex("out")?,
        ),
        "aes-decrypt" | "aes-eqdecrypt" => same(
            encrypt(&aes_key(line)?, &block(line.hex("out")?)?),
            line.hex("in")?,
        ),
        "aes-trace" => aes_trace(line)?,
        _ => return Err(format!("unknown function '{}'", line.name)),
    })
}

fn aes_trace(line: &Line<'_>) -> Result<Outcome, String> {
    let key = aes_key(line)?;
    let input = block(line.hex("in")?)?;
    let round = usize::try_from(line.nat("round")?).map_err(|_| "bad round")?;
    let value = line.hex("value")?;
    let keys = kat::aes_round_keys(&key);
    let nr = keys.len() - 1;
    if round > nr {
        return Err(format!("round {round} past {nr}"));
    }
    let state = |r: usize, step: Step| kat::aes_trace(&key, &input, r, step).to_vec();
    let mode = line.str("mode")?;
    let step = line.str("step")?;
    if mode == "cipher" {
        let got = match step {
            "input" => input.to_vec(),
            "k_sch" => keys[round].to_vec(),
            "start" => state(round, Step::Start),
            "s_box" => state(round, Step::SBox),
            "s_row" => state(round, Step::SRow),
            "m_col" => state(round, Step::MCol),
            "output" => encrypt(&key, &input),
            s => return Err(format!("unknown step '{s}'")),
        };
        return Ok(same(got, value));
    }
    let j = nr + 1 - round.max(1);
    let v = block(value.clone())?;
    let finish = |state: &[u8; 16], r: usize, step: Step| {
        Ok(same(
            kat::aes_finish(&key, state, r, step).to_vec(),
            input.to_vec(),
        ))
    };
    match (mode, step) {
        ("inv" | "eqinv", "iinput") => Ok(same(input.to_vec(), value)),
        ("inv" | "eqinv", "ioutput") => Ok(same(encrypt(&key, &v), input.to_vec())),
        ("inv" | "eqinv", "ik_add") if round == nr => Ok(same(encrypt(&key, &v), input.to_vec())),
        ("inv", "ik_sch") => Ok(same(keys[nr - round].to_vec(), value)),
        ("inv" | "eqinv", "istart") => finish(&v, j, Step::SRow),
        ("inv", "is_row") => finish(&v, j, Step::SBox),
        ("inv", "is_box") | ("eqinv", "is_row") => finish(&v, j, Step::Start),
        ("inv", "ik_add") => finish(&v, j - 1, Step::MCol),
        ("eqinv", "ik_sch") if round == 0 || round == nr => {
            Ok(same(keys[nr - round].to_vec(), value))
        }
        ("eqinv", "ik_sch") => Ok(same(inv_mix_columns(&keys[nr - round]).to_vec(), value)),
        ("eqinv", "is_box") => finish(&inv_shift_rows(&v), j, Step::Start),
        ("eqinv", "im_col") => finish(&mix_columns(&v), j, Step::Start),
        ("eqinv", "ik_add") => finish(&v, j - 1, Step::SRow),
        (m, s) => Err(format!("unknown mode and step '{m}' '{s}'")),
    }
}

fn gcm_ad(line: &Line<'_>, flip: Option<usize>) -> Result<Outcome, String> {
    let (key, iv, ct, aad) = (
        aes_key(line)?,
        line.hex("iv")?,
        line.hex("ct")?,
        line.hex("aad")?,
    );
    let mut tag = line.hex("tag")?;
    let t = match line.fields.get("t") {
        Some(_) => usize::try_from(line.nat("t")?).map_err(|_| "bad t")?,
        None => 8 * tag.len(),
    };
    if let Some(i) = flip {
        let len = tag.len();
        flip_tag_bit(&mut tag, len, i);
    }
    Ok(Outcome {
        got: both_backends(&|b| kat::gcm_ad(b, &key, t, &iv, &ct, &aad, &tag)),
        expected: if flip.is_some() {
            None
        } else {
            line.hex_or_error("pt")?
        },
    })
}

fn polyval(line: &Line<'_>) -> Result<Outcome, String> {
    fn hash<const N: usize>(which: Backends, h: &[u8; 16], x: &[u8]) -> Value {
        let key = match which {
            Backends::Portable => Uhf::<N>::portable(h),
            Backends::Detected => Uhf::<N>::new(h),
        };
        let (blocks, rest) = x.as_chunks();
        rest.is_empty()
            .then(|| key.hash_padded(blocks, &[]).to_vec())
    }
    let (h, x) = (line.array("h")?, line.hex("x")?);
    Ok(Outcome {
        got: both_backends(&|b| {
            let eight = hash::<8>(b, &h, &x);
            (eight == hash::<2>(b, &h, &x)).then_some(eight).flatten()
        }),
        expected: line.hex_or_error("y")?,
    })
}

fn gcm(line: &Line<'_>, flip: Option<usize>) -> Result<Outcome, String> {
    Ok(match line.name {
        "ghash" => Outcome {
            got: both_backends(&|b| {
                kat::ghash(b, &block(line.hex("h").ok()?).ok()?, &line.hex("x").ok()?)
                    .map(|y| y.to_vec())
            }),
            expected: line.hex_or_error("y")?,
        },
        "gcm-h" => {
            let key = aes_key(line)?;
            Outcome {
                got: both_backends(&|b| Some(kat::gcm_h(b, &key).to_vec())),
                expected: Some(line.hex("h")?),
            }
        }
        "gcm-j0" => {
            let (key, iv) = (aes_key(line)?, line.hex("iv")?);
            Outcome {
                got: both_backends(&|b| kat::gcm_j0(b, &key, &iv).map(|j| j.to_vec())),
                expected: line.hex_or_error("j0")?,
            }
        }
        "gcm-ae" | "gcm-tag" => {
            let (key, iv, pt, aad, tag) = (
                aes_key(line)?,
                line.hex("iv")?,
                line.hex("pt")?,
                line.hex("aad")?,
                line.hex("tag")?,
            );
            let t = match line.fields.get("t") {
                Some(_) if line.name == "gcm-ae" => {
                    usize::try_from(line.nat("t")?).map_err(|_| "bad t")?
                }
                _ => 8 * tag.len(),
            };
            let got = both_backends(&|b| kat::gcm_ae(b, &key, t, &iv, &pt, &aad));
            if line.name == "gcm-tag" {
                Outcome {
                    got: got.map(|out| out[pt.len()..].to_vec()),
                    expected: Some(tag),
                }
            } else {
                Outcome {
                    got,
                    expected: line.hex_or_error("ct")?.map(|c| [c, tag].concat()),
                }
            }
        }
        "gcm-ad" => gcm_ad(line, flip)?,
        _ => return Err(format!("unknown function '{}'", line.name)),
    })
}

fn record_nonce(iv: &[u8], seq: u64) -> Vec<u8> {
    let mut nonce = iv.to_vec();
    let pad = iv.len().saturating_sub(8);
    for (i, b) in seq.to_be_bytes().iter().enumerate() {
        if let Some(n) = nonce.get_mut(pad + i) {
            *n ^= b;
        }
    }
    nonce
}

fn suite_alg(suite: &str) -> Result<(&'static str, usize), String> {
    Ok(match suite {
        "TLS_AES_128_GCM_SHA256" => ("aes-128-gcm", 16),
        "TLS_AES_256_GCM_SHA384" => ("aes-256-gcm", 32),
        "TLS_CHACHA20_POLY1305_SHA256" => ("chacha20-poly1305", 32),
        s => return Err(format!("unknown cipher suite '{s}'")),
    })
}

fn record_header(length: usize) -> Vec<u8> {
    let length = u16::try_from(length).unwrap_or(u16::MAX).to_be_bytes();
    vec![23, 3, 3, length[0], length[1]]
}

const MAX_INNER: usize = (1 << 14) + 1;
const MAX_CIPHERTEXT: usize = (1 << 14) + 256;

fn tls(line: &Line<'_>, flip: Option<usize>) -> Result<Outcome, String> {
    let seq = line.nat("seq")?;
    let iv = line.hex("iv")?;
    if line.name == "tls13-nonce" {
        return Ok(same(record_nonce(&iv, seq), line.hex("nonce")?));
    }
    let (alg, _) = suite_alg(line.str("suite")?)?;
    let key = line.hex("key")?;
    Ok(match line.name {
        "tls13-protect" => {
            let mut inner = line.hex("content")?;
            inner.push(u8::try_from(line.nat("type")?).map_err(|_| "bad type")?);
            inner.resize(
                inner.len() + usize::try_from(line.nat("padding")?).map_err(|_| "bad padding")?,
                0,
            );
            let got = if iv.len() != 12 || inner.len() > MAX_INNER {
                None
            } else {
                let header = record_header(inner.len() + 16);
                rfc5116_seal(alg, &key, &record_nonce(&iv, seq), &header, &inner)?
                    .map(|c| [header, c].concat())
            };
            Outcome {
                got,
                expected: line.hex_or_error("record")?,
            }
        }
        "tls13-deprotect" => {
            let mut record = line.hex("record")?;
            if let Some(i) = flip {
                flip_tag_bit(&mut record, 16, i);
            }
            let got = if iv.len() != 12
                || record.len() < 5
                || record.len() - 5 > MAX_CIPHERTEXT
                || record[..5] != record_header(record.len() - 5)[..]
            {
                None
            } else {
                rfc5116_open(
                    alg,
                    &key,
                    &record_nonce(&iv, seq),
                    &record[..5],
                    &record[5..],
                )?
            };
            Outcome {
                got,
                expected: if flip.is_some() {
                    None
                } else {
                    line.hex_or_error("inner")?
                },
            }
        }
        _ => return Err(format!("unknown function '{}'", line.name)),
    })
}

fn evaluate(line: &Line<'_>, flip: Option<usize>) -> Result<Outcome, String> {
    match line.name {
        n if n.starts_with("chacha-aead") || n.starts_with("xchacha-aead") => {
            chacha_aead(line, flip)
        }
        n if n.starts_with("chacha") => chacha(line),
        n if n.starts_with("poly1305") => poly(line),
        n if n.starts_with("xchacha") => xchacha(line),
        n if n.starts_with("aead-") => aead(line, flip),
        n if n.starts_with("aes-") || n == "constant" => aes(line),
        n if n.starts_with("gcm-siv-") => gcm_siv(line, flip),
        n if n.starts_with("gcm-") || n == "ghash" => gcm(line, flip),
        "polyval" => polyval(line),
        n if n.starts_with("tls13-") => tls(line, flip),
        n => Err(format!("unknown function '{n}'")),
    }
}

fn evaluate_line(text: &str, number: usize) -> Result<Vec<(String, Outcome)>, String> {
    let mut words = text.split(' ').filter(|w| !w.is_empty());
    let Some(name) = words.next() else {
        return Ok(Vec::new());
    };
    if name.starts_with('#') {
        return Ok(Vec::new());
    }
    let mut fields = Fields::new();
    for w in words {
        let (k, v) = w
            .split_once('=')
            .ok_or_else(|| format!("bad field '{w}'"))?;
        if v.contains('=') {
            return Err(format!("bad field '{w}'"));
        }
        fields.insert(k.to_owned(), v.to_owned());
    }
    let line = Line { fields, name };
    let outcome = evaluate(&line, None)?;
    let mut out = Vec::new();
    let flips = FLIPPABLE.contains(&name) && outcome.expected.is_some();
    out.push((name.to_owned(), outcome));
    if flips {
        out.push((
            format!("{name}/tag-bit-flip"),
            evaluate(&line, Some(number))?,
        ));
    }
    Ok(out)
}

fn hex(value: Option<&Vec<u8>>) -> String {
    value.map_or_else(
        || "error".to_owned(),
        |b| ct_hex::encode(b, ct_hex::Case::Lower),
    )
}

fn check_file(dir: &str, file: &str) -> FileResult {
    let text = std::fs::read_to_string(format!("{dir}/{file}")).expect("a vector file");
    let mut counts = BTreeMap::<String, (usize, usize)>::new();
    let mut failures = Vec::new();
    let mut vectors = 0;
    for (i, t) in text.split('\n').enumerate() {
        match evaluate_line(t, i + 1) {
            Err(e) => failures.push(format!("{file}:{}: {e}", i + 1)),
            Ok(outcomes) => {
                for (name, o) in outcomes {
                    vectors += 1;
                    let entry = counts.entry(name.clone()).or_default();
                    if o.got == o.expected {
                        entry.0 += 1;
                    } else {
                        entry.1 += 1;
                        failures.push(format!(
                            "{file}:{}: {name} mismatch\n  expected {}\n  got      {}",
                            i + 1,
                            hex(o.expected.as_ref()),
                            hex(o.got.as_ref())
                        ));
                    }
                }
            }
        }
    }
    (file.to_owned(), counts, failures, vectors)
}

fn assert_instructions_detected() {
    #[cfg(target_arch = "aarch64")]
    assert_eq!(
        kat::accelerated(),
        std::arch::is_aarch64_feature_detected!("aes")
            && std::arch::is_aarch64_feature_detected!("pmull"),
        "the vectors run the AES and PMULL instructions where the CPU has them"
    );
    #[cfg(target_arch = "x86_64")]
    assert_eq!(
        kat::accelerated(),
        std::arch::is_x86_feature_detected!("aes")
            && std::arch::is_x86_feature_detected!("pclmulqdq"),
        "the vectors run AES-NI and PCLMULQDQ where the CPU has them"
    );
}

#[test]
fn every_vector_of_the_lean_spec() {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../../lean/vectors");
    let mut files: Vec<String> = std::fs::read_dir(dir)
        .expect("the vector directory")
        .map(|e| {
            e.expect("an entry")
                .file_name()
                .into_string()
                .expect("a UTF-8 name")
        })
        .filter(|n| {
            std::path::Path::new(n)
                .extension()
                .is_some_and(|e| e == "txt")
        })
        .collect();
    files.sort();
    let expected: BTreeMap<&str, usize> = EXPECTED_COUNTS.into_iter().collect();
    assert_eq!(
        files.iter().map(String::as_str).collect::<Vec<_>>(),
        expected.keys().copied().collect::<Vec<_>>(),
        "the vector files are those the Lean runner counts"
    );
    #[cfg(target_family = "wasm")]
    let results: Vec<FileResult> = files.iter().map(|file| check_file(dir, file)).collect();
    #[cfg(not(target_family = "wasm"))]
    let results: Vec<FileResult> = std::thread::scope(|scope| {
        let handles: Vec<_> = files
            .iter()
            .map(|file| scope.spawn(move || check_file(dir, file)))
            .collect();
        handles
            .into_iter()
            .map(|h| h.join().expect("a vector file's thread"))
            .collect()
    });
    let mut totals = BTreeMap::<String, (usize, usize)>::new();
    let mut failures = Vec::new();
    for (file, counts, file_failures, vectors) in results {
        for (name, (p, f)) in counts {
            let entry = totals.entry(name).or_default();
            entry.0 += p;
            entry.1 += f;
        }
        failures.extend(file_failures);
        if vectors != expected[file.as_str()] {
            failures.push(format!(
                "{file}: {vectors} vectors, expected {}",
                expected[file.as_str()]
            ));
        }
        println!("{file}: {vectors} vectors");
    }
    for (name, (p, f)) in &totals {
        println!("{name}: {p} passed, {f} failed");
    }
    println!("accelerated backends: {}", kat::accelerated());
    assert_instructions_detected();
    for f in failures.iter().take(40) {
        eprintln!("{f}");
    }
    assert!(failures.is_empty(), "{} vectors failed", failures.len());
}
