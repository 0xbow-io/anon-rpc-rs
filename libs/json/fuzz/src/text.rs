use std::fmt::Write as _;

pub const MAX_INPUT_BYTES: usize = 96;

const DEPTHS: [usize; 4] = [1, 126, 127, 140];

const SCALARS: [&str; 40] = [
    "null",
    "true",
    "false",
    "0",
    "-0",
    "1",
    "-1",
    "10",
    "0.5",
    "-0.0",
    "1e5",
    "1E-7",
    "2.50e+2",
    "18446744073709551615",
    "18446744073709551616",
    "-9223372036854775808",
    "-9223372036854775809",
    "340282366920938463463374607431768211455",
    "1e308",
    "1e309",
    "1e-400",
    "123456789012345678901234567890.5e-20",
    "0.1",
    "3.4028235e38",
    "\"\"",
    "\"a\"",
    "\"key\"",
    "\"a plain string longer than a word\"",
    "\"\\n\\t\\r\\b\\f\\/\\\\\\\"\"",
    "\"\\u00e9\"",
    "\"\\ud83e\\udd80 tail\"",
    "\"é🦀\"",
    "\"0x00ff\"",
    "\"12\"",
    "[]",
    "{}",
    "[ ]",
    "{ }",
    "9007199254740993",
    "4e-324",
];

const MISTAKES: [&str; 32] = [
    "01",
    "-",
    "1.",
    "1.e1",
    "1e",
    "1e+",
    ".5",
    "+1",
    "nul",
    "nulL",
    "tru",
    "truth",
    "fals3",
    "\"",
    "\"a",
    "\"\\",
    "\"\\x\"",
    "\"\\u12\"",
    "\"\\u12g4\"",
    "\"\\ud800\"",
    "\"\\ud800\\n\"",
    "\"\\ud800\\u0041\"",
    "\"\\udc00\"",
    "\"\u{1}\"",
    "\"tab\tin\"",
    "1e99999999999",
    "0e99999999999",
    "1e-99999999999",
    "\u{7f}",
    "é",
    "NaN",
    "'a'",
];

const BLANKS: [&str; 6] = ["", "", "", " ", "\n", "\t \r\n"];

struct Bytes<'a>(&'a [u8]);

impl Bytes<'_> {
    fn next(&mut self) -> Option<usize> {
        let (&first, rest) = self.0.split_first()?;
        self.0 = rest;
        Some(usize::from(first))
    }
}

pub fn generate(data: &[u8], kind: u8) -> String {
    let data = data.get(..MAX_INPUT_BYTES).unwrap_or(data);
    if kind & 8 != 0 && kind & 16 != 0 {
        return String::from_utf8_lossy(data).into_owned();
    }
    let mut input = Bytes(data);
    let body = tokens(&mut input, kind & 32 != 0);
    match input.next() {
        Some(depth) if depth % 8 == 0 => {
            let depth = DEPTHS[depth / 8 % DEPTHS.len()];
            let (open, close) = [("[", "]"), ("{\"k\":", "}")][usize::from(kind >> 6) % 2];
            format!("{}{body}{}", open.repeat(depth), close.repeat(depth))
        }
        _ => body,
    }
}

struct Open {
    object: bool,
    first: bool,
}

const MAX_OPEN: usize = 12;

const MAX_DIGIT_PAIRS: usize = 14;

fn number(input: &mut Bytes<'_>, form: usize, text: &mut String) {
    if form & 1 != 0 {
        text.push('-');
    }
    text.push('9');
    let pairs = input.next().unwrap_or(0) % MAX_DIGIT_PAIRS;
    for pair in 0..pairs {
        if form & 2 != 0 && pair == pairs / 2 {
            text.push('.');
        }
        let digits = input.next().unwrap_or(0) % 100;
        write!(text, "{digits:02}").expect("a string writes");
    }
    if form & 4 != 0 {
        let exponent = input.next().unwrap_or(0);
        write!(text, "e{}", exponent.cast_signed() - 128).expect("a string writes");
    }
}

fn tokens(input: &mut Bytes<'_>, mistakes: bool) -> String {
    let mut text = String::new();
    let mut open: Vec<Open> = Vec::new();
    while let Some(byte) = input.next() {
        text.push_str(BLANKS[byte / 43 % BLANKS.len()]);
        if let Some(container) = open.last_mut() {
            if byte % 5 == 0 {
                text.push(if container.object { '}' } else { ']' });
                open.pop();
                if open.is_empty() {
                    return text;
                }
                continue;
            }
            if !std::mem::take(&mut container.first) {
                text.push(',');
            }
            if container.object {
                let name = input.next().unwrap_or(0);
                text.push_str(["\"a\"", "\"b\"", "\"\\u0061\"", "\"\"", "\"k\""][name % 5]);
                text.push_str(BLANKS[name / 5 % BLANKS.len()]);
                text.push(':');
            }
        }
        let choice = input.next().unwrap_or(0);
        if choice % 4 == 3 && open.len() < MAX_OPEN {
            let object = choice & 4 == 0;
            text.push(if object { '{' } else { '[' });
            open.push(Open {
                object,
                first: true,
            });
            continue;
        }
        if mistakes && choice.is_multiple_of(16) {
            text.push_str(MISTAKES[choice / 16 % 16 + byte % 2 * 16]);
        } else if choice % 16 == 2 {
            number(input, choice / 16, &mut text);
        } else {
            text.push_str(SCALARS[(choice / 4 + byte) % SCALARS.len()]);
        }
        if open.is_empty() {
            return text;
        }
    }
    if !mistakes {
        for container in open.iter().rev() {
            text.push(if container.object { '}' } else { ']' });
        }
    }
    text
}
