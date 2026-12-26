use super::Outcome;
use super::addon::{End, THROWN};
use super::data::{Data, Settled};
use super::host::{
    BOOLEAN_EXPECTED, Fault, Host, INVALID_ARG, Js, NUMBER_EXPECTED, OBJECT_EXPECTED, OK,
    PENDING_EXCEPTION, STRING_EXPECTED,
};
use crate::counts::Counts;
use crate::input::Input;

const TEXT: usize = 0;
const BYTES: usize = 1;
const NUMBERS: usize = 2;
const OBJECT: usize = 3;
pub const HOLD: usize = 4;
const HELD: usize = 5;
const OTHER: usize = 6;
const THROWS: usize = 7;
pub const LATER: usize = 9;

#[derive(Clone, Debug)]
pub enum Argument {
    Plain(Data),
    Held(usize),
}

#[derive(Clone, Debug)]
pub enum Expect {
    Exactly(Outcome),
    Code(&'static str),
    NoValue,
}

impl Expect {
    pub fn admits(&self, outcome: &Outcome) -> bool {
        match (self, outcome) {
            (Self::Exactly(expected), _) => expected == outcome,
            (Self::Code(code), Outcome::Threw(Data::Error(thrown, _))) => code == thrown,
            (Self::Code(_), _) => false,
            (Self::NoValue, _) => !matches!(outcome, Outcome::Value(_)),
        }
    }

    pub fn is_value(&self) -> bool {
        matches!(self, Self::Exactly(Outcome::Value(_)))
    }

    pub fn is_thrown(&self) -> bool {
        matches!(self, Self::Exactly(Outcome::Threw(_)) | Self::Code(_))
    }
}

const CHARACTERS: [char; 8] = ['a', '0', '"', '\0', 'é', '\u{ffff}', '🦀', '\\'];
const MAX_LENGTH: usize = 12;

fn text(input: &mut Input<'_>) -> String {
    let length = input.below(MAX_LENGTH);
    (0..length)
        .map(|_| CHARACTERS[input.below(CHARACTERS.len())])
        .collect()
}

fn bytes(input: &mut Input<'_>) -> Vec<u8> {
    let length = input.below(MAX_LENGTH);
    (0..length).map(|_| input.byte()).collect()
}

fn number(input: &mut Input<'_>) -> Data {
    let low = i64::from(input.word());
    Data::Number(if input.below(4) == 0 { -low } else { low })
}

fn any(input: &mut Input<'_>) -> Data {
    match input.below(8) {
        0 => Data::Undefined,
        1 => Data::Null,
        2 => Data::Bool(input.below(2) == 0),
        3 => number(input),
        4 => Data::Text(text(input)),
        5 => Data::Bytes(bytes(input)),
        6 => Data::Words(bytes(input)),
        _ => Data::Object(vec![("x".to_owned(), number(input))]),
    }
}

pub fn arguments(method: usize, held: &[(usize, u32)], input: &mut Input<'_>) -> Vec<Argument> {
    if input.below(6) == 0 {
        let count = input.below(5);
        return (0..count).map(|_| Argument::Plain(any(input))).collect();
    }
    let plain = match method {
        TEXT => vec![Data::Text(text(input))],
        BYTES => vec![Data::Bytes(bytes(input))],
        NUMBERS => {
            let flag = Data::Bool(input.below(2) == 0);
            vec![number(input), number(input), flag, any_number(input)]
        }
        OBJECT => vec![Data::Object(vec![
            ("x".to_owned(), number(input)),
            ("name".to_owned(), Data::Text(text(input))),
            ("flag".to_owned(), Data::Bool(input.below(2) == 0)),
        ])],
        HOLD => vec![number(input)],
        HELD | OTHER if !held.is_empty() => {
            return vec![Argument::Held(held[input.below(held.len())].0)];
        }
        _ => Vec::new(),
    };
    plain.into_iter().map(Argument::Plain).collect()
}

fn any_number(input: &mut Input<'_>) -> Data {
    match input.below(3) {
        0 => Data::Undefined,
        1 => Data::Null,
        _ => number(input),
    }
}

pub fn place(host: &mut Host, arguments: &[Argument]) -> Vec<usize> {
    arguments
        .iter()
        .map(|argument| match argument {
            Argument::Plain(data) => host.add(Js::Plain(data.clone())),
            Argument::Held(at) => *at,
        })
        .collect()
}

type Ideal = Result<Data, i32>;

fn plain(arguments: &[Argument], at: usize) -> Data {
    match arguments.get(at) {
        Some(Argument::Plain(data)) => data.clone(),
        Some(Argument::Held(_)) => Data::External,
        None => Data::Undefined,
    }
}

fn low(value: i64) -> u32 {
    let [a, b, c, d, ..] = value.to_le_bytes();
    u32::from_le_bytes([a, b, c, d])
}

pub fn number_at(arguments: &[Argument], at: usize) -> u32 {
    match plain(arguments, at) {
        Data::Number(value) => low(value),
        _ => 0,
    }
}

fn numbers(arguments: &[Argument]) -> Ideal {
    let Data::Number(a) = plain(arguments, 0) else {
        return Err(NUMBER_EXPECTED);
    };
    let Data::Number(b) = plain(arguments, 1) else {
        return Err(NUMBER_EXPECTED);
    };
    let Data::Bool(flag) = plain(arguments, 2) else {
        return Err(BOOLEAN_EXPECTED);
    };
    let skipped = match plain(arguments, 3) {
        Data::Undefined | Data::Null => 5,
        Data::Number(value) => low(value),
        _ => return Err(NUMBER_EXPECTED),
    };
    let mixed = low(a) ^ u32::from(b < 0) ^ (u32::from(flag) * 2);
    Ok(Data::Number(mixed.wrapping_add(skipped).into()))
}

fn object(argument: Data) -> Ideal {
    let Data::Object(properties) = argument else {
        return Err(OBJECT_EXPECTED);
    };
    let get = |name: &str| {
        let found = properties.iter().find(|(known, _)| known == name);
        found.map_or(Data::Undefined, |(_, value)| value.clone())
    };
    let Data::Number(x) = get("x") else {
        return Err(NUMBER_EXPECTED);
    };
    let Data::Text(name) = get("name") else {
        return Err(STRING_EXPECTED);
    };
    let Data::Bool(flag) = get("flag") else {
        return Err(BOOLEAN_EXPECTED);
    };
    Ok(Data::Object(vec![
        (
            "x".to_owned(),
            Data::Number((low(x) ^ u32::from(flag)).into()),
        ),
        ("name".to_owned(), Data::Text(name)),
    ]))
}

pub fn ideal(
    method: usize,
    arguments: &[Argument],
    held: &[(usize, u32)],
    promises: usize,
) -> Ideal {
    match (method, plain(arguments, 0)) {
        (TEXT, Data::Text(text)) => Ok(Data::Text(text)),
        (TEXT, _) => Err(STRING_EXPECTED),
        (BYTES, Data::Bytes(bytes)) => Ok(Data::Bytes(bytes)),
        (NUMBERS, _) => numbers(arguments),
        (OBJECT, first) => object(first),
        (HOLD, Data::Number(_)) => Ok(Data::External),
        (HOLD, _) => Err(NUMBER_EXPECTED),
        (HELD, _) => match arguments.first() {
            Some(Argument::Held(at)) => {
                let known = held.iter().find(|(known, _)| known == at);
                let (_, value) = known.expect("the program names an external it holds");
                Ok(Data::Number((*value).into()))
            }
            _ => Err(INVALID_ARG),
        },
        (OTHER, Data::Text(_)) => Ok(Data::Bool(false)),
        (BYTES | OTHER, _) => Err(INVALID_ARG),
        (LATER, _) => Ok(Data::Promise(promises)),
        _ => Err(9),
    }
}

const THROWING: [&str; 3] = [
    "napi_create_error",
    "napi_throw",
    "napi_get_and_clear_last_exception",
];

pub fn faulted(
    method: usize,
    arguments: &[Argument],
    ideal: &Ideal,
    fault: Option<Fault>,
    hit: Option<&'static str>,
) -> Expect {
    let throws = ideal.is_err();
    let clean = || match ideal {
        Ok(value) => Expect::Exactly(Outcome::Value(value.clone())),
        Err(9) if method == THROWS => Expect::Exactly(Outcome::Threw(Data::Error(
            "GenericFailure".to_owned(),
            THROWN.to_owned(),
        ))),
        Err(status) => Expect::Code(node_api::status_name(*status)),
    };
    let (Some(fault), Some(hit)) = (fault, hit) else {
        return clean();
    };
    match fault {
        _ if fault.fails() && THROWING.contains(&hit) => Expect::NoValue,
        _ if fault.fails() && throws && hit == "napi_create_string_utf8" => Expect::NoValue,
        Fault::Fail(_, PENDING_EXCEPTION) if hit == "napi_is_exception_pending" => clean(),
        _ if fault.fails() && hit == "napi_is_exception_pending" => clean(),
        Fault::Fail(_, 22) if hit == "napi_create_external_buffer" => clean(),
        Fault::Fail(_, PENDING_EXCEPTION) | Fault::FailThrown(_) => {
            Expect::Exactly(Outcome::Threw(Data::Text("the host threw".to_owned())))
        }
        Fault::FailNothingPending(_) => Expect::Exactly(Outcome::Nothing),
        Fault::Fail(_, status) => Expect::Code(node_api::status_name(status)),
        Fault::LongLength | Fault::NoData | Fault::ManyArguments => match fault {
            Fault::NoData if !throws => Expect::Exactly(Outcome::Value(Data::Bytes(Vec::new()))),
            _ => clean(),
        },
        Fault::HugeArray if method == BYTES && !has_bytes(&plain(arguments, 0)) => clean(),
        Fault::HugeLength(_) | Fault::LongWritten | Fault::BadText | Fault::HugeArray => {
            Expect::Code("GenericFailure")
        }
        Fault::UnknownType if method == NUMBERS => match plain(arguments, 3) {
            Data::Number(_) => clean(),
            _ => Expect::Code("NumberExpected"),
        },
        Fault::UnknownType if method == OBJECT => Expect::Code("ObjectExpected"),
        Fault::NullExternal | Fault::UnknownType => Expect::Code("InvalidArg"),
    }
}

fn has_bytes(data: &Data) -> bool {
    matches!(data, Data::Bytes(_))
}

pub fn made(fault: Option<Fault>, hit: Option<&'static str>) -> bool {
    let failed = fault.is_some_and(Fault::fails);
    !(failed && matches!(hit, Some("napi_get_cb_info" | "napi_get_value_uint32")))
}

pub fn settled(end: End) -> Settled {
    let error = |message: &str| Settled {
        resolved: false,
        value: Data::Error("GenericFailure".to_owned(), message.to_owned()),
    };
    match end {
        End::Text => Settled {
            resolved: true,
            value: Data::Text(THROWN.to_owned()),
        },
        End::Throws => error(THROWN),
        End::Panics => error("native bridge call failed"),
        End::Drops => error("the native call ended without settling its promise"),
    }
}

pub fn classify(
    method: usize,
    outcome: &Outcome,
    fault: Option<Fault>,
    hit: Option<&'static str>,
    counts: &mut Counts,
) {
    counts.reach(match outcome {
        Outcome::Value(_) => "value",
        Outcome::Threw(Data::Text(_)) => "pending-exception",
        Outcome::Threw(_) => "exception",
        Outcome::Nothing => "failed-in-throw",
    });
    let value = matches!(outcome, Outcome::Value(_));
    if let (Some(fault), Some(_)) = (fault, hit)
        && !fault.fails()
    {
        counts.reach(if value { "lie-harmless" } else { "lie-refused" });
    }
    match method {
        HELD | OTHER => counts.reach(if value {
            "external-read"
        } else {
            "external-refused"
        }),
        BYTES if value => counts.reach(if hit == Some("napi_create_external_buffer") {
            "buffer-copied"
        } else {
            "buffer-external"
        }),
        LATER if !value && hit != Some("napi_create_promise") => {
            counts.reach("promise-abandoned");
        }
        8 => counts.reach("panic-contained"),
        _ => {}
    }
}

const _: () = assert!(OK == 0 && THROWS == 7);
