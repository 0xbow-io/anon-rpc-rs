use crate::Outcome;
use crate::counts::Counts;
use crate::untyped::compare;

macro_rules! types {
    ($text:ident, $counts:ident: $($ty:ty),*) => {
        $(
            let codec = json::from_str::<$ty>($text);
            let serde = serde_json::from_str::<$ty>($text);
            if let (Err(codec), Err(serde)) = (&codec, &serde) {
                crate::api::error($text, codec, serde);
            }
            let codec = Outcome::of(codec, |value| json::encode_string(value));
            let serde = Outcome::of(serde, |value| {
                serde_json::to_string(value).expect("serde writes what it read")
            });
            compare(stringify!($ty), $text, &codec, &serde);
            as_value::<$ty>($text);
            $counts.reach(match codec {
                Outcome::Read(_) => "typed-read",
                Outcome::Refused(_) => "typed-refused",
            });
        )*
    };
}

pub fn check(text: &str, counts: &mut Counts) {
    types!(text, counts: u8, u64, i32, i64, f32, f64, bool, char, (), String);
    types!(text, counts: Option<String>, Vec<u64>, Vec<Option<f64>>, Vec<String>, [i64; 2]);
    types!(text, counts: (u64, String), (bool, Option<u8>));
    let codec = Outcome::of(json::from_str::<u128>(text), ToString::to_string);
    let serde = Outcome::of(serde_json::from_str::<u128>(text), ToString::to_string);
    compare("u128", text, &codec, &serde);
    let wide = matches!(&codec, Outcome::Read(digits) if digits.len() > 20);
    if wide {
        counts.reach("wide-integer");
    }
    let codec = Outcome::of(json::from_str::<i128>(text), ToString::to_string);
    let serde = Outcome::of(serde_json::from_str::<i128>(text), ToString::to_string);
    compare("i128", text, &codec, &serde);
}

fn as_value<T: json::Decode + json::Encode>(text: &str) {
    let direct = Outcome::of(json::from_str_as_value::<T>(text), |value| {
        json::encode_string(value)
    });
    let walked = json::from_str::<json::Value>(text).and_then(json::from_value::<T>);
    let walked = Outcome::of(walked, |value| json::encode_string(value));
    compare("a text read as its value", text, &direct, &walked);
}
