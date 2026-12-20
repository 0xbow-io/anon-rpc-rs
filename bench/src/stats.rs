use serde_json::Value;
use std::collections::BTreeMap;
use std::fmt::Write as _;

const F64_EXACT_INTEGER_MAX: u64 = 1 << f64::MANTISSA_DIGITS;

#[expect(
    clippy::cast_precision_loss,
    reason = "the assertion keeps the count within the integers f64 holds exactly"
)]
pub(crate) fn count_f64(count: u64) -> f64 {
    assert!(
        count <= F64_EXACT_INTEGER_MAX,
        "count {count} is past the integers f64 holds exactly"
    );
    count as f64
}

pub(crate) fn len_f64(len: usize) -> f64 {
    count_f64(u64::try_from(len).unwrap_or(u64::MAX))
}

#[expect(
    clippy::cast_possible_truncation,
    clippy::cast_sign_loss,
    reason = "the position is clamped to 0..=last, and last came from a usize"
)]
fn nearest_index(position: f64, last: usize) -> usize {
    position.round().clamp(0.0, len_f64(last)) as usize
}

pub(crate) fn quantile(sorted: &[f64], q: f64) -> f64 {
    let Some(last) = sorted.len().checked_sub(1) else {
        return f64::NAN;
    };
    let at = nearest_index(len_f64(last) * q, last);
    sorted.get(at).copied().unwrap_or(f64::NAN)
}

fn group_key(value: &Value, by: &[&str]) -> String {
    by.iter()
        .map(|name| match value.get(name).unwrap_or(&Value::Null) {
            Value::String(text) => text.clone(),
            other => other.to_string(),
        })
        .collect::<Vec<_>>()
        .join(" ")
}

fn errored(row: &Value) -> bool {
    !row.get("error").is_none_or(Value::is_null)
}

pub(crate) fn summarize(lines: &str, by: &[&str]) -> String {
    let mut groups: BTreeMap<String, Vec<Value>> = BTreeMap::new();
    for line in lines.lines() {
        let Ok(value) = serde_json::from_str::<Value>(line) else {
            continue;
        };
        groups.entry(group_key(&value, by)).or_default().push(value);
    }
    let mut out = format!(
        "{:<40} {:>6} {:>7} {:>7} {:>7} {:>7} {:>7} {:>7} {:>6} {:>6}\n",
        by.join(" "),
        "filled",
        "min",
        "p25",
        "median",
        "p75",
        "p90",
        "max",
        "busy",
        "broken"
    );
    for (key, rows) in groups {
        summary_row(&mut out, &key, &rows);
    }
    out
}

fn summary_row(out: &mut String, key: &str, rows: &[Value]) {
    let broken = rows.iter().filter(|r| errored(r)).count();
    let ran: Vec<&Value> = rows.iter().filter(|r| !errored(r)).collect();
    let mut times: Vec<f64> = ran
        .iter()
        .filter(|r| r.get("filled").and_then(Value::as_bool) == Some(true))
        .filter_map(|r| r.get("fill_s").and_then(Value::as_f64))
        .collect();
    times.sort_by(f64::total_cmp);
    let busy: Vec<f64> = ran
        .iter()
        .filter_map(|r| r.get("busy").and_then(Value::as_f64))
        .collect();
    let mean_busy = busy.iter().sum::<f64>() / len_f64(busy.len().max(1));
    let _ = writeln!(
        out,
        "{:<40} {:>6} {:>7.1} {:>7.1} {:>7.1} {:>7.1} {:>7.1} {:>7.1} {:>6.1} {:>6}",
        key,
        format!("{}/{}", times.len(), ran.len()),
        quantile(&times, 0.0),
        quantile(&times, 0.25),
        quantile(&times, 0.5),
        quantile(&times, 0.75),
        quantile(&times, 0.9),
        quantile(&times, 1.0),
        mean_busy,
        broken,
    );
}

#[cfg(test)]
mod tests {
    use serde_json::Value;

    use super::summarize;

    #[test]
    fn groups_and_counts() {
        let vectors: Value = serde_json::from_str(include_str!("../vectors/stats.json")).unwrap();
        let cases = vectors["summarize"].as_array().unwrap();
        assert!(!cases.is_empty(), "stats.json has no summarize cases");
        for case in cases {
            let by: Vec<&str> = case["by"]
                .as_array()
                .unwrap()
                .iter()
                .map(|field| field.as_str().unwrap())
                .collect();
            let out = summarize(case["lines"].as_str().unwrap(), &by);
            let at = usize::try_from(case["row"].as_u64().unwrap()).unwrap();
            let row = out.lines().nth(at).unwrap();
            let contains = case["row_contains"].as_str().unwrap();
            assert!(row.contains(contains), "{}: {row}", case["name"]);
            let ends_with = case["row_ends_with"].as_str().unwrap();
            assert!(
                row.trim_end().ends_with(ends_with),
                "{}: {row}",
                case["name"]
            );
        }
    }
}
