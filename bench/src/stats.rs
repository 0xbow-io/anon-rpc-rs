//! Summaries of a JSONL file, grouped by the fields named.

use serde_json::Value;
use std::collections::BTreeMap;

pub fn quantile(sorted: &[f64], q: f64) -> f64 {
    if sorted.is_empty() {
        return f64::NAN;
    }
    let at = ((sorted.len() - 1) as f64 * q).round() as usize;
    sorted[at]
}

pub fn summarize(lines: &str, by: &[&str]) -> String {
    let mut groups: BTreeMap<String, Vec<Value>> = BTreeMap::new();
    for line in lines.lines() {
        let Ok(value) = serde_json::from_str::<Value>(line) else {
            continue;
        };
        let key = by
            .iter()
            .map(|field| match &value[*field] {
                Value::String(text) => text.clone(),
                other => other.to_string(),
            })
            .collect::<Vec<_>>()
            .join(" ");
        groups.entry(key).or_default().push(value);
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
        let broken = rows.iter().filter(|r| !r["error"].is_null()).count();
        let ran: Vec<&Value> = rows.iter().filter(|r| r["error"].is_null()).collect();
        let mut times: Vec<f64> = ran
            .iter()
            .filter(|r| r["filled"].as_bool() == Some(true))
            .filter_map(|r| r["fill_s"].as_f64())
            .collect();
        times.sort_by(f64::total_cmp);
        let busy: Vec<f64> = ran.iter().filter_map(|r| r["busy"].as_f64()).collect();
        let mean_busy = busy.iter().sum::<f64>() / busy.len().max(1) as f64;
        out.push_str(&format!(
            "{:<40} {:>6} {:>7.1} {:>7.1} {:>7.1} {:>7.1} {:>7.1} {:>7.1} {:>6.1} {:>6}\n",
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
        ));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn groups_and_counts() {
        let lines = concat!(
            r#"{"level":1,"filled":true,"fill_s":2.0,"busy":3.0,"error":null}"#,
            "\n",
            r#"{"level":1,"filled":true,"fill_s":4.0,"busy":5.0,"error":null}"#,
            "\n",
            r#"{"level":1,"filled":false,"fill_s":9.0,"error":null}"#,
            "\n",
            r#"{"level":1,"filled":false,"error":"no browser"}"#,
            "\n",
            "not json\n",
        );
        let out = summarize(lines, &["level"]);
        let row = out.lines().nth(1).unwrap();
        assert!(row.contains("2/3"), "{row}");
        assert!(row.trim_end().ends_with('1'), "{row}");
    }
}
