//! Do two tabs of one profile share Tor guards and keep APYs? The second tab must
//! not overwrite the guard record that the first one holds.

use super::load_deadline;
use crate::browser::{Browser, Engine, Page};
use crate::env::{Env, Keyed};
use crate::js;
use crate::verdict::{Outcome, Verdict};
use serde_json::{Value, json};
use std::sync::Mutex;
use std::time::{Duration, Instant};

pub struct Plan {
    pub engines: Vec<Engine>,
    pub origin: String,
    /// How long the second tab runs after it fills, so a late write would show.
    pub hold: Duration,
}

fn wait_for(page: &Page, expression: &str, deadline: Duration) -> Result<bool, String> {
    let began = Instant::now();
    let mut errors = 0;
    while began.elapsed() < deadline {
        match page.eval(expression) {
            Ok(value) if value == true => return Ok(true),
            Ok(_) => errors = 0,
            Err(error) => {
                errors += 1;
                if errors > 20 {
                    return Err(error);
                }
            }
        }
        std::thread::sleep(Duration::from_millis(500));
    }
    Ok(false)
}

/// Tab A's snapshot once its guard record is there and has stopped changing. A lone
/// tab writes the record as its first circuits settle, so an earlier snapshot would
/// read tab A's write as tab B's.
fn settled(page: &Page, limit: Duration) -> Result<Value, String> {
    let began = Instant::now();
    let mut last = page.eval(js::STORAGE_SNAPSHOT)?;
    loop {
        std::thread::sleep(Duration::from_secs(10));
        let now = page.eval(js::STORAGE_SNAPSHOT)?;
        let present = now["guards"].as_object().is_some_and(|g| !g.is_empty());
        if (present && now["guards"] == last["guards"]) || began.elapsed() > limit {
            return Ok(now);
        }
        last = now;
    }
}

/// The verdict from the snapshots after each tab filled and after the hold.
pub fn verdict(
    a_full: bool,
    b_full: bool,
    a_still: bool,
    after_a: &Value,
    after_b: &Value,
) -> (Verdict, String) {
    let guards_a = after_a["guards"].as_object();
    let guards_b = after_b["guards"].as_object();
    let (Some(guards_a), Some(guards_b)) = (guards_a, guards_b) else {
        return (Verdict::BenchBroken, "no storage snapshot".into());
    };
    if !a_full {
        return (Verdict::Fail, "tab A never filled".into());
    }
    if guards_a.is_empty() {
        return (
            Verdict::BenchBroken,
            "tab A filled but stored no guard record".into(),
        );
    }
    let changed: Vec<&String> = guards_a
        .keys()
        .filter(|key| guards_a.get(*key) != guards_b.get(*key))
        .collect();
    let locks = after_b["held"].as_array().map_or(0, Vec::len);
    let reason = format!(
        "A filled {a_full}, B filled {b_full}, A still shows APYs {a_still}, {} guard records, changed {}, locks held {locks}",
        guards_a.len(),
        changed.len()
    );
    if !changed.is_empty() || !b_full || !a_still {
        return (Verdict::Fail, reason);
    }
    (Verdict::Pass, reason)
}

fn one(env: &Env, plan: &Plan, engine: Engine) -> Result<(Verdict, String, Value), String> {
    let browser = Browser::launch(engine)?;
    let result = (|| {
        let deadline = load_deadline("tor-js");
        let url = format!("{}{}", plan.origin, env.config.explore_path);
        let a = browser.new_page(&env.config.preload("tor-js"), false)?;
        a.navigate(&url)?;
        let a_full = wait_for(&a, &env.config.full, deadline)?;
        if !a_full && super::load::gateway_failed(&a.console()) {
            return Err("the gateway didn't connect".to_owned());
        }
        let after_a = settled(&a, Duration::from_secs(90))?;
        let b = a.sibling()?;
        b.navigate(&url)?;
        let b_full = wait_for(&b, &env.config.full, deadline)?;
        std::thread::sleep(plan.hold);
        let after_b = b.eval(js::STORAGE_SNAPSHOT)?;
        let a_still = a.eval(&env.config.filled)? == true;
        let (verdict, reason) = verdict(a_full, b_full, a_still, &after_a, &after_b);
        Ok((
            verdict,
            reason,
            json!({ "after_a": after_a, "after_b": after_b }),
        ))
    })();
    browser.close();
    result
}

pub fn run(env: &Env, plan: &Plan) -> Vec<Outcome> {
    let outcomes = Mutex::new(Vec::new());
    let tasks: Vec<Keyed<'_>> = plan
        .engines
        .iter()
        .map(|&engine| {
            let outcomes = &outcomes;
            Keyed { key: "tor-js".to_owned(), run: Box::new(move || {
                let began = Instant::now();
                let (verdict, reason, detail) = match one(env, plan, engine) {
                    Ok(result) => result,
                    Err(error) => (Verdict::BenchBroken, error, Value::Null),
                };
                env.record("two-tab", &json!({ "at": crate::env::unix_now(), "engine": engine.name(), "verdict": verdict.name(), "reason": reason, "detail": detail }));
                outcomes.lock().unwrap().push(Outcome {
                    lane: "two-tab".into(),
                    cell: engine.name().into(),
                    verdict,
                    reason,
                    wall_s: began.elapsed().as_secs_f64(),
                });
            }) }
        })
        .collect();
    env.slots.run(&super::provider_cap, tasks);
    outcomes.into_inner().unwrap()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn snapshot(hash: &str) -> Value {
        json!({ "guards": { "0x700d|state:guards": hash }, "held": ["anon-rpc-storage:0x700d"], "pending": [] })
    }

    #[test]
    fn an_overwritten_guard_record_fails() {
        let (verdict, _) = verdict(
            true,
            true,
            true,
            &snapshot("10396:5a1b"),
            &snapshot("10396:ffff"),
        );
        assert_eq!(verdict, Verdict::Fail);
    }

    #[test]
    fn unchanged_guards_pass() {
        let (verdict, _) = verdict(
            true,
            true,
            true,
            &snapshot("10396:5a1b"),
            &snapshot("10396:5a1b"),
        );
        assert_eq!(verdict, Verdict::Pass);
    }

    #[test]
    fn no_guard_record_says_nothing() {
        let empty = json!({ "guards": {}, "held": [] });
        assert_eq!(
            verdict(true, true, true, &empty, &empty).0,
            Verdict::BenchBroken
        );
    }

    #[test]
    fn losing_apys_in_the_first_tab_fails() {
        assert_eq!(
            verdict(true, true, false, &snapshot("a"), &snapshot("a")).0,
            Verdict::Fail
        );
    }
}
