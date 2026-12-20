use super::load_deadline;
use crate::browser::{Browser, Engine, Ice, Page};
use crate::env::{Env, Keyed, gathered};
use crate::js;
use crate::verdict::{Outcome, Verdict};
use serde_json::{Value, json};
use std::time::{Duration, Instant};

pub struct Plan {
    pub engines: Vec<Engine>,
    pub origin: String,
    pub hold: Duration,
}

const EVAL_ERRORS_MAX: u32 = 20;
const EVAL_POLL: Duration = Duration::from_millis(500);
const SETTLE_POLL: Duration = Duration::from_secs(10);
const SETTLE_LIMIT: Duration = Duration::from_secs(90);

fn wait_for(page: &Page, expression: &str, deadline: Duration) -> Result<bool, String> {
    let began = Instant::now();
    let mut errors = 0;
    // Bound: ends once `deadline` passes, or after EVAL_ERRORS_MAX errors in a row.
    while began.elapsed() < deadline {
        match page.eval(expression) {
            Ok(value) if value == true => return Ok(true),
            Ok(_) => errors = 0,
            Err(error) => {
                errors += 1;
                if errors > EVAL_ERRORS_MAX {
                    return Err(error);
                }
            }
        }
        std::thread::sleep(EVAL_POLL);
    }
    Ok(false)
}

fn settled(page: &Page, limit: Duration) -> Result<Value, String> {
    let began = Instant::now();
    let mut last = page.eval(js::STORAGE_SNAPSHOT)?;
    // Bound: returns once the guard record stops changing, or once `limit` passes.
    loop {
        std::thread::sleep(SETTLE_POLL);
        let now = page.eval(js::STORAGE_SNAPSHOT)?;
        let guards = now.get("guards");
        let present = guards
            .and_then(Value::as_object)
            .is_some_and(|g| !g.is_empty());
        if (present && guards == last.get("guards")) || began.elapsed() > limit {
            return Ok(now);
        }
        last = now;
    }
}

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
    let browser = Browser::launch(engine, Ice::Host)?;
    let result = (|| {
        let deadline = load_deadline("tor-js");
        let url = format!("{}{}", plan.origin, env.config.explore_path);
        let a = browser.new_page(&env.config.preload("tor-js"), false)?;
        a.navigate(&url)?;
        let a_full = wait_for(&a, &env.config.full, deadline)?;
        if !a_full && super::load::gateway_failed(&a.console()) {
            return Err("the gateway didn't connect".to_owned());
        }
        let after_a = settled(&a, SETTLE_LIMIT)?;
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
    gathered(|outcomes| {
        let tasks: Vec<Keyed<'_>> = plan
            .engines
            .iter()
            .map(|&engine| {
                Keyed { key: "tor-js".to_owned(), run: Box::new(move || {
                    let began = Instant::now();
                    let (verdict, reason, detail) = match one(env, plan, engine) {
                        Ok(result) => result,
                        Err(error) => (Verdict::BenchBroken, error, Value::Null),
                    };
                    env.record("two-tab", &json!({ "at": crate::env::unix_now(), "engine": engine.name(), "verdict": verdict.name(), "reason": reason, "detail": detail }));
                    let _ = outcomes.send(Outcome {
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
    })
}

#[cfg(test)]
mod tests {
    use serde_json::Value;

    use super::verdict;

    #[test]
    fn guards_survive_a_second_tab() {
        let vectors: Value =
            serde_json::from_str(include_str!("../../vectors/two_tab.json")).unwrap();
        let cases = vectors["verdict"].as_array().unwrap();
        assert!(!cases.is_empty(), "two_tab.json has no verdict cases");
        for case in cases {
            let flag = |key: &str| case[key] == true;
            let (a_full, b_full, a_still) = (flag("a_full"), flag("b_full"), flag("a_still"));
            let got = verdict(a_full, b_full, a_still, &case["after_a"], &case["after_b"]).0;
            assert_eq!(
                got.name(),
                case["verdict"].as_str().unwrap(),
                "{}",
                case["name"]
            );
        }
    }
}
