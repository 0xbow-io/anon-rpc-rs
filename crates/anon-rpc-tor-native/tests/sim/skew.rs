use std::cell::Cell;
use std::rc::Rc;
use std::sync::Arc;

use anon_rpc_tor_sim::world::NOW_S;

use crate::disk::Files;
use crate::run::{ECHO_PORT, FIRST_HOLDER, start};
use crate::upload::{Links, booted, drive, plain};

pub const SKEW_SEEDS: &[u64] = &[0, 1];
const AHEAD_S: u64 = 3 * 24 * 3_600;
const LINK_CERT_LIFETIME_S: u64 = 2 * 24 * 3_600;
const SKEW_REPORT_MS_MAX: u64 = 10_000;
const CLOCK_SKEW: &str = "ClockSkew";

fn stored(seed: u64, armed: Option<&'static str>) -> Result<Files, String> {
    let (mut started, tor, _) = booted(seed, armed);
    let links = Rc::new(Cell::new(Links::Flowing));
    drive(&mut started, &links, async move {
        let booted = tor.bootstrap().await;
        tor.close().await;
        booted.map_err(|failure| format!("the first boot: {failure}"))
    })??;
    let mut files = started.disk.files();
    files.crashed = false;
    Ok(files)
}

pub fn skewed_restart_check(seed: u64, armed: Option<&'static str>) -> Result<(), String> {
    let files = stored(seed, armed)?;
    let mut started = start(seed, &plain(seed), files, armed);
    started.world.set_unix_time_s(NOW_S + AHEAD_S);
    for relay in &mut started.relays.net.relays {
        relay.identity.certs_expire_s = NOW_S + LINK_CERT_LIFETIME_S;
    }
    started.tor = started.launch(seed, FIRST_HOLDER + 1);
    let tor = started.tor.clone();
    let net = Arc::clone(&started.net);
    let links = Rc::new(Cell::new(Links::Flowing));
    drive(&mut started, &links, async move {
        let sent_ms = net.now_ms();
        let opened = tor.connect("skew.sim", ECHO_PORT).await;
        let took_ms = net.now_ms() - sent_ms;
        tor.close().await;
        match opened {
            Ok(_) => Err(String::from("an open went through on a clock 3 days fast")),
            Err(failure) if failure.tor_kind() != Some(CLOCK_SKEW) => {
                Err(format!("the open failed with {failure}, not {CLOCK_SKEW}"))
            }
            Err(_) if took_ms > SKEW_REPORT_MS_MAX => Err(format!(
                "the open reported the skew after {took_ms} ms, past {SKEW_REPORT_MS_MAX}"
            )),
            Err(_) => Ok(()),
        }
    })?
    .map_err(|error| format!("skewed restart seed {seed}: {error}"))
}
