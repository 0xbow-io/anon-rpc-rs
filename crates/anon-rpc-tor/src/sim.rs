#![expect(
    clippy::disallowed_types,
    reason = "the canary switch the simulator flips is the client's one shared state, built only with `sim`"
)]

use core::sync::atomic::{AtomicUsize, Ordering};

use crate::kind::Kind;

pub const TARGET_VECTORS: &str = include_str!("../tests/vectors/targets.txt");

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Refused {
    pub host: &'static str,
    pub port: u16,
    pub kind: Kind,
}

pub fn refused_targets() -> impl Iterator<Item = Refused> {
    TARGET_VECTORS.lines().filter_map(|line| {
        let mut fields = line.strip_prefix("target ")?.splitn(3, ' ');
        let (name, port, host) = (fields.next()?, fields.next()?, fields.next()?);
        let kind = *Kind::ALL.iter().find(|kind| kind.name() == name)?;
        Some(Refused {
            host,
            port: port.parse().ok()?,
            kind,
        })
    })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Addressed {
    pub host: &'static str,
    pub port: u16,
    pub addrport: &'static str,
}

pub fn addressed_targets() -> impl Iterator<Item = Addressed> {
    TARGET_VECTORS.lines().filter_map(|line| {
        let (addrport, host) = line.strip_prefix("begin ")?.split_once(' ')?;
        let (_, port) = addrport.rsplit_once(':')?;
        Some(Addressed {
            host,
            port: port.parse().ok()?,
            addrport,
        })
    })
}

pub struct Canary {
    pub name: &'static str,
    pub sentence: &'static str,
}

pub const CANARIES: &[Canary] = &[
    Canary {
        name: "circuit-skip-extensions",
        sentence: "An ntor v3 reply whose extensions don't parse still opens the hop.",
    },
    Canary {
        name: "ntor-skip-auth",
        sentence: "An ntor reply is accepted whatever its AUTH says.",
    },
    Canary {
        name: "ntor3-skip-auth",
        sentence: "An ntor v3 reply is accepted whatever its AUTH says.",
    },
    Canary {
        name: "fast-skip-check",
        sentence: "A CREATED_FAST reply is accepted whatever its KH says.",
    },
    Canary {
        name: "crypt-last-hop-wins",
        sentence: "A relay cell no hop recognizes is read as the last hop's.",
    },
    Canary {
        name: "cgo-tampered-cell-accepted",
        sentence: "A CGO hop accepts a relay cell whose tag doesn't match its nonce.",
    },
    Canary {
        name: "cgo-state-skips-update",
        sentence: "A CGO hop keeps its keys and nonce after it recognizes a cell.",
    },
    Canary {
        name: "client-never-requests-cgo",
        sentence: "The client asks a relay that offers CGO for tor1 relay crypto.",
    },
    Canary {
        name: "client-onion-keeps-fixed-window",
        sentence: "An onion circuit keeps the fixed window at a last hop that runs congestion control.",
    },
    Canary {
        name: "channel-skip-tls",
        sentence: "The channel trusts the TLS certificate the CERTS cell does not certify.",
    },
    Canary {
        name: "channel-skip-expiry",
        sentence: "The channel accepts expired certificates.",
    },
    Canary {
        name: "channel-skip-identity",
        sentence: "The channel opens to a relay other than the one it targeted.",
    },
    Canary {
        name: "stream-data-before-connected",
        sentence: "A stream takes DATA before its CONNECTED.",
    },
    Canary {
        name: "client-exit-refusal-unnamed",
        sentence: "An exit's END with reason EXITPOLICY reads as a generic stream error.",
    },
    Canary {
        name: "stream-unknown-ignored",
        sentence: "A message for a stream the client never opened is dropped instead of closing the circuit.",
    },
    Canary {
        name: "client-isolation-ignored",
        sentence: "A circuit carries streams whose isolation keys differ.",
    },
    Canary {
        name: "client-skip-lifetime",
        sentence: "The client accepts a consensus outside its lifetime.",
    },
    Canary {
        name: "client-skip-signatures",
        sentence: "The client accepts a consensus too few authorities signed.",
    },
    Canary {
        name: "client-ignore-protocols",
        sentence: "The client runs on although the consensus requires protocols it lacks.",
    },
    Canary {
        name: "client-corrupt-state-ignored",
        sentence: "The client starts from empty guard state when the stored state does not decode.",
    },
    Canary {
        name: "client-dir-uses-fallback",
        sentence: "A client that knows directory guards still fetches from fallbacks.",
    },
    Canary {
        name: "client-never-refreshes",
        sentence: "A client keeps its consensus past the time to fetch the next one.",
    },
    Canary {
        name: "client-fetch-never-expires",
        sentence: "A directory request that never answers is waited on forever.",
    },
    Canary {
        name: "client-skip-md-digest",
        sentence: "A microdescriptor is taken for a relay whatever its digest.",
    },
    Canary {
        name: "client-circuit-never-times-out",
        sentence: "A circuit that stops building is never closed.",
    },
    Canary {
        name: "client-cbt-hop-time",
        sentence: "The build-time estimate learns one hop's time, not the build's.",
    },
    Canary {
        name: "client-late-circuit-dropped",
        sentence: "A circuit past its build timeout is closed, not kept until abandoned.",
    },
    Canary {
        name: "client-keeps-spent-circuits",
        sentence: "A circuit too old to take a stream stays open once its last one ends.",
    },
    Canary {
        name: "client-full-table-refuses-opens",
        sentence: "A full circuit table fails an open for a new key instead of closing its oldest idle circuit.",
    },
    Canary {
        name: "client-boot-blocks-at-once",
        sentence: "A bootstrap that runs out of directory caches blocks instead of starting again.",
    },
    Canary {
        name: "client-boot-restarts-without-wait",
        sentence: "A bootstrap that runs out of directory caches starts again at once.",
    },
    Canary {
        name: "client-boot-wait-uncapped",
        sentence: "A bootstrap's wait to start again grows past its 60-second cap.",
    },
    Canary {
        name: "client-skew-blocks-on-one-relay",
        sentence: "One relay whose certificates expired and whose NETINFO claims our clock is fast stops a bootstrap whose other relays work.",
    },
    Canary {
        name: "client-slow-clock-waits-for-certs",
        sentence: "A bootstrap on a clock days slow drops the authority certificates as not yet valid and waits, not stopping with ClockSkew.",
    },
    Canary {
        name: "client-wait-keeps-fetches",
        sentence: "A bootstrap that waits to start again leaves its directory fetches running.",
    },
    Canary {
        name: "client-open-cuts-boot-wait",
        sentence: "An open made while the bootstrap waits starts it again at once.",
    },
    Canary {
        name: "client-held-open-forgets-boot-failure",
        sentence: "An open held while the bootstrap waits on a failure keeps no record of it, so its deadline reports a timeout instead.",
    },
    Canary {
        name: "client-held-open-outlives-wait",
        sentence: "An open made while the bootstrap waits has no deadline of its own.",
    },
    Canary {
        name: "client-keeps-boot-reason",
        sentence: "The client still gives its bootstrap's wait reason after the directory is usable.",
    },
    Canary {
        name: "client-wait-status-silent",
        sentence: "The bootstrap status during a wait does not say that it waits or why.",
    },
    Canary {
        name: "client-refresh-hides-directory",
        sentence: "The bootstrap status during a refresh gives the next directory's progress as if none were in use.",
    },
    Canary {
        name: "client-stale-retry-kept",
        sentence: "A stream keeps a passed retry time after a send stops for another reason.",
    },
    Canary {
        name: "client-unsent-begin-drops-open",
        sentence: "An open whose BEGIN cannot be sent is dropped without an answer.",
    },
    Canary {
        name: "client-relaunch-without-wait",
        sentence: "An open relaunches at once after its circuit is destroyed.",
    },
    Canary {
        name: "client-guard-gap-from-request",
        sentence: "The guard write gap runs from the last write asked for, not the last one sent.",
    },
    Canary {
        name: "client-guards-wait-a-minute",
        sentence: "A guard change after bootstrap waits a minute to reach the disk.",
    },
    Canary {
        name: "client-cbt-unreadable-blocks",
        sentence: "An unreadable build-time history stops bootstrap.",
    },
    Canary {
        name: "client-cbt-never-resets",
        sentence: "A run of build timeouts never resets the estimate.",
    },
    Canary {
        name: "client-cbt-resets-early",
        sentence: "The estimate resets after half the timeouts the consensus allows.",
    },
    Canary {
        name: "client-boot-restarts-early",
        sentence: "The bootstrap starts again after two directory attempts fail.",
    },
    Canary {
        name: "client-keeps-unlisted-guard",
        sentence: "A guard the new consensus no longer lists stays usable.",
    },
    Canary {
        name: "client-refresh-forgets-microdescs",
        sentence: "A refresh keeps none of the microdescriptors the client held, and reads none from the store.",
    },
    Canary {
        name: "client-appends-after-torn-tail",
        sentence: "The client appends microdescriptors after a torn line at the end of the stored file.",
    },
    Canary {
        name: "client-keeps-torn-microdescriptor",
        sentence: "The client keeps a torn last microdescriptor in the stored file and appends after it.",
    },
    Canary {
        name: "client-store-reply-forgets-md-length",
        sentence: "Another file's store reply makes the client forget the length a microdescriptor write in flight will leave.",
    },
    Canary {
        name: "client-compaction-drops-first",
        sentence: "Rewriting the stored microdescriptors without the stale ones also leaves out the first one still listed.",
    },
    Canary {
        name: "client-stale-directory-cache",
        sentence: "The cached directory index outlives the microdescriptors added after it.",
    },
    Canary {
        name: "client-waits-for-every-microdescriptor",
        sentence: "The client reports Bootstrapped only after every microdescriptor arrives.",
    },
    Canary {
        name: "client-md-fresh-cache-per-batch",
        sentence: "Each microdescriptor batch goes to a newly chosen cache instead of an open directory circuit.",
    },
    Canary {
        name: "client-md-empty-answer-blames-cache",
        sentence: "A cache that holds none of the asked microdescriptors counts as a failed directory guard.",
    },
    Canary {
        name: "client-no-path-while-fetching-fails",
        sentence: "An open fails for want of a path while microdescriptors that could supply one are still arriving.",
    },
    Canary {
        name: "client-fetch-request-skips-window",
        sentence: "Directory request cells leave the circuit window untouched, so the cache's circuit SENDME looks unearned.",
    },
    Canary {
        name: "client-consensus-from-one-fallback",
        sentence: "A cold client asks one fallback for the consensus and waits on it alone.",
    },
    Canary {
        name: "client-guards-skip-late-microdescs",
        sentence: "Guards are judged against the directory only when it first becomes usable, not when the rest of its microdescriptors arrive.",
    },
    Canary {
        name: "client-stores-state-per-change",
        sentence: "The client writes guard and timeout state on every change instead of on a timer.",
    },
    Canary {
        name: "client-unreached-fallback-spends-attempt",
        sentence: "A fallback directory that can't be reached uses up a directory attempt, where an unreached guard does not.",
    },
    Canary {
        name: "client-guards-down-fails-open",
        sentence: "An open fails at once when every guard is down, where Arti waits for a guard to come back until the open times out.",
    },
    Canary {
        name: "client-keeps-idle-channels",
        sentence: "Directory circuits and the channels they leave idle stay open after the microdescriptor backlog is done.",
    },
    Canary {
        name: "client-refresh-keeps-dir-channels",
        sentence: "A refresh that finds no newer consensus leaves its directory circuit and channel open after the microdescriptor backlog is done.",
    },
    Canary {
        name: "client-install-keeps-dir-channels",
        sentence: "A refresh whose newer consensus needs no new microdescriptors leaves its directory circuit and channel open.",
    },
    Canary {
        name: "client-keeps-consensus-text",
        sentence: "The client keeps the consensus text in memory after storing it.",
    },
    Canary {
        name: "client-keeps-microdesc-text",
        sentence: "The client keeps the microdescriptor text in memory after storing it.",
    },
    Canary {
        name: "client-refresh-keeps-dropped-guards",
        sentence: "After a refresh, the client keeps building circuits through guards the new consensus dropped until every microdescriptor has arrived.",
    },
    Canary {
        name: "client-skips-stored-microdescs",
        sentence: "The client installs a consensus without reading the stored microdescriptors, so it fetches every microdescriptor again.",
    },
    Canary {
        name: "client-keeps-loaded-consensus-text",
        sentence: "The client keeps the consensus text it loaded from storage after installing it.",
    },
    Canary {
        name: "client-unreached-guard-spends-attempt",
        sentence: "The client counts a directory guard it couldn't reach against the directory attempt budget.",
    },
    Canary {
        name: "client-md-retries-first",
        sentence: "The client asks again for unanswered microdescriptors before the batches it hasn't sent yet.",
    },
    Canary {
        name: "client-dir-waits-for-connected",
        sentence: "The client holds a directory request until the cache answers BEGIN_DIR with CONNECTED.",
    },
    Canary {
        name: "client-onion-before-every-microdesc",
        sentence: "The client looks up an onion descriptor on a hidden-service directory ring built while microdescriptors are still arriving.",
    },
    Canary {
        name: "client-lane-ignores-build",
        sentence: "The client sends a directory request to a lane still connecting while a built lane sits idle.",
    },
    Canary {
        name: "client-waits-for-connected",
        sentence: "The client holds a stream's first bytes until the exit answers BEGIN with CONNECTED.",
    },
    Canary {
        name: "client-guard-channel-any-relay",
        sentence: "A channel to a relay outside the guard sample counts as a guard channel.",
    },
    Canary {
        name: "client-lost-channel-reads-unreached",
        sentence: "A stream lost with its open guard channel fails with TorAccessFailed, as if the guard was never reached.",
    },
    Canary {
        name: "client-begin-sends-host-as-given",
        sentence: "A BEGIN carries the host as the caller wrote it, not in Arti's lower-case, bracketed form.",
    },
    Canary {
        name: "client-preemptive-waits-for-the-look",
        sentence: "A spare circuit that fails to build waits for the next look instead of Arti's retry schedule.",
    },
    Canary {
        name: "client-local-target-reaches-exit",
        sentence: "An open to a local or invalid host goes to an exit instead of failing before its BEGIN.",
    },
    Canary {
        name: "client-opens-fit-one-circuit",
        sentence: "Only as many opens may wait as one circuit carries streams, so a wave on one key loses the rest.",
    },
    Canary {
        name: "client-oldest-stream-drains-first",
        sentence: "After a circuit SENDME, the oldest stream sends its whole backlog before the next one sends.",
    },
    Canary {
        name: "client-stream-waits-one-circuit",
        sentence: "A stream waits on one exit for CONNECTED until its open runs out of time.",
    },
    Canary {
        name: "client-certs-after-consensus",
        sentence: "The client asks for authority certificates only after the consensus arrives.",
    },
    Canary {
        name: "client-stores-unchanged-state",
        sentence: "The client writes guard or build-time state that matches what it last wrote.",
    },
    Canary {
        name: "client-md-never-hedges",
        sentence: "A microdescriptor batch at a silent cache is waited on until the request times out.",
    },
    Canary {
        name: "client-outbox-room-ignores-queue",
        sentence: "A stream reports its whole outbox as room whatever it already holds.",
    },
    Canary {
        name: "client-onion-skip-desc-signature",
        sentence: "An onion service descriptor is accepted whatever its signature says.",
    },
    Canary {
        name: "client-onion-ack-ignored",
        sentence: "An INTRODUCE_ACK that refuses the introduction is read as a success.",
    },
    Canary {
        name: "client-onion-rend-never-expires",
        sentence: "A rendezvous that never completes is waited on forever.",
    },
    Canary {
        name: "client-onion-not-found-kind",
        sentence: "An onion service no directory holds reports a directory error instead of not found.",
    },
    Canary {
        name: "client-onion-hsdir-ignores-srv",
        sentence: "The client places onion service descriptors with the wrong shared random value.",
    },
    Canary {
        name: "client-never-pads",
        sentence: "The client sends no padding on an idle channel that carries user circuits.",
    },
    Canary {
        name: "client-sendme-on-arrival",
        sentence: "A paced stream without congestion control counts each cell toward its SENDME when it arrives, not when the reader takes it.",
    },
    Canary {
        name: "client-never-xoffs",
        sentence: "A paced stream under congestion control never sends XOFF, however much the reader leaves unread.",
    },
    Canary {
        name: "client-never-xons",
        sentence: "A paced stream that sent XOFF never sends XON after its reader drains it.",
    },
    Canary {
        name: "client-lost-stream-ends-clean",
        sentence: "An open stream on a circuit its guard hung up on ends as if the exit closed it.",
    },
    Canary {
        name: "client-bad-stored-consensus-blocks",
        sentence: "A stored consensus that doesn't parse stops the bootstrap instead of being fetched again.",
    },
    Canary {
        name: "client-no-skew-tolerance",
        sentence: "A consensus is refused as not yet valid when the clock runs a few hours slow, inside the day Arti tolerates.",
    },
    Canary {
        name: "client-guards-never-expire",
        sentence: "Guards stay in the sample past their confirmed and unconfirmed lifetimes.",
    },
    Canary {
        name: "client-unconfirmed-guards-expire-early",
        sentence: "An unconfirmed guard leaves the sample at the confirmed lifetime, not the unconfirmed one.",
    },
    Canary {
        name: "client-guard-retry-without-delay",
        sentence: "A guard that failed is retried at once, not after the primary or non-primary retry delay.",
    },
    Canary {
        name: "client-ignores-cwnd",
        sentence: "The client sends DATA past its congestion window, so a circuit carries more cells in flight than Vegas allows.",
    },
    Canary {
        name: "client-nonprimary-retry-at-primary-floor",
        sentence: "A guard that isn't primary is retried after the 30 s primary floor, not the 150 s non-primary floor.",
    },
    Canary {
        name: "client-unlisted-guards-never-expire",
        sentence: "A guard the consensus stopped listing as a guard stays in the sample past the 20-day unlisted lifetime.",
    },
    Canary {
        name: "client-ignores-relay-protocols",
        sentence: "The client sends an ntor v3 handshake to a relay whose protocols lack Relay=4.",
    },
    Canary {
        name: "client-create-failure-spares-guard",
        sentence: "A guard that refuses CREATE2 is not marked as failed, so the next circuit tries it again.",
    },
    Canary {
        name: "client-cbt-ignores-history",
        sentence: "A warm start drops a valid stored build-time history and times circuits out at the default.",
    },
    Canary {
        name: "client-storage-errors-untyped",
        sentence: "A storage error at load reads as an unusable state directory, whatever failed.",
    },
    Canary {
        name: "client-store-failure-blocks",
        sentence: "A failed store, such as on a full disk, stops the bootstrap instead of running on from memory.",
    },
    Canary {
        name: "client-skew-reads-directory-error",
        sentence: "A consensus out of its lifetime because the clock is days off reads as a directory error, not clock skew.",
    },
    Canary {
        name: "client-pad-ignores-traffic",
        sentence: "The padding timer runs from the last padding cell, whatever the client sent since.",
    },
];

static ARMED: AtomicUsize = AtomicUsize::new(0);

pub fn arm(name: Option<&str>) {
    let index = name.map_or(0, |name| {
        let position = CANARIES.iter().position(|canary| canary.name == name);
        assert!(position.is_some(), "no canary is named {name}");
        position.map_or(0, |position| position + 1)
    });
    ARMED.store(index, Ordering::SeqCst);
}

pub fn armed(name: &str) -> bool {
    let index = ARMED.load(Ordering::SeqCst);
    index != 0
        && CANARIES
            .get(index - 1)
            .is_some_and(|canary| canary.name == name)
}
