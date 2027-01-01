use alloc::collections::VecDeque;
use alloc::sync::Arc;
use alloc::vec::Vec;

use ct_wipe::Wipe;

use crate::address::{RECIPIENT_LEN, Recipient};
use crate::crypt::{self, KEY_LEN};
use crate::fragment::{self, Content, FragmentId, Reassembly};
use crate::lateness::{self, Lateness};
use crate::message::{self, BadReply, Kind, Reply, TAG_LEN};
use crate::packet::{
    self, ACK_CONTENT_LEN, Ack, AckKey, DELIVERED_LEN, FORWARD_LEN_MAX, Forward, Timing,
};
use crate::reply::{self, BLOCK_LEN, ReplyKeys};
use crate::rng::Drbg;
use crate::route::{NoRoute, Topology};
use crate::wire::Writer;

const MILLI: u64 = 1_000_000;
const SECOND: u64 = 1_000 * MILLI;
const HOP_MEAN: u64 = 15 * MILLI;
const STREAM_MEAN: u64 = 20 * MILLI;
const LOOP_MEAN: u64 = 200 * MILLI;
const REDUCED_FACTOR: u64 = 5;
const LATE_MAX: u64 = 100 * MILLI;
const FULL_PACE: u64 = 1_000;
const SLOWEST_PACE: u64 = 6 * FULL_PACE;
const PACE_SPAN: u64 = 1_000 * MILLI;
pub const QUEUED_MAX: usize = 256;
pub const PENDING_MAX: usize = 512;
pub const SENDS_MAX: u8 = 6;
pub const COPIES_MAX: u8 = 1;
const BLOCKS_HELD_MAX: usize = 200;
const BLOCKS_IDLE_TARGET: usize = 120;
const BLOCKS_TARGET_MAX: usize = 480;
const SPENT_SPAN: u64 = 1_000 * MILLI;
const SPENT_SPANS_AHEAD: usize = 2;
pub const BLOCKS_ASKED_MAX: u32 = 50;
const BLOCKS_PER_MESSAGE: usize = 3;
const BLOCKS_PER_REFILL: u32 = 3;
pub const BLOCK_REQUESTS_MAX: usize = 4;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Cover {
    #[default]
    Full,
    Reduced,
}

impl Cover {
    fn factor(self) -> u64 {
        match self {
            Self::Full => 1,
            Self::Reduced => REDUCED_FACTOR,
        }
    }
}

struct Queued {
    id: FragmentId,
    content: Content,
    sends: u8,
    copies: u8,
}

struct Pending {
    queued: Queued,
    copies: u8,
    due: u64,
}

struct Pace {
    cover: Cover,
    stream_at: u64,
    loop_at: u64,
    slow: u64,
    due: u64,
    delivered: Spending,
}

impl Pace {
    fn new(cover: Cover, rng: &mut Drbg, now: u64) -> Self {
        Self {
            cover,
            stream_at: now + rng.exponential(STREAM_MEAN * cover.factor()),
            loop_at: now + rng.exponential(LOOP_MEAN * cover.factor()),
            slow: FULL_PACE,
            due: now,
            delivered: Spending::default(),
        }
    }

    fn next(&self) -> u64 {
        self.stream_at.min(self.loop_at)
    }

    fn after(at: u64, now: u64, wait: u64) -> u64 {
        at.max(now.saturating_sub(LATE_MAX)).saturating_add(wait)
    }

    fn step_stream(&mut self, rng: &mut Drbg, now: u64) {
        let wait = rng.exponential(STREAM_MEAN * self.cover.factor() * self.slow / FULL_PACE);
        self.stream_at = Self::after(self.stream_at, now, wait);
    }

    fn step_loop(&mut self, rng: &mut Drbg, now: u64) {
        let wait = rng.exponential(LOOP_MEAN * self.cover.factor());
        self.loop_at = Self::after(self.loop_at, now, wait);
    }

    fn slower(&self) -> u64 {
        if sim_canary!("pace-ignores-delivery") {
            return (self.slow + FULL_PACE).min(SLOWEST_PACE);
        }
        let per_second = |mean: u64| SECOND / (mean * self.cover.factor());
        let delivered = self.delivered.last.max(self.delivered.current);
        let delivered = u64::try_from(delivered).unwrap_or(u64::MAX);
        let room = (delivered * 3 / 4).saturating_sub(per_second(LOOP_MEAN));
        let slow = per_second(STREAM_MEAN) * FULL_PACE / room.max(1);
        slow.clamp(self.slow, SLOWEST_PACE)
    }

    fn observe(&mut self, lateness: &Lateness, now: u64) {
        self.delivered.roll(now);
        if now < self.due {
            return;
        }
        self.due = now + PACE_SPAN;
        if lateness.is_high() {
            self.slow = self.slower();
            self.due += lateness.queue() + lateness.mean();
        } else if !lateness.is_raised() {
            self.slow = (self.slow - self.slow / 8).max(FULL_PACE);
        }
    }
}

#[derive(Default)]
struct Spending {
    since: u64,
    last: usize,
    current: usize,
}

impl Spending {
    fn roll(&mut self, now: u64) {
        let past = now.saturating_sub(self.since);
        if past >= SPENT_SPAN {
            self.last = if past < 2 * SPENT_SPAN {
                self.current
            } else {
                0
            };
            self.current = 0;
            self.since = now;
        }
    }

    fn count(&mut self, now: u64) {
        self.roll(now);
        self.current += 1;
    }

    fn target(&self) -> usize {
        if sim_canary!("blocks-ignore-demand") {
            return BLOCKS_IDLE_TARGET;
        }
        let ahead = self.last.max(self.current) * SPENT_SPANS_AHEAD;
        (BLOCKS_IDLE_TARGET + ahead).min(BLOCKS_TARGET_MAX)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sends {
    Once,
    Twice,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Counters {
    pub real_sent: u64,
    pub resent: u64,
    pub copied: u64,
    pub cover_sent: u64,
    pub acks: u64,
    pub loops_returned: u64,
    pub cover_acks: u64,
    pub replies: u64,
    pub abandoned: u64,
    pub discarded: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Full;

#[derive(Debug, PartialEq, Eq)]
pub enum Delivered {
    Nothing,
    Reply(Vec<u8>),
}

pub struct Mix {
    rng: Drbg,
    timing: Timing,
    topology: Arc<Topology>,
    owner: Recipient,
    private: [u8; KEY_LEN],
    ack_key: AckKey,
    tag: [u8; TAG_LEN],
    exit: Option<Recipient>,
    established: bool,
    pace: Pace,
    lateness: Lateness,
    queue: VecDeque<Queued>,
    pending: Vec<Pending>,
    keys: ReplyKeys,
    spending: Spending,
    blocks_asked: VecDeque<u32>,
    reassembly: Reassembly,
    cover: [u8; packet::CONTENT_LEN],
    counters: Counters,
}

impl Drop for Mix {
    fn drop(&mut self) {
        self.private.wipe();
    }
}

pub struct Setup {
    pub topology: Arc<Topology>,
    pub identity: [u8; KEY_LEN],
    pub gateway: [u8; KEY_LEN],
    pub cover: Cover,
    pub now: u64,
}

impl Mix {
    pub fn new(mut rng: Drbg, setup: Setup) -> Self {
        let private = rng.array::<KEY_LEN>();
        let owner = Recipient {
            identity: setup.identity,
            encryption: x25519::x25519_base(&private),
            gateway: setup.gateway,
        };
        let ack_key = AckKey::new(&mut rng);
        let tag = rng.array();
        let pace = Pace::new(setup.cover, &mut rng, setup.now);
        Self {
            timing: Timing {
                hop_mean_nanos: HOP_MEAN,
            },
            topology: setup.topology,
            owner,
            private,
            ack_key,
            tag,
            exit: None,
            established: false,
            pace,
            lateness: Lateness::default(),
            queue: VecDeque::new(),
            pending: Vec::new(),
            keys: ReplyKeys::default(),
            spending: Spending::default(),
            blocks_asked: VecDeque::new(),
            reassembly: Reassembly::default(),
            cover: packet::cover_content(),
            counters: Counters::default(),
            rng,
        }
    }

    pub fn rng(&mut self) -> &mut Drbg {
        &mut self.rng
    }

    pub fn counters(&self) -> Counters {
        self.counters
    }

    pub fn topology(&self) -> &Arc<Topology> {
        &self.topology
    }

    pub fn blocks_unspent(&self) -> usize {
        self.keys.unspent()
    }

    pub fn has_room(&self, fragments: usize) -> bool {
        self.queue.len() + fragments <= QUEUED_MAX
            && self.queue.len() + self.pending.len() + fragments <= PENDING_MAX
    }

    pub fn unacknowledged(&self) -> usize {
        self.pending.len()
    }

    pub fn queued(&self) -> usize {
        self.queue.len()
    }

    pub fn set_exit(&mut self, exit: Recipient) {
        self.exit = Some(exit);
        self.established = false;
        self.tag = self.rng.array();
        self.queue.clear();
        self.pending.clear();
        self.keys.clear();
        self.spending = Spending::default();
        self.blocks_asked.clear();
    }

    pub fn establish(&mut self) {
        self.established = true;
    }

    pub fn set_topology(&mut self, topology: Arc<Topology>) {
        let rotated = topology.rotation != self.topology.rotation;
        self.topology = topology;
        if rotated && !sim_canary!("rotation-keeps-old-blocks") {
            self.keys
                .forget_before(self.topology.rotation.saturating_sub(1));
            self.keys.overtake_all();
            if self.exit.is_some() {
                self.ask_blocks(BLOCKS_ASKED_MAX);
            }
        }
    }

    fn ask_blocks(&mut self, amount: u32) {
        if self.blocks_asked.len() < BLOCK_REQUESTS_MAX {
            self.blocks_asked.push_back(amount.min(BLOCKS_ASKED_MAX));
        }
    }

    pub fn send(
        &mut self,
        blocks_min: usize,
        sends: Sends,
        data_len: usize,
        write: impl FnOnce(&mut Writer<'_>),
    ) -> Result<(), Full> {
        let blocks = self.blocks_for(blocks_min, data_len);
        let len = message::len(blocks, data_len);
        let pieces = usize::from(fragment::pieces(len).map_err(|_| Full)?);
        if !self.has_room(pieces) {
            return Err(Full);
        }
        let mut bytes = alloc::vec![0u8; len];
        let mut writer = Writer::new(&mut bytes);
        message::put_head(&mut writer, &self.tag, Kind::Data);
        self.put_blocks(blocks, &mut writer).map_err(|_| Full)?;
        write(&mut writer);
        assert!(writer.left() == 0, "the caller stated the length it writes");
        let copies = match sends {
            Sends::Once if !sim_canary!("mix-copies-everything") => 0,
            Sends::Once | Sends::Twice => COPIES_MAX,
        };
        self.enqueue(&bytes, copies);
        Ok(())
    }

    fn blocks_for(&self, least: usize, data_len: usize) -> usize {
        if self.keys.unspent() >= BLOCKS_HELD_MAX.max(self.spending.target()) {
            return least;
        }
        let spare = fragment::padding_left(message::len(least, data_len));
        (least + spare / BLOCK_LEN).max(least)
    }

    fn put_blocks(&mut self, blocks: usize, writer: &mut Writer<'_>) -> Result<(), NoRoute> {
        let count = u16::try_from(blocks).unwrap_or(0);
        let topology = Arc::clone(&self.topology);
        reply::put_blocks_header(writer, count, topology.rotation());
        let home = topology.gateway(&self.owner.gateway)?.hop;
        for _ in 0..blocks {
            let route = topology.route_to(&mut self.rng, home)?;
            reply::put_block(
                &mut self.rng,
                &self.timing,
                &route,
                &self.owner,
                topology.rotation,
                &mut self.keys,
                writer,
            );
        }
        Ok(())
    }

    fn enqueue(&mut self, bytes: &[u8], copies: u8) {
        let set = fragment::set_id(&mut self.rng);
        let queue = &mut self.queue;
        let split = fragment::split(set, bytes, |id, content| {
            queue.push_back(Queued {
                id,
                content,
                sends: 0,
                copies,
            });
        });
        assert!(split.is_ok(), "the caller counted the pieces");
    }

    fn answer_block_requests(&mut self) {
        if self.blocks_asked.is_empty()
            && self.established
            && self.keys.unspent() < self.spending.target()
        {
            self.ask_blocks(BLOCKS_PER_REFILL);
        }
        if !self.has_room(1) {
            return;
        }
        let Some(wanted) = self.blocks_asked.front_mut() else {
            return;
        };
        let blocks = usize::try_from(*wanted)
            .unwrap_or(0)
            .min(BLOCKS_PER_MESSAGE);
        *wanted = wanted.saturating_sub(3);
        if *wanted == 0 {
            self.blocks_asked.pop_front();
        }
        if blocks == 0 {
            return;
        }
        let mut bytes = alloc::vec![0u8; message::len(blocks, 0)];
        let mut writer = Writer::new(&mut bytes);
        message::put_head(&mut writer, &self.tag, Kind::Blocks);
        if self.put_blocks(blocks, &mut writer).is_ok() {
            self.enqueue(&bytes, 0);
        }
    }

    pub fn next_deadline(&self) -> u64 {
        let due = self.pending.iter().map(|pending| pending.due).min();
        let grace = self.lateness.grace();
        due.map(|due| due.saturating_add(grace))
            .filter(|due| *due < self.lateness.silent_from())
            .unwrap_or(u64::MAX)
            .min(self.pace.next())
    }

    pub fn settle(&mut self, now: u64) {
        self.spending.roll(now);
        self.pace.observe(&self.lateness, now);
    }

    pub fn lose_link(&mut self) {
        self.lateness.forget_silence();
    }

    fn hear(&mut self, now: u64) {
        let Some(silent) = self.lateness.hear(now) else {
            return;
        };
        for pending in &mut self.pending {
            pending.due = pending.due.saturating_add(silent);
        }
    }

    pub fn round_trip(&self) -> u64 {
        self.lateness.round_trip()
    }

    pub fn expire(&mut self, now: u64) {
        if now >= self.lateness.silent_from() {
            return;
        }
        let grace = self.lateness.grace();
        let mut index = 0;
        // Bound: each pass advances or shortens a list of at most PENDING_MAX.
        while let Some(pending) = self.pending.get(index) {
            if pending.due.saturating_add(grace) > now {
                index += 1;
                continue;
            }
            let queued = self.pending.swap_remove(index).queued;
            if queued.sends >= SENDS_MAX || sim_canary!("mix-never-resends") {
                self.counters.abandoned += 1;
            } else {
                self.counters.resent += 1;
                self.queue.push_front(queued);
            }
        }
    }

    pub fn poll_packet(
        &mut self,
        now: u64,
        out: &mut [u8; FORWARD_LEN_MAX],
    ) -> Result<Option<usize>, NoRoute> {
        if self.pace.loop_at <= now {
            self.pace.step_loop(&mut self.rng, now);
            let owner = self.owner;
            return self.seal_cover(&owner, now, out).map(Some);
        }
        if self.pace.stream_at > now {
            return Ok(None);
        }
        self.pace.step_stream(&mut self.rng, now);
        if self.queue.is_empty()
            && let Some(index) = self.uncopied()
        {
            return self.seal_copy(index, out).map(Some);
        }
        if self.queue.is_empty() {
            self.answer_block_requests();
        }
        if let Some(queued) = self.queue.pop_front() {
            return self.seal_real(queued, now, out).map(Some);
        }
        let topology = Arc::clone(&self.topology);
        let gateway = topology.random_gateway(&mut self.rng)?;
        self.seal_cover(&Recipient::dropped_at(gateway.identity), now, out)
            .map(Some)
    }

    fn uncopied(&self) -> Option<usize> {
        if sim_canary!("mix-sends-one-copy") {
            return None;
        }
        self.pending.iter().position(|pending| pending.copies > 0)
    }

    fn seal_copy(
        &mut self,
        index: usize,
        out: &mut [u8; FORWARD_LEN_MAX],
    ) -> Result<usize, NoRoute> {
        let exit = self.exit.ok_or(NoRoute::NoGateway)?;
        let mut pending = self.pending.swap_remove(index);
        pending.copies -= 1;
        let queued = &pending.queued;
        let sealed = self.seal(&exit, |_| queued.id.bytes(), &queued.content, out);
        self.pending.push(pending);
        self.counters.copied += 1;
        sealed.map(|sealed| sealed.len)
    }

    fn seal_cover(
        &mut self,
        recipient: &Recipient,
        now: u64,
        out: &mut [u8; FORWARD_LEN_MAX],
    ) -> Result<usize, NoRoute> {
        self.counters.cover_sent += 1;
        let content = self.cover;
        let stamp = |delay| lateness::stamp(now, delay);
        self.seal(recipient, stamp, &content, out)
            .map(|sealed| sealed.len)
    }

    fn seal_real(
        &mut self,
        mut queued: Queued,
        now: u64,
        out: &mut [u8; FORWARD_LEN_MAX],
    ) -> Result<usize, NoRoute> {
        let exit = self.exit.ok_or(NoRoute::NoGateway)?;
        let sealed = self.seal(&exit, |_| queued.id.bytes(), &queued.content, out)?;
        queued.sends += 1;
        self.counters.real_sent += 1;
        let travel = sealed.delay_nanos.saturating_mul(3) / 2;
        self.pending.push(Pending {
            copies: queued.copies,
            queued,
            due: now.saturating_add(travel),
        });
        assert!(self.pending.len() <= PENDING_MAX);
        Ok(sealed.len)
    }

    fn seal(
        &mut self,
        recipient: &Recipient,
        id: impl FnOnce(u64) -> [u8; packet::FRAGMENT_ID_LEN],
        content: &[u8; packet::CONTENT_LEN],
        out: &mut [u8; FORWARD_LEN_MAX],
    ) -> Result<packet::Forwarded, NoRoute> {
        #[cfg(feature = "sim")]
        assert!(ecc_field::dit::holds());
        let topology = Arc::clone(&self.topology);
        let last = topology.gateway(&recipient.gateway)?.hop;
        let home = topology.gateway(&self.owner.gateway)?.hop;
        let route = topology.route_to(&mut self.rng, last)?;
        let ack_route = topology.route_to(&mut self.rng, home)?;
        let forward = Forward {
            route: &route,
            rotation: topology.rotation(),
            recipient,
            ack: Ack {
                key: &self.ack_key,
                route: &ack_route,
                owner: &self.owner.identity,
            },
        };
        Ok(forward.seal(&mut self.rng, &self.timing, id, content, out))
    }

    pub fn on_ack(&mut self, content: &[u8; ACK_CONTENT_LEN], now: u64) {
        #[cfg(feature = "sim")]
        assert!(ecc_field::dit::holds());
        self.hear(now);
        self.pace.delivered.count(now);
        let id = self.ack_key.open(content);
        if let Some(late) = lateness::since(id, now) {
            self.counters.cover_acks += 1;
            return self.lateness.observe(late, now);
        }
        let id = FragmentId::from_bytes(id);
        let found = self.pending.iter().position(|sent| sent.queued.id == id);
        if let Some(index) = found {
            self.pending.swap_remove(index);
            self.counters.acks += 1;
            return;
        }
        let waiting = self.queue.iter().position(|again| again.id == id);
        if let Some(index) = waiting {
            self.queue.remove(index);
            self.counters.acks += 1;
        }
    }

    pub fn on_message(
        &mut self,
        delivered: &[u8; DELIVERED_LEN],
        now: u64,
    ) -> Result<Delivered, BadReply> {
        #[cfg(feature = "sim")]
        assert!(ecc_field::dit::holds());
        self.hear(now);
        let Some((head, sealed)) = delivered.split_first_chunk::<KEY_LEN>() else {
            return Err(BadReply::Length);
        };
        let mut content = [0u8; packet::CONTENT_LEN];
        content.copy_from_slice(sealed);
        let Some(key) = self.keys.take(head) else {
            self.on_stranger(head, &mut content);
            return Ok(Delivered::Nothing);
        };
        crypt::stream(key.key(), &mut content);
        self.counters.replies += 1;
        self.spending.count(now);
        let Ok(Some(message)) = self.reassembly.insert(&content, now) else {
            return Ok(Delivered::Nothing);
        };
        let exit = self.exit.ok_or(BadReply::Stranger)?;
        match message::parse_reply(message, &exit)? {
            Reply::Data(data) => Ok(Delivered::Reply(data)),
            Reply::BlocksWanted(amount) => {
                self.ask_blocks(amount);
                Ok(Delivered::Nothing)
            }
        }
    }

    fn on_stranger(&mut self, ephemeral: &[u8; KEY_LEN], content: &mut [u8; packet::CONTENT_LEN]) {
        #[cfg(feature = "sim")]
        assert!(ecc_field::dit::holds());
        let mut key = crypt::shared_stream_key(&self.private, ephemeral);
        crypt::stream(&key, content);
        key.wipe();
        if *content == self.cover {
            self.counters.loops_returned += 1;
        } else {
            self.counters.discarded += 1;
        }
    }
}

const _: () = assert!(RECIPIENT_LEN == 96);
