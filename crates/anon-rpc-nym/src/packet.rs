use ct_wipe::Wipe;

use crate::address::{NODE_LEN_MAX, Recipient, trimmed};
use crate::crypt::{self, KEY_LEN, STREAM_KEY_LEN};
use crate::rng::Drbg;
use crate::sphinx::{self, ADDRESS_LEN, Delays, HEADER_LEN, HOPS, PAYLOAD_OVERHEAD, Route};
use crate::wire::Writer;

pub const PLAINTEXT_LEN: usize = 2048;
const PAYLOAD_LEN: usize = PLAINTEXT_LEN + PAYLOAD_OVERHEAD;
pub const PACKET_LEN: usize = HEADER_LEN + PAYLOAD_LEN;
pub const FRAGMENT_ID_LEN: usize = 5;
const ACK_IV_LEN: usize = 16;
pub const ACK_CONTENT_LEN: usize = ACK_IV_LEN + FRAGMENT_ID_LEN;
const ACK_PAYLOAD_LEN: usize = ACK_CONTENT_LEN + PAYLOAD_OVERHEAD;
const ACK_PACKET_LEN: usize = HEADER_LEN + ACK_PAYLOAD_LEN;
pub const ACK_LEN: usize = NODE_LEN_MAX + ACK_PACKET_LEN;
pub const DELIVERED_LEN: usize = PLAINTEXT_LEN - ACK_LEN;
pub const CONTENT_LEN: usize = DELIVERED_LEN - KEY_LEN;
const TYPE_MIX: u8 = 0;
pub const FORWARD_LEN_MAX: usize = 2 + NODE_LEN_MAX + PACKET_LEN;
const COVER_CONTENT: &[u8] = b"The cake is a lie!";

const _: () = assert!(PACKET_LEN == 2413);
const _: () = assert!(ACK_PACKET_LEN == 386);
const _: () = assert!(CONTENT_LEN == 1611);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rotation {
    Odd,
    Even,
}

impl Rotation {
    pub fn of(id: u32) -> Self {
        if id % 2 == 1 { Self::Odd } else { Self::Even }
    }

    pub fn byte(self) -> u8 {
        match self {
            Self::Odd => 1,
            Self::Even => 2,
        }
    }
}

pub struct AckKey([u8; STREAM_KEY_LEN]);

impl AckKey {
    pub fn new(rng: &mut Drbg) -> Self {
        Self(rng.array())
    }

    pub fn open(&self, content: &[u8; ACK_CONTENT_LEN]) -> [u8; FRAGMENT_ID_LEN] {
        let mut id = [0u8; FRAGMENT_ID_LEN];
        let (iv, sealed) = content.split_at(ACK_IV_LEN);
        id.copy_from_slice(sealed);
        self.apply(iv, &mut id);
        id
    }

    fn apply(&self, iv: &[u8], id: &mut [u8]) {
        let mut block = [0u8; ACK_IV_LEN];
        block.copy_from_slice(iv);
        aes_gcm::ctr::Aes128Ctr::new(&self.0, &block).apply(id);
    }

    fn seal(&self, rng: &mut Drbg, id: [u8; FRAGMENT_ID_LEN], out: &mut [u8]) {
        let (iv, sealed) = out.split_at_mut(ACK_IV_LEN);
        rng.fill(iv);
        sealed.copy_from_slice(&id);
        self.apply(iv, sealed);
    }
}

impl Drop for AckKey {
    fn drop(&mut self) {
        self.0.wipe();
    }
}

pub struct Timing {
    pub hop_mean_nanos: u64,
}

impl Timing {
    pub fn delays(&self, rng: &mut Drbg) -> Delays {
        core::array::from_fn(|_| rng.exponential(self.hop_mean_nanos))
    }
}

pub fn travel(delays: &Delays) -> u64 {
    let hops = delays.iter().take(HOPS - 1);
    hops.fold(0, |sum, delay| sum.saturating_add(*delay))
}

pub struct Ack<'a> {
    pub key: &'a AckKey,
    pub route: &'a Route,
    pub owner: &'a [u8; ADDRESS_LEN],
}

fn put_ack(
    rng: &mut Drbg,
    ack: &Ack<'_>,
    delays: &Delays,
    id: [u8; FRAGMENT_ID_LEN],
    out: &mut [u8],
) {
    let mut writer = Writer::new(out);
    let [first, ..] = ack.route;
    let (address, _) = first.address.split_at(NODE_LEN_MAX);
    writer.put(address);
    let mut header = [0u8; HEADER_LEN];
    let seeds = sphinx::header(rng, ack.route, delays, ack.owner, &mut header);
    writer.put(&header);
    let payload = writer.finish();
    ack.key
        .seal(rng, id, sphinx::frame_payload(payload, ACK_CONTENT_LEN));
    sphinx::seal_payload(&seeds, payload);
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Forwarded {
    pub len: usize,
    pub delay_nanos: u64,
    pub ephemeral: [u8; KEY_LEN],
}

pub struct Forward<'a> {
    pub route: &'a Route,
    pub rotation: Rotation,
    pub recipient: &'a Recipient,
    pub ack: Ack<'a>,
}

impl Forward<'_> {
    pub fn seal(
        &self,
        rng: &mut Drbg,
        timing: &Timing,
        id: impl FnOnce(u64) -> [u8; FRAGMENT_ID_LEN],
        content: &[u8; CONTENT_LEN],
        out: &mut [u8; FORWARD_LEN_MAX],
    ) -> Forwarded {
        let [first, ..] = self.route;
        let mut writer = Writer::new(out);
        writer.put(&[TYPE_MIX, self.rotation.byte()]);
        writer.put(trimmed(&first.address));
        let delays = timing.delays(rng);
        let mut header = [0u8; HEADER_LEN];
        let destination = &self.recipient.identity;
        let seeds = sphinx::header(rng, self.route, &delays, destination, &mut header);
        writer.put(&header);
        let payload = writer.reserve(PAYLOAD_LEN);
        let message = sphinx::frame_payload(payload, PLAINTEXT_LEN);
        let (ack, delivered) = message.split_at_mut(ACK_LEN);
        let ack_delays = timing.delays(rng);
        let delay_nanos = travel(&delays).saturating_add(travel(&ack_delays));
        put_ack(rng, &self.ack, &ack_delays, id(delay_nanos), ack);
        let ephemeral = put_content(rng, &self.recipient.encryption, content, delivered);
        sphinx::seal_payload(&seeds, payload);
        Forwarded {
            len: FORWARD_LEN_MAX - writer.left(),
            delay_nanos,
            ephemeral,
        }
    }
}

fn put_content(
    rng: &mut Drbg,
    recipient: &[u8; KEY_LEN],
    content: &[u8; CONTENT_LEN],
    delivered: &mut [u8],
) -> [u8; KEY_LEN] {
    let mut private = rng.array::<KEY_LEN>();
    let ephemeral = x25519::x25519_base(&private);
    let mut key = crypt::shared_stream_key(&private, recipient);
    let (public, sealed) = delivered.split_at_mut(KEY_LEN);
    public.copy_from_slice(&ephemeral);
    sealed.copy_from_slice(content);
    crypt::stream(&key, sealed);
    private.wipe();
    key.wipe();
    ephemeral
}

pub fn cover_content() -> [u8; CONTENT_LEN] {
    let mut content = [0u8; CONTENT_LEN];
    let mut writer = Writer::new(&mut content);
    writer.put(COVER_CONTENT);
    writer.put(&[1]);
    content
}
