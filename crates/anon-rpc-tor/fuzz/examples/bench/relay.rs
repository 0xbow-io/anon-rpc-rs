use anon_rpc_tor::dirclient::{HEADERS_MAX, parse_head};
use anon_rpc_tor::relay::{self, RelayCell, RelayCommand};
use anon_rpc_tor::rng::Drbg;
use std::num::NonZero;
use tor_cell::relaycell::msg::{self, AnyRelayMsg, BeginAddr, BeginHostname, Body};
use tor_cell::relaycell::{
    AnyRelayMsgOuter, RelayCellDecoder, RelayCellFormat, RelayMsgOuter, StreamId,
};

use crate::meter::{Meter, keep};

pub fn run(meter: &Meter) {
    encode(meter, 498);
    encode(meter, 20);
    decode(meter);
    begin(meter, 443);
    begin(meter, 65_535);
    head(meter);
}

#[expect(
    clippy::disallowed_methods,
    reason = "Arti pads relay cells from the thread RNG"
)]
fn encode(meter: &Meter, len: usize) {
    let data = vec![0x61u8; len];
    let mut drbg = Drbg::new(&[1; 64]);
    let mut rng = rand::rng();
    meter.compare(
        &format!("relay encode DATA {len} B"),
        1,
        &mut [
            ("ours", &mut || {
                keep(relay::encode(RelayCommand::Data, 5, keep(&data), &mut drbg));
            }),
            ("arti", &mut || {
                let message = msg::Data::new(keep(&data)).expect("fits");
                let outer: AnyRelayMsgOuter = RelayMsgOuter::new(StreamId::new(5), message.into());
                keep(outer.encode(RelayCellFormat::V0, &mut rng).expect("fits"));
            }),
        ],
    );
}

fn begin(meter: &Meter, port: u16) {
    const HOST: &str = "example.com";
    let addr = BeginAddr::Hostname(BeginHostname::new(HOST).expect("valid")).encode();
    let nonzero = NonZero::new(port).expect("nonzero");
    meter.compare(
        &format!("relay begin port {port}"),
        1,
        &mut [
            ("ours", &mut || {
                keep(relay::begin(keep(HOST.as_bytes()), keep(port), 0));
            }),
            ("arti", &mut || {
                let mut out = Vec::new();
                msg::Begin::new(keep(&addr).clone(), keep(nonzero), 0u32)
                    .encode_onto(&mut out)
                    .expect("fits");
                keep(out);
            }),
        ],
    );
}

fn decode(meter: &Meter) {
    let mut drbg = Drbg::new(&[1; 64]);
    let body = relay::encode(RelayCommand::Data, 5, &[0x61; 498], &mut drbg);
    let decoder = RelayCellDecoder::new(RelayCellFormat::V0);
    meter.compare(
        "relay decode DATA 498 B",
        1,
        &mut [
            ("ours", &mut || {
                let cell = RelayCell::decode(keep(&body)).expect("ok");
                keep(cell.command().expect("known"));
                keep(cell.data);
            }),
            ("arti", &mut || {
                let cell = decoder.decode(Box::new(*keep(&body))).expect("ok");
                let (mut messages, _) = cell.into_parts();
                let message = messages
                    .next()
                    .expect("one")
                    .decode::<AnyRelayMsg>()
                    .expect("ok");
                keep(message);
            }),
        ],
    );
}

const HEAD: &[u8] = b"HTTP/1.0 200 OK\r\nDate: Sat, 19 Dec 2026 12:00:00 GMT\r\n\
Content-Type: text/plain\r\nX-Your-Address-Is: 192.0.2.1\r\n\
Content-Encoding: deflate\r\nExpires: Sat, 19 Dec 2026 13:00:00 GMT\r\n\
Last-Modified: Sat, 19 Dec 2026 11:00:00 GMT\r\n\r\n";

fn head(meter: &Meter) {
    meter.compare(
        "dirclient response head",
        1,
        &mut [
            ("ours", &mut || {
                keep(parse_head(keep(HEAD)).expect("ok").expect("complete"));
            }),
            ("httparse", &mut || {
                let mut headers = [httparse::EMPTY_HEADER; HEADERS_MAX];
                let mut response = httparse::Response::new(&mut headers);
                let status = response.parse(keep(HEAD)).expect("ok");
                let encoding = response
                    .headers
                    .iter()
                    .find(|h| h.name == "Content-Encoding")
                    .map(|h| h.value);
                keep((status, response.code, encoding));
            }),
        ],
    );
}
