#![no_main]

use anon_rpc_tor::onion::rend;
use anon_rpc_tor::relay::{self, Answer, Connected, RelayCell};
use libfuzzer_sys::fuzz_target;
use tor_bytes::Reader;
use tor_cell::chancell::msg::HandshakeType;
use tor_cell::relaycell::msg::{self, Body};
use tor_cell::relaycell::{RelayCellDecoder, RelayCellFormat};
use tor_linkspec::decode::Strictness;
use tor_linkspec::{EncodedLinkSpec, OwnedChanTargetBuilder};

const ONIONSKIN: &[u8] = b"onionskin";

fuzz_target!(|data: &[u8]| {
    let Some((&which, body)) = data.split_first() else {
        return;
    };
    match which % 6 {
        0 => cell(body),
        1 => connected(body),
        2 => sendme(body),
        3 => extended2(body),
        4 => resolved(body),
        _ => extend2(body),
    }
});

fn cell(data: &[u8]) {
    let mut body = [0u8; 509];
    let len = data.len().min(509);
    body[..len].copy_from_slice(&data[..len]);
    let ours = RelayCell::decode(&body);
    let arti = RelayCellDecoder::new(RelayCellFormat::V0).decode(Box::new(body));
    let arti = arti.ok().and_then(|result| {
        let (messages, _) = result.into_parts();
        let mut messages: Vec<_> = messages.collect();
        assert!(messages.len() <= 1);
        messages.pop()
    });
    let arti = arti.expect("a V0 body always holds one message");
    let (command, stream_id) = (u8::from(arti.cmd()), arti.stream_id().map_or(0, u16::from));
    let decoded = arti.decode::<msg::AnyRelayMsg>();
    match ours {
        Ok(ours) => {
            assert_eq!(ours.command, command);
            assert_eq!(ours.stream_id, stream_id);
        }
        Err(error) => assert!(decoded.is_err(), "{error:?}"),
    }
}

fn connected(data: &[u8]) {
    let ours = Connected::parse(data);
    let arti = msg::Connected::decode_from_reader(&mut Reader::from_slice(data));
    assert_eq!(ours.is_ok(), arti.is_ok(), "{ours:?}");
}

fn sendme(data: &[u8]) {
    let ours = relay::parse_sendme(data);
    let arti = msg::Sendme::decode_from_reader(&mut Reader::from_slice(data));
    let ours_ok = ours.is_ok_and(|tag| tag.is_none_or(|t| t.len() == 20 || t.len() == 16));
    assert_eq!(ours_ok, arti.is_ok(), "{ours:?}");
}

fn extended2(data: &[u8]) {
    let ours = relay::parse_extended2(data);
    let arti = msg::Extended2::decode_from_reader(&mut Reader::from_slice(data));
    assert_eq!(ours.is_ok(), arti.is_ok());
    if let (Ok(ours), Ok(arti)) = (ours, arti) {
        assert_eq!(ours, &arti.into_body()[..]);
    }
}

fn resolved(data: &[u8]) {
    let ours = relay::parse_resolved(data);
    let arti = msg::Resolved::decode_from_reader(&mut Reader::from_slice(data));
    assert_eq!(ours.is_ok(), arti.is_ok(), "{ours:?}");
    if let (Ok(ours), Ok(arti)) = (ours, arti) {
        let arti = arti.into_answers();
        assert_eq!(ours.len(), arti.len());
        for ((answer, ttl), (theirs, their_ttl)) in ours.iter().zip(&arti) {
            assert_eq!(ttl, their_ttl);
            let same = match (answer, theirs) {
                (Answer::Hostname(h), msg::ResolvedVal::Hostname(t)) => h == &t.as_slice(),
                (Answer::V4(a), msg::ResolvedVal::Ip(ip)) => std::net::IpAddr::from(*a) == *ip,
                (Answer::V6(a), msg::ResolvedVal::Ip(ip)) => std::net::IpAddr::from(*a) == *ip,
                (Answer::TransientError, msg::ResolvedVal::TransientError)
                | (Answer::NontransientError, msg::ResolvedVal::NontransientError)
                | (Answer::Unknown, msg::ResolvedVal::Unrecognized(..)) => true,
                _ => false,
            };
            assert!(same, "{answer:?} {theirs:?}");
        }
    }
}

fn extend2(data: &[u8]) {
    let ours = rend::intro_target(data).ok().map(|target| {
        relay::extend2(&target.link_specifiers, relay::HANDSHAKE_NTOR_V3, ONIONSKIN)
            .expect("a descriptor's link specifiers encode")
    });
    let mut reader = Reader::from_slice(data);
    let specifiers = reader.take_u8().and_then(|count| {
        let specifiers: Vec<EncodedLinkSpec> = reader.extract_n(usize::from(count))?;
        reader.should_be_exhausted()?;
        Ok(specifiers)
    });
    let arti = specifiers.ok().filter(|specifiers| {
        OwnedChanTargetBuilder::from_encoded_linkspecs(Strictness::Standard, specifiers).is_ok()
    });
    let arti = arti.map(|specifiers| {
        let mut out = Vec::new();
        msg::Extend2::new(
            specifiers,
            HandshakeType::from(relay::HANDSHAKE_NTOR_V3),
            ONIONSKIN.to_vec(),
        )
        .encode_onto(&mut out)
        .expect("encodes");
        out
    });
    assert_eq!(ours, arti);
}
