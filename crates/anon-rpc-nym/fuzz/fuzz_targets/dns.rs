#![no_main]

use std::net::IpAddr;

use anon_rpc_nym::dns::{ADDRESSES_MAX, Answer, DnsError, Family, Query, RESPONSE_LEN_MAX};
use critical_section as _;
use hickory_proto::op::{Message, MessageType, ResponseCode};
use hickory_proto::rr::{DNSClass, RData};
use libfuzzer_sys::fuzz_target;

const RECORDS_MAX: usize = 64;

fn addresses(message: &Message, family: Family) -> Vec<IpAddr> {
    let records = message.answers.iter();
    let records = records.filter(|record| record.dns_class == DNSClass::IN);
    let found = records.filter_map(|record| match (&record.data, family) {
        (RData::A(address), Family::V4) => Some(IpAddr::V4(address.0)),
        (RData::AAAA(address), Family::V6) => Some(IpAddr::V6(address.0)),
        _ => None,
    });
    found.take(ADDRESSES_MAX).collect()
}

fn check(query: &Query, message: &[u8]) {
    let ours = query.read(message);
    let Ok(upstream) = Message::from_vec(message) else {
        return;
    };
    let asked = Message::from_vec(query.bytes()).expect("hickory reads our query");
    let answers = upstream.metadata.id == asked.metadata.id
        && upstream.metadata.message_type == MessageType::Response
        && upstream.queries == asked.queries;
    match ours {
        Ok(Answer {
            addresses: found, ..
        }) => {
            assert!(answers, "we accept an answer to another question");
            assert_eq!(found, addresses(&upstream, query.family()));
        }
        Err(DnsError::NotFound) => {
            assert!(answers && upstream.metadata.response_code.low() == 3);
        }
        Err(_) => {
            let plain = message.get(12..12 + asked_len(query)) == Some(question(query));
            let usable = answers
                && plain
                && message.len() <= RESPONSE_LEN_MAX
                && !upstream.metadata.truncation
                && upstream.metadata.response_code == ResponseCode::NoError
                && upstream.answers.len() <= RECORDS_MAX;
            assert!(!usable, "we refuse an answer that hickory reads");
        }
    }
}

fn asked_len(query: &Query) -> usize {
    query.bytes().len() - 12 - 11
}

fn question(query: &Query) -> &[u8] {
    &query.bytes()[12..12 + asked_len(query)]
}

fuzz_target!(|input: &[u8]| {
    let Some((&which, rest)) = input.split_first() else {
        return;
    };
    let family = if which & 1 == 0 {
        Family::V4
    } else {
        Family::V6
    };
    let query = Query::new(0x1234, "rpc.test", family).expect("a host name");
    check(&query, rest);
    let Some((head, tail)) = rest.split_first_chunk::<8>() else {
        return;
    };
    let mut framed = vec![0x12, 0x34, 0x80 | head[0], head[1], 0, 1];
    framed.extend_from_slice(&head[2..8]);
    framed.extend_from_slice(question(&query));
    framed.extend_from_slice(tail);
    check(&query, &framed);
});
