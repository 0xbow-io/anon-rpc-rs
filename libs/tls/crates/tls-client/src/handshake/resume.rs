use alloc::vec::Vec;

use super::{
    MAX_GROUPS, MAX_SUITES, OfferData, Prior, RetryParams, Shares, State, WaitServerHello,
};
use crate::checks::Offer;
use crate::group::MAX_KEY_SHARES;
use crate::messages::MAX_OFFERED_EXTENSIONS;
use crate::provider::Provider;
use crate::transcript::Transcript;

pub(crate) struct Offered<'a> {
    pub random: [u8; 32],
    pub session_id: [u8; 32],
    pub suites: &'a [u16],
    pub groups: &'a [u16],
    pub share_groups: &'a [u16],
    pub extensions: &'a [u16],
}

fn copy_into(from: &[u16], to: &mut [u16]) -> usize {
    assert!(from.len() <= to.len(), "the offer fits its table");
    to.iter_mut().zip(from).for_each(|(t, f)| *t = *f);
    from.len()
}

pub(crate) fn offer_data(o: &Offered<'_>) -> OfferData {
    let mut offer = OfferData {
        random: o.random,
        session_id: o.session_id,
        suites: [0; MAX_SUITES],
        n_suites: 0,
        groups: [0; MAX_GROUPS],
        n_groups: 0,
        share_groups: [0; MAX_KEY_SHARES],
        n_shares: 0,
        extensions: [0; MAX_OFFERED_EXTENSIONS],
        n_extensions: 0,
    };
    offer.n_suites = copy_into(o.suites, &mut offer.suites);
    offer.n_groups = copy_into(o.groups, &mut offer.groups);
    offer.n_shares = copy_into(o.share_groups, &mut offer.share_groups);
    offer.n_extensions = copy_into(o.extensions, &mut offer.extensions);
    offer
}

pub(crate) fn offer(data: &OfferData) -> Offer<'_> {
    data.offer()
}

pub(crate) fn share_only(data: &mut OfferData, group: u16) {
    data.share_groups[0] = group;
    data.n_shares = 1;
}

pub(crate) fn first<P: Provider>(
    client_hello: Vec<u8>,
    shares: Shares<P>,
    offer: OfferData,
) -> State<P> {
    State::WaitServerHello(WaitServerHello {
        prior: Prior::First {
            client_hello,
            shares_at: 0,
        },
        shares,
        offer,
    })
}

pub(crate) struct Retry {
    pub cipher_suite: u16,
    pub version: u16,
    pub group: Option<u16>,
}

pub(crate) fn retried<P: Provider>(
    transcript: Transcript<P::Hash>,
    request: &Retry,
    shares: Shares<P>,
    offer: OfferData,
) -> State<P> {
    State::WaitServerHello(WaitServerHello {
        prior: Prior::Retried {
            transcript,
            request: RetryParams {
                cipher_suite: request.cipher_suite,
                version: request.version,
                group: request.group,
            },
        },
        shares,
        offer,
    })
}
