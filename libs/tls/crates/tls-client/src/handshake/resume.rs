use alloc::vec::Vec;

use super::{
    Env, MAX_GROUPS, MAX_SUITES, OfferData, Prior, Publics, RetryParams, Shares, State,
    WaitServerHello,
};
use crate::checks::Offer;
use crate::error::Error;
use crate::group::{MAX_KEY_SHARES, NamedGroup};
use crate::messages::{self, ClientHelloFields, KeyShareEntry, MAX_OFFERED_EXTENSIONS};
use crate::provider::Provider;
use crate::transcript::Transcript;
use crate::verify::{self, Authenticator};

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
    crate::codec::copy_prefix(to, from)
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
            shares_at: None,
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

pub(crate) struct Drawn<P: Provider> {
    pub offer: OfferData,
    pub shares: Shares<P>,
    publics: Vec<u8>,
    lens: [usize; MAX_KEY_SHARES],
}

pub(crate) fn draw<P: Provider, V: Authenticator<P>>(
    env: &Env<'_, '_, P, V>,
    cached: Option<NamedGroup>,
) -> Result<Drawn<P>, Error> {
    let (share_groups, n_shares) = super::groups_to_share(env.config, cached)?;
    let offer = super::offer_data(env, share_groups, n_shares)?;
    let mut drawn = Publics::NONE;
    let shares = super::generate_shares(env.p, share_groups, n_shares, &mut drawn)?;
    let publics = joined(&drawn);
    Ok(Drawn {
        offer,
        shares,
        publics,
        lens: drawn.lens,
    })
}

fn joined(drawn: &Publics) -> Vec<u8> {
    let mut publics = Vec::new();
    let mut i = 0;
    // Bound: one pass per drawn share.
    while i < MAX_KEY_SHARES {
        let n = drawn.lens.get(i).copied().unwrap_or_default();
        if let Some(b) = drawn.bytes.get(i) {
            publics.extend_from_slice(b.get(..n).unwrap_or_default());
        }
        i += 1;
    }
    publics
}

impl<P: Provider> Drawn<P> {
    pub(crate) fn entries(&self) -> ([KeyShareEntry<'_>; MAX_KEY_SHARES], usize) {
        let at1 = self.share_len(0);
        let at2 = at1 + self.share_len(1);
        (
            [self.entry(0, 0), self.entry(1, at1), self.entry(2, at2)],
            self.offer.n_shares,
        )
    }

    fn share_len(&self, i: usize) -> usize {
        self.lens.get(i).copied().unwrap_or_default()
    }

    fn entry(&self, i: usize, at: usize) -> KeyShareEntry<'_> {
        KeyShareEntry {
            group: self.offer.share_groups.get(i).copied().unwrap_or_default(),
            key_exchange: self
                .publics
                .get(at..at + self.share_len(i))
                .unwrap_or_default(),
        }
    }
}

pub(crate) fn fields<'a, P: Provider, V>(
    env: &'a Env<'_, '_, P, V>,
    offer: &'a OfferData,
    key_shares: &'a [KeyShareEntry<'a>],
    cookie: Option<&'a [u8]>,
) -> ClientHelloFields<'a> {
    ClientHelloFields {
        random: &offer.random,
        session_id: &offer.session_id,
        cipher_suites: offer.suites.get(..offer.n_suites).unwrap_or_default(),
        server_name: env.server.dns(),
        groups: offer.groups.get(..offer.n_groups).unwrap_or_default(),
        key_shares,
        signature_schemes: &verify::OFFERED_SCHEMES,
        alpn: env.config.alpn,
        cookie,
    }
}

pub(crate) fn note_extensions(offer: &mut OfferData, f: &ClientHelloFields<'_>) {
    let (extensions, n) = messages::offered_extensions(f);
    offer.extensions = extensions;
    offer.n_extensions = n;
}
