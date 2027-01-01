use anon_rpc_nox::directory::{self, Directory, Outcome, Times};
use anon_rpc_nox::kind::{Error, Kind};
use anon_rpc_nox::sphinx::DIFFICULTY_MAX;
use anon_rpc_nox::topology::parse_seed;

use crate::members::{
    Member, ProviderLies, REGISTRY, SeedLies, pinned, provider_answer, seed_json,
};

pub const BLOCK: u64 = 342_879_274;
pub const NOW_S: u64 = 1_798_737_558;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Case {
    Honest,
    DishonestSeed,
    Disagree,
    OneDownSame,
    OneDownChanged,
    BothDown,
    StaleSeed,
    FutureSeed,
    CountOff,
    HardWork,
    MemberReplaced,
}

impl Case {
    pub const ALL: [Case; 11] = [
        Case::Honest,
        Case::DishonestSeed,
        Case::Disagree,
        Case::OneDownSame,
        Case::OneDownChanged,
        Case::BothDown,
        Case::StaleSeed,
        Case::FutureSeed,
        Case::CountOff,
        Case::HardWork,
        Case::MemberReplaced,
    ];

    pub fn expected(self) -> Option<Kind> {
        match self {
            Case::Honest | Case::OneDownSame | Case::MemberReplaced => None,
            Case::DishonestSeed | Case::Disagree | Case::CountOff | Case::HardWork => {
                Some(Kind::DirectoryUntrusted)
            }
            Case::OneDownChanged | Case::BothDown => Some(Kind::DirectoryUnavailable),
            Case::StaleSeed => Some(Kind::DirectoryStale),
            Case::FutureSeed => Some(Kind::ClockSkew),
        }
    }
}

pub fn fetch(members: &[Member], case: Case) -> Result<Directory, Error> {
    fetch_at(members, case, NOW_S)
}

pub fn fetch_at(members: &[Member], case: Case, now_s: u64) -> Result<Directory, Error> {
    let mut sorted = members.to_vec();
    sorted.sort_by_key(|member| member.address);
    let members = sorted.as_slice();
    let mut seed_lies = SeedLies::default();
    let mut lies = [ProviderLies::default(); 2];
    let mut snapshot = members.to_vec();
    match case {
        Case::Honest => {}
        Case::DishonestSeed => seed_lies.key_of = Some(3),
        Case::Disagree => lies[1].key_of = Some(2),
        Case::OneDownSame => lies[0].down = true,
        Case::OneDownChanged => {
            lies[1].down = true;
            if let Some(member) = snapshot.get_mut(4) {
                member.key[1] ^= 0x40;
            }
        }
        Case::BothDown => {
            lies[0].down = true;
            lies[1].down = true;
        }
        Case::StaleSeed => seed_lies.stale_by_s = 3_600,
        Case::FutureSeed => seed_lies.future_by_s = 7_200,
        Case::CountOff => {
            lies[0].count_off = true;
            lies[1].count_off = true;
        }
        Case::HardWork => seed_lies.pow_difficulty = Some(DIFFICULTY_MAX + 1),
        Case::MemberReplaced => {
            if let Some(member) = snapshot.get_mut(4) {
                member.address[19] ^= 0x01;
            }
        }
    }
    let body = seed_json(members, BLOCK, now_s, seed_lies);
    let seed = parse_seed(&body)?;
    let asked = |batch: &[u8], members_asked: usize| -> Vec<Outcome> {
        lies.iter()
            .map(|lie| {
                provider_answer(members, BLOCK + 40, batch, *lie)
                    .ok_or(directory::Answer::Unavailable)
                    .and_then(|answer| directory::parse_view(&answer, members_asked))
            })
            .collect()
    };
    let pin = pinned(&snapshot, BLOCK - 1_000);
    let times = Times { unix_s: now_s + 20 };
    let ahead = asked(&directory::batch_body_ahead(&pin), pin.members.len());
    let settled = directory::verify_ahead(&seed, [&ahead[0], &ahead[1]], &pin, &times);
    if let Some(directory) = settled {
        return Ok(directory);
    }
    let views = asked(&directory::batch_body(&REGISTRY, &seed), seed.members.len());
    directory::verify(&seed, [&views[0], &views[1]], &pin, &times)
}
