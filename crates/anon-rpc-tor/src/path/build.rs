use crate::path::relay::RelayIds;
use crate::path::select::{Directory, Exclusion, Selector, SubnetConfig, TargetPort, Usage};
use crate::path::vanguard::VanguardSet;
use crate::rng::{Drbg, RetriesExhausted};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PathError {
    UnlistedGuard,
    NoExit,
    NoMiddle,
    VanguardsEmpty,
    NoVanguard,
    RetriesExhausted,
}

impl From<RetriesExhausted> for PathError {
    fn from(RetriesExhausted: RetriesExhausted) -> Self {
        Self::RetriesExhausted
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExitRequest<'p> {
    Ports(&'p [TargetPort]),
    Any,
    TimeoutTesting,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HsTerminal {
    Intermediate,
    RendPoint,
}

pub fn hs_intermediate_usage() -> Usage<'static> {
    Usage::middle(Some(&Usage::intro_point()))
}

pub(crate) fn hs_terminal_usage(terminal: HsTerminal) -> Usage<'static> {
    match terminal {
        HsTerminal::Intermediate => hs_intermediate_usage(),
        HsTerminal::RendPoint => Usage::rend_point(),
    }
}

fn ids_of(dir: &Directory<'_>, index: usize) -> Result<RelayIds, PathError> {
    dir.relay(index)
        .and_then(crate::path::relay::Relay::ids)
        .ok_or(PathError::UnlistedGuard)
}

fn assert_unique(dir: &Directory<'_>, hops: &[usize]) {
    for (position, &a) in hops.iter().enumerate() {
        for &b in hops.iter().skip(position + 1) {
            let (Ok(a), Ok(b)) = (ids_of(dir, a), ids_of(dir, b)) else {
                continue;
            };
            assert_ne!(a.ed25519, b.ed25519);
            assert_ne!(a.rsa, b.rsa);
        }
    }
}

fn target_exclusion(target: Option<RelayIds>) -> Exclusion {
    target.map_or_else(Exclusion::none, |ids| Exclusion::identities([ids]))
}

pub fn exit_path(
    rng: &mut Drbg,
    dir: &Directory<'_>,
    guard: usize,
    request: ExitRequest<'_>,
) -> Result<[usize; 3], PathError> {
    let mut selector = match request {
        ExitRequest::Ports(ports) => {
            Selector::new(Usage::exit_to_all_ports(ports), Exclusion::none())
        }
        ExitRequest::Any | ExitRequest::TimeoutTesting => {
            Selector::new(Usage::any_exit(), Exclusion::none())
        }
    };
    if request == ExitRequest::TimeoutTesting {
        selector.mark_usage_flexible();
    }
    three_hop(rng, dir, guard, selector, None)
}

fn three_hop(
    rng: &mut Drbg,
    dir: &Directory<'_>,
    guard: usize,
    mut last: Selector<'_>,
    target: Option<RelayIds>,
) -> Result<[usize; 3], PathError> {
    ids_of(dir, guard)?;
    let use_family_ids = dir.params().use_family_ids;
    let guard_family = Exclusion::same_family(&[guard], SubnetConfig::DEFAULT, use_family_ids);
    let mut exclusion = guard_family.clone();
    exclusion.extend(&target_exclusion(target));
    last.push_exclusion(exclusion);
    let exit = last.select_relay(rng, dir)?.ok_or(PathError::NoExit)?;
    let mut middle_exclusion =
        Exclusion::same_family(&[exit], SubnetConfig::DEFAULT, use_family_ids);
    middle_exclusion.extend(&guard_family);
    middle_exclusion.extend(&target_exclusion(target));
    let middle_usage = Usage::middle(Some(last.usage()));
    let middle = Selector::new(middle_usage, middle_exclusion)
        .select_relay(rng, dir)?
        .ok_or(PathError::NoMiddle)?;
    let hops = [guard, middle, exit];
    assert_unique(dir, &hops);
    Ok(hops)
}

pub fn hs_path(
    rng: &mut Drbg,
    dir: &Directory<'_>,
    guard: usize,
    vanguards: Option<&VanguardSet>,
    terminal: HsTerminal,
    target: Option<RelayIds>,
) -> Result<[usize; 3], PathError> {
    let Some(vanguards) = vanguards else {
        let last = Selector::new(hs_terminal_usage(terminal), Exclusion::none());
        return three_hop(rng, dir, guard, last, target);
    };
    let guard_ids = ids_of(dir, guard)?;
    if vanguards.is_empty() {
        return Err(PathError::VanguardsEmpty);
    }
    let mut l2_selector = Selector::new(hs_intermediate_usage(), target_exclusion(target));
    l2_selector.push_exclusion(Exclusion::identities([guard_ids]));
    let l2 = vanguards
        .pick(rng, dir, &l2_selector)
        .ok_or(PathError::NoVanguard)?;
    let l2_ids = ids_of(dir, l2)?;
    let mut middle_selector = Selector::new(hs_terminal_usage(terminal), target_exclusion(target));
    middle_selector.push_exclusion(Exclusion::identities([l2_ids, guard_ids]));
    let middle = middle_selector
        .select_relay(rng, dir)?
        .ok_or(PathError::NoMiddle)?;
    let hops = [guard, l2, middle];
    assert_unique(dir, &hops);
    Ok(hops)
}
