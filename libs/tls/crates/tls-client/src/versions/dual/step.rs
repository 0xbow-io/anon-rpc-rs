use super::Core;
use crate::error::Error;
use crate::prf::PrfProvider;
use crate::provider::Provider;
use crate::verify::Authenticator;

type StepFn<'c, P, V> = fn(&mut Core<'c, P, V>, &[u8]) -> Result<usize, Error>;

pub(super) struct Step<'c, P: Provider, V>(StepFn<'c, P, V>);

impl<P: PrfProvider, V: Authenticator<P>> Step<'_, P, V> {
    pub(super) fn of() -> Self {
        Self(Core::step)
    }
}

impl<'c, P: Provider, V> Step<'c, P, V> {
    pub(super) fn call(&self, core: &mut Core<'c, P, V>, data: &[u8]) -> Result<usize, Error> {
        (self.0)(core, data)
    }
}
