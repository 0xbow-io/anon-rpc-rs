use crate::EntropyError;

pub(crate) fn fill(_bytes: &mut [u8]) -> Result<(), EntropyError> {
    Err(EntropyError::Unsupported)
}
