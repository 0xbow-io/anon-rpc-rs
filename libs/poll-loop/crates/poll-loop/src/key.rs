use crate::bounds::KEY_BYTES_MAX;
use crate::seam::NetError;

pub(crate) fn check(key: &str) -> Result<(), NetError> {
    let refused = NetError::Storage(std::io::ErrorKind::InvalidInput);
    let length = u32::try_from(key.len()).map_err(|_| refused.clone())?;
    if length == 0 || length > KEY_BYTES_MAX || key.starts_with('.') {
        return Err(refused);
    }
    let allowed = |byte: u8| byte.is_ascii_alphanumeric() || matches!(byte, b'-' | b'_' | b'.');
    if !key.bytes().all(allowed) || key.contains("..") {
        return Err(refused);
    }
    Ok(())
}
