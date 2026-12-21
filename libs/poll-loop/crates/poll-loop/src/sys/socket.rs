use core::ffi::{c_int, c_void};
use std::io;
use std::net::{SocketAddr, TcpStream};
use std::os::fd::{AsRawFd, FromRawFd, OwnedFd};

const SOCK_STREAM: c_int = 1;
const AF_INET: u8 = 2;
const EINTR: i32 = 4;
#[cfg(target_vendor = "apple")]
const AF_INET6: u8 = 30;
#[cfg(target_vendor = "apple")]
const EINPROGRESS: i32 = 36;
#[cfg(target_vendor = "apple")]
const SOCKET_FLAGS: c_int = 0;
#[cfg(not(target_vendor = "apple"))]
const AF_INET6: u8 = 10;
#[cfg(not(target_vendor = "apple"))]
const EINPROGRESS: i32 = 115;
#[cfg(not(target_vendor = "apple"))]
const SOCKET_FLAGS: c_int = 0o4_000 | 0o2_000_000;

#[cfg(target_vendor = "apple")]
#[repr(C)]
struct Inet {
    length: u8,
    family: u8,
    port: [u8; 2],
    address: [u8; 4],
    zero: [u8; 8],
}

#[cfg(target_vendor = "apple")]
#[repr(C)]
struct Inet6 {
    length: u8,
    family: u8,
    port: [u8; 2],
    flow: u32,
    address: [u8; 16],
    scope: u32,
}

#[cfg(not(target_vendor = "apple"))]
#[repr(C)]
struct Inet {
    family: u16,
    port: [u8; 2],
    address: [u8; 4],
    zero: [u8; 8],
}

#[cfg(not(target_vendor = "apple"))]
#[repr(C)]
struct Inet6 {
    family: u16,
    port: [u8; 2],
    flow: u32,
    address: [u8; 16],
    scope: u32,
}

#[cfg(kani)]
#[cfg(target_vendor = "apple")]
use crate::proofs::system::{fcntl, setsockopt};
#[cfg(kani)]
use crate::proofs::system::{connect, socket};

#[cfg(not(kani))]
unsafe extern "C" {
    fn socket(domain: c_int, kind: c_int, protocol: c_int) -> c_int;
    fn connect(fd: c_int, address: *const c_void, length: u32) -> c_int;
    #[cfg(target_vendor = "apple")]
    fn fcntl(fd: c_int, command: c_int, argument: c_int) -> c_int;
    #[cfg(target_vendor = "apple")]
    fn setsockopt(
        fd: c_int,
        level: c_int,
        name: c_int,
        value: *const c_void,
        length: u32,
    ) -> c_int;
}

#[cfg(not(kani))]
fn os_error() -> io::Error {
    io::Error::last_os_error()
}

#[cfg(kani)]
fn os_error() -> io::Error {
    io::Error::from(io::ErrorKind::Other)
}

fn checked(result: c_int) -> io::Result<c_int> {
    if result < 0 {
        return Err(os_error());
    }
    Ok(result)
}

#[cfg(target_vendor = "apple")]
pub(crate) fn guard(fd: c_int) -> io::Result<()> {
    const F_SETFD: c_int = 2;
    const FD_CLOEXEC: c_int = 1;
    const SOL_SOCKET: c_int = 0xffff;
    const SO_NOSIGPIPE: c_int = 0x1022;
    // SAFETY: `fcntl` with `F_SETFD` reads only its integer arguments.
    checked(unsafe { fcntl(fd, F_SETFD, FD_CLOEXEC) })?;
    let on: c_int = 1;
    let length = u32::try_from(size_of::<c_int>()).map_err(|_| io::ErrorKind::InvalidInput)?;
    // SAFETY: `on` is a live `int` of `length` bytes, which the call only reads.
    let set = unsafe { setsockopt(fd, SOL_SOCKET, SO_NOSIGPIPE, (&raw const on).cast(), length) };
    checked(set).map(drop)
}

#[cfg(target_vendor = "apple")]
fn prepare(stream: &TcpStream) -> io::Result<()> {
    guard(stream.as_raw_fd())?;
    stream.set_nonblocking(true)
}

#[cfg(not(target_vendor = "apple"))]
#[expect(
    clippy::unnecessary_wraps,
    reason = "one signature for both systems: Apple's socket needs three calls that can fail"
)]
fn prepare(_stream: &TcpStream) -> io::Result<()> {
    Ok(())
}

pub(crate) fn start(fd: c_int, address: SocketAddr) -> c_int {
    let port = address.port().to_be_bytes();
    match address {
        SocketAddr::V4(v4) => {
            let inet = Inet {
                #[cfg(target_vendor = "apple")]
                length: 16,
                #[cfg(target_vendor = "apple")]
                family: AF_INET,
                #[cfg(not(target_vendor = "apple"))]
                family: u16::from(AF_INET),
                port,
                address: v4.ip().octets(),
                zero: [0; 8],
            };
            let length = u32::try_from(size_of::<Inet>()).unwrap_or(0);
            // SAFETY: `inet` is a live `struct sockaddr_in` of `length` bytes, read during the call.
            unsafe { connect(fd, (&raw const inet).cast(), length) }
        }
        SocketAddr::V6(v6) => {
            let inet = Inet6 {
                #[cfg(target_vendor = "apple")]
                length: 28,
                #[cfg(target_vendor = "apple")]
                family: AF_INET6,
                #[cfg(not(target_vendor = "apple"))]
                family: u16::from(AF_INET6),
                port,
                flow: v6.flowinfo().to_be(),
                address: v6.ip().octets(),
                scope: v6.scope_id(),
            };
            let length = u32::try_from(size_of::<Inet6>()).unwrap_or(0);
            // SAFETY: `inet` is a live `struct sockaddr_in6` of `length` bytes, read during the call.
            unsafe { connect(fd, (&raw const inet).cast(), length) }
        }
    }
}

pub(crate) fn open_socket(domain: c_int) -> io::Result<OwnedFd> {
    // SAFETY: `socket` reads only its three integer arguments and returns a descriptor or -1.
    let raw = checked(unsafe { socket(domain, SOCK_STREAM | SOCKET_FLAGS, 0) })?;
    // SAFETY: `raw` is a fresh descriptor that nothing else owns.
    Ok(unsafe { OwnedFd::from_raw_fd(raw) })
}

pub(crate) fn open_stream(address: SocketAddr) -> io::Result<(TcpStream, bool)> {
    let domain = c_int::from(match address {
        SocketAddr::V4(_) => AF_INET,
        SocketAddr::V6(_) => AF_INET6,
    });
    let stream = TcpStream::from(open_socket(domain)?);
    prepare(&stream)?;
    if start(stream.as_raw_fd(), address) == 0 {
        return Ok((stream, false));
    }
    let error = os_error();
    match error.raw_os_error() {
        Some(EINPROGRESS | EINTR) => Ok((stream, true)),
        _ => Err(error),
    }
}
