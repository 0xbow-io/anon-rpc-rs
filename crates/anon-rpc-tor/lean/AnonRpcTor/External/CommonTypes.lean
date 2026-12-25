/-
The external types the shared instances' functions reach, written from the Rust documentation:
- `Ipv6Addr` is its sixteen octets in network order (`Ipv6Addr::octets`), as `Ipv4Addr` is its four.
- `SocketAddrV6` is an `Ipv6Addr`, a port, a flow label and a scope id (`SocketAddrV6::ip`, `port`,
  `flowinfo`, `scope_id`).
- `AddrParseError` is `core::net::parser::AddrParseError(AddrKind)`: which of the six address
  parsers refused the input.
- `ParseIntError` is `core::num::error::ParseIntError { kind: IntErrorKind }`, and `IntErrorKind`
  has `core::num::IntErrorKind`'s five variants.
-/
module
public import Aeneas
public import Ct.Types
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error

namespace anon_rpc_tor

/-- `core::net::parser::AddrKind`, private to std: the parser an `AddrParseError` comes from. -/
inductive core.net.parser.AddrKind where
  | Ip | Ipv4 | Ipv6 | Socket | SocketV4 | SocketV6
deriving DecidableEq, Repr

/-- `core::num::IntErrorKind`: why `from_str` refused an integer. `Empty` is an empty string,
`InvalidDigit` a byte that is not an ASCII digit (a lone sign included), `PosOverflow` and
`NegOverflow` a value past the type's maximum or minimum, and `Zero` a zero for a `NonZero` type,
which the plain integers' `from_str` never gives. -/
inductive core.num.error.IntErrorKind where
  | Empty | InvalidDigit | PosOverflow | NegOverflow | Zero
deriving DecidableEq, Repr

/-- [core::net::ip_addr::Ipv6Addr]: the sixteen octets, most significant first, as
`Ipv6Addr::octets` gives them. -/
@[rust_type "core::net::ip_addr::Ipv6Addr"]
structure core.net.ip_addr.Ipv6Addr where
  octets : Std.Array Std.U8 16#usize
deriving DecidableEq

/-- [core::net::parser::AddrParseError]: the `AddrKind` of the parser that refused the input,
the tuple struct's one field. -/
@[rust_type "core::net::parser::AddrParseError"]
structure core.net.parser.AddrParseError where
  kind : core.net.parser.AddrKind
deriving DecidableEq

/-- [core::net::socket_addr::SocketAddrV6]: an IPv6 address, a port, the flow label and the
scope id, as `ip`, `port`, `flowinfo` and `scope_id` give them. -/
@[rust_type "core::net::socket_addr::SocketAddrV6"]
structure core.net.socket_addr.SocketAddrV6 where
  ip : core.net.ip_addr.Ipv6Addr
  port : Std.U16
  flowinfo : Std.U32
  scope_id : Std.U32
deriving DecidableEq

/-- [core::num::error::ParseIntError]: the error's `kind`, its one field. -/
@[rust_type "core::num::error::ParseIntError"]
structure core.num.error.ParseIntError where
  kind : core.num.error.IntErrorKind
deriving DecidableEq

/-- [core::str::error::Utf8Error]
    Source: '/rustc/library/core/src/str/error.rs', lines 47:0-47:20
    Name pattern: [core::str::error::Utf8Error]
    Visibility: public -/
@[rust_type "core::str::error::Utf8Error"]
structure core.str.error.Utf8Error where
  valid_up_to : Std.Usize
  error_len : Option Std.U8

end anon_rpc_tor
