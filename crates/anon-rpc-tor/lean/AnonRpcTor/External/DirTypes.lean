/-
The external types the dir group's functions reach, written from the Rust documentation:
- `BTreeSet<T>` is an ordered set: its values in ascending order under `T`'s `Ord`, each once.
  `elems` holds them; the functions of `External/Dir.lean` keep the order.
- `Ipv4Addr` is its four octets in network order (`Ipv4Addr::octets`).
- `SocketAddrV4` is an `Ipv4Addr` and a port (`SocketAddrV4::ip`, `SocketAddrV4::port`).
-/
module
public import Aeneas
public import Ct.Types
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error

namespace anon_rpc_tor

/-- [alloc::collections::btree::set::BTreeSet]: the values in ascending order, each once. -/
@[rust_type "alloc::collections::btree::set::BTreeSet"]
structure alloc.collections.btree.set.BTreeSet (T : Type _) (A : Type _) where
  elems : List T

/-- [core::net::ip_addr::Ipv4Addr]: the four octets, most significant first. -/
@[rust_type "core::net::ip_addr::Ipv4Addr"]
structure core.net.ip_addr.Ipv4Addr where
  octets : Std.Array Std.U8 4#usize

/-- [core::net::socket_addr::SocketAddrV4]: an IPv4 address and a port. -/
@[rust_type "core::net::socket_addr::SocketAddrV4"]
structure core.net.socket_addr.SocketAddrV4 where
  ip : core.net.ip_addr.Ipv4Addr
  port : Std.U16

end anon_rpc_tor
