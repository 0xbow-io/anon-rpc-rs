/-
The types the extraction leaves external, written from the Rust documentation. `check.sh` fails
when the extraction needs any other.
- `Ipv4Addr` and `Ipv6Addr` are their four and sixteen octets in network order (`octets`).
- `SocketAddrV4` is an `Ipv4Addr` and a port; `SocketAddrV6` is an `Ipv6Addr`, a port, a flow
  label and a scope id (`ip`, `port`, `flowinfo`, `scope_id`).
- `VecDeque<T, A>` is a growable ring buffer; its contents front to back are a list, kept within
  `usize` like Aeneas's `Vec`. The allocator holds no element state, so the model drops it.
- `x25519::unclamped::ClampedChain` is x25519's own extraction's (`X25519.Types`), so its
  theorems apply.
- `rng::Drbg` is the crate's deterministic generator. `check.sh` keeps the `rng` module opaque,
  because its state is ChaCha20 output from another crate, so the type is declared here without
  its fields: a proof about a caller can't depend on what the generator holds.
-/
module
public import Aeneas
public import X25519.Types
@[expose] public section
open Aeneas Aeneas.Std Result

namespace anon_rpc_nym

/-- [core::net::ip_addr::Ipv4Addr]: the four octets, most significant first. -/
@[rust_type "core::net::ip_addr::Ipv4Addr"]
structure core.net.ip_addr.Ipv4Addr where
  bytes : Std.Array Std.U8 4#usize

/-- [core::net::ip_addr::Ipv6Addr]: the sixteen octets, most significant first. -/
@[rust_type "core::net::ip_addr::Ipv6Addr"]
structure core.net.ip_addr.Ipv6Addr where
  bytes : Std.Array Std.U8 16#usize

/-- [core::net::socket_addr::SocketAddrV4]: an IPv4 address and a port. -/
@[rust_type "core::net::socket_addr::SocketAddrV4"]
structure core.net.socket_addr.SocketAddrV4 where
  address : core.net.ip_addr.Ipv4Addr
  portNumber : Std.U16

/-- [core::net::socket_addr::SocketAddrV6]: an IPv6 address, a port, a flow label and a scope
id. -/
@[rust_type "core::net::socket_addr::SocketAddrV6"]
structure core.net.socket_addr.SocketAddrV6 where
  address : core.net.ip_addr.Ipv6Addr
  portNumber : Std.U16
  flowLabel : Std.U32
  scopeId : Std.U32

/-- [alloc::collections::vec_deque::VecDeque]: the queue's elements, front first. -/
@[rust_type "alloc::collections::vec_deque::VecDeque"]
def alloc.collections.vec_deque.VecDeque (T : Type u) (_A : Type v) : Type u :=
  { l : List T // l.length ≤ Std.Usize.max }

/-- [x25519::unclamped::ClampedChain]: x25519's own. -/
@[rust_type "x25519::unclamped::ClampedChain"]
abbrev x25519.unclamped.ClampedChain : Type := _root_.x25519.unclamped.ClampedChain

/-- [anon_rpc_nym::rng::Drbg]: the generator, its state hidden. -/
@[rust_type "anon_rpc_nym::rng::Drbg"]
opaque rng.Drbg : Type

end anon_rpc_nym
