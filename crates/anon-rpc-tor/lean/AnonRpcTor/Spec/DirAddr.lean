/-
A router status entry's `a` item (dir-spec consensus-formats.md, item `a`, "as for `or-address`";
server-descriptor-format.md, item `or-address`): `"a" SP ADDRESS ":" PORT`, any number of times,
with `ADDRESS` an IPv4 address as a dotted quad or an IPv6 address in square brackets.

The address texts are RFC 3986 §3.2.2's (`IPv4address`, `dec-octet`, `IPv6address`, `h16`,
`ls32`), which state RFC 4291 §2.2's text forms: `Ipv4Text`, `GroupsText` and `Ipv6Text`.

The client reads the item as Arti 0.49 does (tor-netdoc's `a` line, `std`'s `SocketAddr` parser):
- the address is the item's first argument, read whole;
- `PORT` is decimal digits worth at most 65535, leading zeros allowed. dir-spec asks for 1 to
  65535; Arti takes 0 as well;
- an IPv6 address may carry a zone, `%` and a decimal number worth at most `u32::MAX`, inside the
  brackets (RFC 4007 §11, numeric zones), as Arti takes it;
- at most `addressesMax` items.
-/
import AnonRpcTor.Spec.DirWeight

namespace AnonRpcTor.Spec.Netdoc

/-- RFC 3986's `dec-octet`: `DIGIT / %x31-39 DIGIT / "1" 2DIGIT / "2" %x30-34 DIGIT /
"25" %x30-35`. -/
def DecOctet (p : List Nat) : Prop :=
  (∃ a, p = [a] ∧ 0x30 ≤ a ∧ a ≤ 0x39) ∨
  (∃ a b, p = [a, b] ∧ 0x31 ≤ a ∧ a ≤ 0x39 ∧ 0x30 ≤ b ∧ b ≤ 0x39) ∨
  (∃ b c, p = [0x31, b, c] ∧ 0x30 ≤ b ∧ b ≤ 0x39 ∧ 0x30 ≤ c ∧ c ≤ 0x39) ∨
  (∃ b c, p = [0x32, b, c] ∧ 0x30 ≤ b ∧ b ≤ 0x34 ∧ 0x30 ≤ c ∧ c ≤ 0x39) ∨
  (∃ c, p = [0x32, 0x35, c] ∧ 0x30 ≤ c ∧ c ≤ 0x35)

/-- RFC 3986's `IPv4address`: `dec-octet "." dec-octet "." dec-octet "." dec-octet`, and the
octets it writes. -/
def Ipv4Text (p : List Nat) (o : Nat × Nat × Nat × Nat) : Prop :=
  ∃ a b c d, p = a ++ [0x2E] ++ b ++ [0x2E] ++ c ++ [0x2E] ++ d ∧
    DecOctet a ∧ DecOctet b ∧ DecOctet c ∧ DecOctet d ∧
    o = (digitsVal a, digitsVal b, digitsVal c, digitsVal d)

/-- RFC 5234's `HEXDIG`, which RFC 3986 takes with either case of letter. -/
def isHex (b : Nat) : Bool :=
  (0x30 ≤ b && b ≤ 0x39) || (0x41 ≤ b && b ≤ 0x46) || (0x61 ≤ b && b ≤ 0x66)

/-- A hex digit's value. -/
def hexVal (b : Nat) : Nat :=
  if b ≤ 0x39 then b - 0x30 else if b ≤ 0x46 then b - 0x37 else b - 0x57

/-- The value of a string of hex digits, most significant first. -/
def hexDigitsVal (l : List Nat) : Nat := l.foldl (fun acc d => acc * 16 + hexVal d) 0

/-- RFC 3986's `h16`: one to four hex digits, and the 16-bit group they write. -/
def H16 (p : List Nat) (g : Nat) : Prop :=
  p ≠ [] ∧ p.length ≤ 4 ∧ p.all isHex = true ∧ g = hexDigitsVal p

/-- `:`-separated groups, and the 16-bit groups they write: `h16`s, the last of which may be an
IPv4 address (RFC 3986's `ls32`), two groups, when `v4` allows it. -/
inductive GroupsText : Bool → List Nat → List Nat → Prop
  | h16 {v p g} : H16 p g → GroupsText v p [g]
  | ipv4 {p a b c d} : Ipv4Text p (a, b, c, d) → GroupsText true p [a * 256 + b, c * 256 + d]
  | cons {v p g s gs} : H16 p g → GroupsText v s gs → GroupsText v (p ++ [0x3A] ++ s) (g :: gs)

/-- RFC 3986's `IPv6address`, and the eight 16-bit groups it writes: eight groups, or at most
seven around one `::` that stands for the zero groups between, the IPv4 form only at the end. -/
def Ipv6Text (p : List Nat) (gs : List Nat) : Prop :=
  (GroupsText true p gs ∧ gs.length = 8) ∨
  ∃ h t hs ts, p = h ++ [0x3A, 0x3A] ++ t ∧
    (h = [] ∧ hs = [] ∨ GroupsText false h hs) ∧ (t = [] ∧ ts = [] ∨ GroupsText true t ts) ∧
    hs.length + ts.length ≤ 7 ∧ gs = hs ++ List.replicate (8 - hs.length - ts.length) 0 ++ ts

/-- A decimal number of any number of digits worth at most `max`. -/
def DecText (max : Nat) (p : List Nat) (n : Nat) : Prop :=
  p ≠ [] ∧ p.all isDigit = true ∧ n = digitsVal p ∧ n ≤ max

/-- An address and port as the client reads it. -/
inductive SockVal
  | v4 (o : Nat × Nat × Nat × Nat) (port : Nat)
  | v6 (gs : List Nat) (zone port : Nat)

/-- An `a` item's argument: `IPv4address ":" PORT`, or `"[" IPv6address [ "%" zone ] "]" ":"
PORT`. -/
inductive SockText : List Nat → SockVal → Prop
  | v4 {a p o port} : Ipv4Text a o → DecText 65535 p port → SockText (a ++ [0x3A] ++ p) (.v4 o port)
  | v6 {a p gs port} : Ipv6Text a gs → DecText 65535 p port →
      SockText ([0x5B] ++ a ++ [0x5D, 0x3A] ++ p) (.v6 gs 0 port)
  | v6Zone {a z p gs zone port} : Ipv6Text a gs → DecText 4294967295 z zone →
      DecText 65535 p port →
      SockText ([0x5B] ++ a ++ [0x25] ++ z ++ [0x5D, 0x3A] ++ p) (.v6 gs zone port)

/-- The most `a` items an entry keeps (Arti's limit). -/
def addressesMax : Nat := 64

example : Ipv4Text (ascii "10.0.255.1") (10, 0, 255, 1) :=
  ⟨ascii "10", ascii "0", ascii "255", ascii "1", by decide,
    Or.inr (Or.inl ⟨0x31, 0x30, rfl, by omega⟩), Or.inl ⟨0x30, rfl, by omega⟩,
    Or.inr (Or.inr (Or.inr (Or.inr ⟨0x35, rfl, by omega⟩))), Or.inl ⟨0x31, rfl, by omega⟩,
    by decide⟩

example : ¬ DecOctet (ascii "01") := by
  rintro (⟨a, h, -⟩ | ⟨a, b, h, h1, -⟩ | ⟨b, c, h, -⟩ | ⟨b, c, h, -⟩ | ⟨c, h, -⟩) <;>
    simp [ascii] at h <;> omega

example : Ipv6Text (ascii "::1") ([0, 0, 0, 0, 0, 0, 0, 1]) :=
  Or.inr ⟨[], ascii "1", [], [1], by decide, Or.inl ⟨rfl, rfl⟩,
    Or.inr (.h16 ⟨by decide, by decide, by decide, by decide⟩), by decide, by decide⟩

end AnonRpcTor.Spec.Netdoc
