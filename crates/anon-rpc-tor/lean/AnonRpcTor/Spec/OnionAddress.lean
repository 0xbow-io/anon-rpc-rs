/-
Onion service addresses, written from rend-spec-v3 "Encoding onion addresses [ONIONADDRESS]"
(`rend-spec/encoding-onion-addresses.md`, section 6 of the single-file rend-spec-v3):

- `onion_address = base32(PUBKEY | CHECKSUM | VERSION) + ".onion"`;
- `CHECKSUM = SHA3_256(".onion checksum" | PUBKEY | VERSION)[:2]`, SHA3-256 being FIPS 202
  section 6.1;
- `VERSION` is the one byte `0x03`; `PUBKEY` is the 32-byte ed25519 master identity key.

base32 is RFC 4648 section 6 with the alphabet `a-z2-7`: each 40-bit group of input, read most
significant bit first, becomes 8 symbols of 5 bits. The 35 octets make 7 groups and 56 symbols,
with no padding. Host names compare without regard to ASCII case (RFC 4343 section 3), so
`parse` decodes a symbol in either case and a suffix in any case.

`parse` is the decoding: it gives the key of a host that is an onion address (`parse_ok_iff` in
`Proofs.OnionAddress`), and refuses any other host with the first of: no `.onion` suffix, a dot
in the label (a subdomain), a symbol outside the alphabet, a label that isn't 56 symbols, a
version other than 3, and a checksum that doesn't match.

The spec's three example addresses are checked below: each decodes to a key whose address is the
example itself, so their checksums and versions are what the formula gives.
-/
import Keccak.Spec.Bytes
import AnonRpcTor.Spec.Octets

namespace AnonRpcTor.Spec.OnionAddress

open AnonRpcTor.Spec

/-- `VERSION`. -/
def VERSION : Nat := 3

/-- The octets of an ASCII string. -/
def ascii (s : String) : List Nat := s.toUTF8.data.toList.map (·.toNat)

/-- `".onion"`. -/
def SUFFIX : List Nat := ascii ".onion"

/-- SHA3-256 (FIPS 202 section 6.1) on octets. -/
def sha3_256 (m : List Nat) : List Nat :=
  (Keccak.Spec.Bytes.sha3_256 ⟨(m.map UInt8.ofNat).toArray⟩).data.toList.map (·.toNat)

/-- `CHECKSUM = SHA3_256(".onion checksum" | PUBKEY | VERSION)[:2]`. -/
def checksum (pk : List Nat) : List Nat :=
  (sha3_256 (ascii ".onion checksum" ++ pk ++ [VERSION])).take 2

/-- RFC 4648 section 6's alphabet, lower case. -/
def ALPHABET : List Nat := ascii "abcdefghijklmnopqrstuvwxyz234567"

/-- The `n` base-32 digits of `v` modulo `32 ^ n`, most significant first. -/
def digits32 : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, v => digits32 n (v / 32) ++ [v % 32]

/-- The number base-32 digits spell, most significant first. -/
def be32 (l : List Nat) : Nat := l.foldl (fun a x => 32 * a + x) 0

/-- The 5-octet group `g` of `bs`. -/
def group (bs : List Nat) (g : Nat) : List Nat := (bs.drop (5 * g)).take 5

/-- base32 of octets whose length is a multiple of 5: each 40-bit group as 8 symbols. -/
def base32 (bs : List Nat) : List Nat :=
  (List.range (bs.length / 5)).flatMap fun g =>
    (digits32 8 (be (group bs g))).map fun d => ALPHABET.getD d 0

/-- `onion_address`: the address of a 32-octet public key. -/
def address (pk : List Nat) : List Nat := base32 (pk ++ checksum pk ++ [VERSION]) ++ SUFFIX

/-- ASCII lower case. -/
def lower (c : Nat) : Nat := if 65 ≤ c ∧ c ≤ 90 then c + 32 else c

/-- The value of a base32 symbol in either case, or `none` outside the alphabet. -/
def symbol (c : Nat) : Option Nat :=
  if (ALPHABET.idxOf (lower c)) < 32 then some (ALPHABET.idxOf (lower c)) else none

/-- The 8-symbol group `g` of a label. -/
def symbols (label : List Nat) (g : Nat) : List Nat := (label.drop (8 * g)).take 8

/-- The 35 octets that 56 symbol values carry: each group of 8 values as 5 octets. -/
def decode (vs : List Nat) : List Nat :=
  (List.range 7).flatMap fun g => beBytes 5 (be32 (symbols vs g))

/-- Why a host isn't an onion address. -/
inductive Refusal where
  | notOnion
  | subdomain
  | base32
  | length
  | version (v : Nat)
  | checksum
  deriving DecidableEq, Repr

/-- The key of an onion address, or the first check the host fails. -/
def parse (host : List Nat) : Except Refusal (List Nat) :=
  if host.length < SUFFIX.length ∨
      (host.drop (host.length - SUFFIX.length)).map lower ≠ SUFFIX then .error .notOnion
  else
    let label := host.take (host.length - SUFFIX.length)
    if 46 ∈ label then .error .subdomain
    else match label.mapM symbol with
      | none => .error .base32
      | some vs =>
        if vs.length ≠ 56 then .error .length
        else
          let bytes := decode vs
          let pk := bytes.take 32
          if bytes.getD 34 0 ≠ VERSION then .error (.version (bytes.getD 34 0))
          else if (bytes.drop 32).take 2 ≠ checksum pk then .error .checksum
          else .ok pk

/-! ## The examples -/

/-- rend-spec's example addresses. -/
def examples : List (List Nat) :=
  [ascii "pg6mmjiyjmcrsslvykfwnntlaru7p5svn6y2ymmju6nubxndf4pscryd.onion",
   ascii "sp3k262uwy4r2k3ycr5awluarykdpag6a7y33jxop4cs2lu5uz5sseqd.onion",
   ascii "xa4r2iadxm55fbnqgwwi5mymqdcofiu3w6rpbtqn7b2dyn7mgwj64jyd.onion"]

/-- A result as a comparable value. -/
def view : Except Refusal (List Nat) → Option Refusal × List Nat
  | .ok k => (none, k)
  | .error e => (some e, [])

#guard examples.all fun host =>
  match parse host with
  | .ok pk => pk.length == 32 && address pk == host
  | .error _ => false

#guard examples.all fun host => view (parse (host.map fun c => if c = 97 then 65 else c)) ==
  view (parse host)

-- One symbol changed breaks the checksum.
#guard examples.all fun host => view (parse (host.set 3 (if host.getD 3 0 = 97 then 98 else 97))) ==
  (some .checksum, [])

#guard view (parse (ascii "x.pg6mmjiyjmcrsslvykfwnntlaru7p5svn6y2ymmju6nubxndf4pscryd.onion")) ==
  (some .subdomain, [])
#guard view (parse (ascii "pg6mmjiyjmcrsslvykfwnntlaru7p5svn6y2ymmju6nubxndf4pscryd.com")) ==
  (some .notOnion, [])
#guard view (parse (ascii "pg6mmjiyjmcrsslvykfwnntlaru7p5svn6y2ymmju6nubxndf4pscry.onion")) ==
  (some .length, [])
#guard view (parse (ascii "pg6mmjiyjmcrsslvykfwnntlaru7p5svn6y2ymmju6nubxndf4pscry1.onion")) ==
  (some .base32, [])

end AnonRpcTor.Spec.OnionAddress
