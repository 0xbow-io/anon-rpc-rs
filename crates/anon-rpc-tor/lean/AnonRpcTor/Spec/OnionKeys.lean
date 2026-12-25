/-
Onion service key blinding, written from rend-spec-v3:

- time periods ("Deriving blinded keys and subcredentials [SUBCRED]" and [TIME-PERIODS],
  `rend-spec/deriving-keys.md`): the period number is the time since the epoch, less the
  rotation offset, divided by the period length; a period of `L` minutes numbered `n` begins
  `n * L * 60 + offset` seconds after the epoch;
- the blinding factor (Appendix A.2, `rend-spec/keyblinding-scheme.md`):
  `h = SHA3_256(BLIND_STRING | A | s | B | N)` with `BLIND_STRING = "Derive temporary signing
  key" | INT_1(0)`, `s` empty for a public key, `B` the base point written as its decimal
  coordinates, and `N = "key-blind" | INT_8(period-number) | INT_8(period_length)`; then
  `h[0] &= 248; h[31] &= 63; h[31] |= 64`, and the blinded key is `A' = h A`. The scalar is
  `h mod l`, as in tor (`ed25519_donna_blind_public_key`, `expand256_modm`) and Arti
  (`tor-llcrypto`, `Scalar::from_bytes_mod_order`); for `A` in the prime-order subgroup that
  is `h A`. `A` decodes as Arti decodes it (`CompressedEdwardsY::decompress`, RFC 8032
  section 5.1.3 without its two canonicity checks: `decodePointLenient?`);
- host names (address-spec section 3): a host is `[onion_address].onion` or
  `[ignored].[onion_address].onion`, so the address is the host's longest suffix with at most
  one dot (`onionName`);
- the subcredential ([SUBCRED]): `N_hs_cred = SHA3_256("credential" | public-identity-key)` and
  `N_hs_subcred = SHA3_256("subcredential" | N_hs_cred | blinded-public-key)`.

The specification's example period (2016-04-13 11:15:01 UTC, one-day periods, a 12-hour
offset, period 16903) is checked below.
-/
import AnonRpcTor.Spec.OnionAddress
import Ecc.Spec.Ed25519

namespace AnonRpcTor.Spec.OnionKeys

open AnonRpcTor.Spec AnonRpcTor.Spec.OnionAddress

/-! ## Time periods -/

/-- The number of the period of `lengthMin` minutes that holds `whenS`, with periods offset by
`offsetS` seconds from the epoch. -/
def periodNum (whenS lengthMin offsetS : Nat) : Nat := (whenS - offsetS) / (lengthMin * 60)

/-- The second the period begins. -/
def periodStart (n lengthMin offsetS : Nat) : Nat := n * lengthMin * 60 + offsetS

example : periodNum 1460546101 1440 (12 * 60 * 60) = 16903 := by decide
example : periodStart 16903 1440 (12 * 60 * 60) = 1460462400 := by decide

theorem periodStart_le (whenS lengthMin offsetS : Nat) (h : offsetS ≤ whenS) :
    periodStart (periodNum whenS lengthMin offsetS) lengthMin offsetS ≤ whenS := by
  unfold periodStart periodNum
  have := Nat.div_mul_le_self (whenS - offsetS) (lengthMin * 60)
  rw [Nat.mul_assoc]; omega

theorem lt_periodEnd (whenS lengthMin offsetS : Nat) (h : offsetS ≤ whenS) (hl : 0 < lengthMin) :
    whenS < periodStart (periodNum whenS lengthMin offsetS + 1) lengthMin offsetS := by
  unfold periodStart periodNum
  have hp : 0 < lengthMin * 60 := by omega
  have := Nat.lt_div_mul_add (a := whenS - offsetS) hp
  rw [Nat.mul_assoc, Nat.add_mul, Nat.one_mul]; omega

/-! ## The blinding factor and the blinded key -/

/-- `"Derive temporary signing key" | INT_1(0)`. -/
def BLIND_STRING : List Nat := ascii "Derive temporary signing key" ++ [0]

/-- The base point as rend-spec writes it. -/
def BASEPOINT : List Nat := ascii ("(15112221349535400772501151409588531511454012693041857206046113283949847762202, " ++
  "46316835694926478169428394003475163141307993866256225615783033603165251855960)")

/-- `N = "key-blind" | INT_8(period-number) | INT_8(period_length)`. -/
def nonce (periodNum periodLen : Nat) : List Nat :=
  ascii "key-blind" ++ beBytes 8 periodNum ++ beBytes 8 periodLen

/-- `h = SHA3_256(BLIND_STRING | A | s | B | N)` for a public key: `s` is empty. -/
def blindingFactor (A : List Nat) (periodNum periodLen : Nat) : List Nat :=
  sha3_256 (BLIND_STRING ++ A ++ BASEPOINT ++ nonce periodNum periodLen)

/-- `h[0] &= 248; h[31] &= 63; h[31] |= 64`. -/
def clamp (h : List Nat) : List Nat :=
  (h.set 0 (h.getD 0 0 &&& 248)).set 31 ((h.getD 31 0 &&& 63) ||| 64)

/-- Little-endian octets as a number. -/
def le (l : List Nat) : Nat := l.foldr (fun x acc => x + 256 * acc) 0

/-- `A' = h A`: the encoding of `[h mod l] A`, or `none` when `A` is not a point. -/
def blindedKey (A : List Nat) (periodNum periodLen : Nat) : Option (List Nat) :=
  match Ecc.Spec.Ed25519.decodePointLenient? (A.map UInt8.ofNat) with
  | none => none
  | some P =>
    let k := le (clamp (blindingFactor A periodNum periodLen)) % Ecc.Spec.Ed25519.L
    some ((Ecc.Spec.Ed25519.encodePoint (Ecc.Spec.Ed25519.curve.smul k P)).map (·.toNat))

/-! ## The subcredential -/

/-- `N_hs_cred = SHA3_256("credential" | public-identity-key)`. -/
def credential (A : List Nat) : List Nat := sha3_256 (ascii "credential" ++ A)

/-- `N_hs_subcred = SHA3_256("subcredential" | N_hs_cred | blinded-public-key)`. -/
def subcredential (A blinded : List Nat) : List Nat :=
  sha3_256 (ascii "subcredential" ++ credential A ++ blinded)

/-! ## Host names -/

/-- The `[onion_address].onion` part of a host, dropping an `[ignored].` prefix: the longest
suffix of the host with at most one dot. -/
def onionName (host : List Nat) : List Nat :=
  host.drop (((List.range (host.length + 1)).find? fun j => (host.drop j).count 46 ≤ 1).getD 0)

example : onionName (ascii "www.abc.onion") = ascii "abc.onion" := by decide
example : onionName (ascii "a.b.abc.onion") = ascii "abc.onion" := by decide
example : onionName (ascii "abc.onion") = ascii "abc.onion" := by decide

end AnonRpcTor.Spec.OnionKeys
