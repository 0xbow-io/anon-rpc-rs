/-
What RFC 7748 §5's `X25519(k, u)` is in the group of Edwards25519: for `u` the octets of the
u-coordinate of a point `P` (`u(P) = (1 + y) / (1 − y)`, §4.1), `X25519(k, u)` is the octets of
`u([decodeScalar25519(k)]P)`. `x25519_base`, which the crate computes by the fixed-base comb on
Edwards25519, is therefore `X25519(k, 9)` (§6.1): the base point `B` has `u(B) = 9`.
-/
import X25519.Proofs.LadderGroup

open Aeneas Aeneas.Std Result

namespace x25519

open _root_.ecc_25519

open Ecc25519 Ecc25519.Edwards Ecc25519.Ladder Ecc.Spec Ecc.Spec.Montgomery Ecc25519.BaseData
  x25519

/-! ## The octet encodings -/

/-- The 32 octets `encodeUCoordinate` writes, as a little-endian integer. -/
theorem leU_digits (v : Nat) :
    ∀ n, leU ((List.range n).map fun i => UInt8.ofNat (v / 2 ^ (8 * i) % 256)) = v % 2 ^ (8 * n)
  | 0 => by simp [leU, Nat.mod_one]
  | n + 1 => by
    rw [List.range_succ, List.map_append, leU_append, leU_digits v n, List.length_map,
      List.length_range]
    show v % 2 ^ (8 * n) + 256 ^ n *
      ((UInt8.ofNat (v / 2 ^ (8 * n) % 256)).toNat + 256 * 0) = v % 2 ^ (8 * (n + 1))
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (a := v / 2 ^ (8 * n) % 256) (Nat.mod_lt _ (by norm_num)),
      show (256 : Nat) = 2 ^ 8 by norm_num, ← pow_mul, show 8 * (n + 1) = 8 * n + 8 by ring,
      pow_add, Nat.mod_mul]
    ring

/-- RFC 7748 §5's `decodeUCoordinate(u, 255)` on any 32 octets. -/
theorem decodeU_list (l : Bytes) (hlen : l.length = 32) :
    decodeUCoordinate 255 l = leU l % 2 ^ 255 := by
  show decodeLittleEndian 255 (l.set 31 (l.getD 31 0 &&& UInt8.ofNat 127)) = _
  rw [decodeLittleEndian_eq _ (by simp [hlen]), leU_split _ (by simp [hlen]), leU_split _ hlen,
    List.take_set_of_le (by omega), List.getD_eq_getElem?_getD, List.getElem?_set_self (by simp [hlen])]
  simp only [Option.getD_some]
  have hA := leU_lt (l.take 31)
  rw [List.length_take, hlen, show min 31 32 = 31 from rfl,
    show (256 : Nat) ^ 31 = 2 ^ 248 by norm_num] at hA
  rw [x25519.mod_split _ _ hA, UInt8.toNat_and, show (UInt8.ofNat 127).toNat = 127 from rfl,
    show (127 : Nat) = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem decodeU_encodeU (w : Ecc.Spec.X25519.F) :
    decodeUCoordinate 255 (encodeUCoordinate 255 w) = w.val := by
  have hw : w.val < 2 ^ 255 := lt_trans w.isLt (by unfold Ecc.Spec.X25519.p; norm_num)
  rw [decodeU_list _ (by unfold encodeUCoordinate; simp)]
  unfold encodeUCoordinate
  rw [show (255 + 7) / 8 = 32 from rfl, leU_digits, Nat.mod_eq_of_lt (b := 2 ^ (8 * 32))
    (lt_trans hw (by norm_num)), Nat.mod_eq_of_lt hw]

/-- The clamped scalar is below `2^255`, so the ladder's 255 steps read all of it. -/
theorem decodeScalar25519_lt (k : Bytes) (hk : k.length = 32) :
    Ecc.Spec.X25519.decodeScalar25519 k < 2 ^ 255 := by
  show decodeLittleEndian 255 ((k.set 0 (k.getD 0 0 &&& 248)).set 31
    ((k.set 0 (k.getD 0 0 &&& 248)).getD 31 0 &&& 127 ||| 64)) < _
  have h0 : (k.set 0 (k.getD 0 0 &&& 248)).length = 32 := by simp [hk]
  generalize k.set 0 (k.getD 0 0 &&& 248) = l at h0 ⊢
  generalize l.getD 31 0 = b
  have hb : ((b &&& 127) ||| 64).toNat < 2 ^ 7 := by
    rw [UInt8.toNat_or, UInt8.toNat_and]
    exact Nat.or_lt_two_pow (lt_of_le_of_lt Nat.and_le_right (by decide)) (by decide)
  have hA := leU_lt ((l.set 31 (b &&& 127 ||| 64)).take 31)
  rw [List.length_take, List.length_set, h0, show min 31 32 = 31 from rfl,
    show (256 : Nat) ^ 31 = 2 ^ 248 by norm_num] at hA
  rw [decodeLittleEndian_eq _ (by simp [h0]), leU_split _ (by simp [h0]),
    List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some]
  have h255 : (2 : Nat) ^ 255 = 2 ^ 248 * 2 ^ 7 := by norm_num
  have := Nat.mul_le_mul_left (2 ^ 248) (Nat.le_of_lt_succ hb)
  rw [h255]
  omega

/-! ## `X25519` on the curve -/

/-- The u-coordinate of `Q` as an element of the specification's field. -/
def uF (Q : Pt) : Ecc.Spec.X25519.F := Fp.ofNat (montU Q).val

theorem uF_val (Q : Pt) : (uF Q).val = (montU Q).val :=
  Nat.mod_eq_of_lt (ZMod.val_lt (montU Q))

theorem zOf_uF (Q : Pt) : zOf (p := Ecc.Spec.X25519.p) (uF Q) = montU Q := by
  unfold uF
  rw [zOf_ofNat]
  exact ZMod.natCast_zmod_val (montU Q)

theorem a24_value :
    zOf (p := Ecc.Spec.X25519.p) Ecc.Spec.X25519.a24 = (121665 : ZMod Ecc.Spec.X25519.p) := by
  show zOf (Fp.ofNat 121665) = _
  rw [zOf_ofNat]
  norm_num

/-- **RFC 7748 §5's X25519 in the group**: for the octets `u` of the u-coordinate of a point `P`
of Edwards25519 and every 32-octet `k`, `X25519(k, u)` is the octets of the u-coordinate of
`[decodeScalar25519(k)]P`. -/
theorem x25519_group (k : Bytes) (hk : k.length = 32) (P : CPt) :
    Ecc.Spec.X25519.x25519 k (encodeUCoordinate 255 (uF P.1)) =
      encodeUCoordinate 255 (uF ((Ecc.Spec.X25519.decodeScalar25519 k) • P).1) := by
  unfold Ecc.Spec.X25519.x25519
  rw [show Ecc.Spec.X25519.bits = 255 from rfl, decodeU_encodeU]
  congr 1
  apply zOf_injective
  rw [zOf_uF, zOf_ladder, a24_value, uF_val, zOf_ofNat,
    show (((montU P.1).val : Nat) : ZMod Ecc.Spec.X25519.p) = montU P.1 from
      ZMod.natCast_zmod_val (montU P.1)]
  have h := rfcLadder_montU d_a24 P 255 (Ecc.Spec.X25519.decodeScalar25519 k)
  rw [Nat.mod_eq_of_lt (decodeScalar25519_lt k hk)] at h
  exact h

/-! ## The base point -/

/-- `u(B) = 9` (RFC 7748 §4.1). -/
theorem montU_base : montU Bpt = 9 := by
  have h : ((10 * Ed25519.gy : Nat) : F) = ((8 : Nat) : F) :=
    cast_eq (by decide +kernel)
  push_cast at h
  have h1 : 1 - (Ed25519.gy : F) ≠ 0 := by
    intro h0
    exact two_ne_zero_F (by linear_combination h + 10 * h0)
  show (1 + (Ed25519.gy : F)) / (1 - (Ed25519.gy : F)) = 9
  rw [div_eq_iff h1]
  linear_combination h

theorem uF_base : uF Bpt = (Fp.ofNat 9 : Ecc.Spec.X25519.F) := by
  apply zOf_injective
  rw [zOf_uF, montU_base, zOf_ofNat]
  show (9 : F) = ((9 : Nat) : F)
  norm_num

/-- **The public key** (RFC 7748 §6.1): for every 32-octet `k`, `x25519_base` returns the octets
of `X25519(k, 9)`. -/
theorem x25519_base_rfc_spec (k : Array Std.U8 32#usize) :
    x25519.x25519_base k ⦃ out => octets out = Ecc.Spec.X25519.x25519Base (octets k) ⦄ := by
  apply WP.spec_mono (x25519_base_spec k)
  intro out hout
  have hlen : (octets k).length = 32 := by simp [octets]
  have hQ : toPt (Ed25519.curve.smul (Ecc.Spec.X25519.decodeScalar25519 (octets k))
      Ed25519.curve.g) = ((Ecc.Spec.X25519.decodeScalar25519 (octets k)) • Bc).1 := by
    rw [smul_spec _ (Bpt_eq ▸ onE_B), ← Bpt_eq, CPt.nsmul_val]
    rfl
  rw [hQ, ← uF_val] at hout
  rw [encodeUCoordinate_eq out _ hout]
  unfold Ecc.Spec.X25519.x25519Base Ecc.Spec.X25519.basePoint
  rw [show Ecc.Spec.X25519.bits = 255 from rfl, ← uF_base]
  exact (x25519_group (octets k) hlen Bc).symm

end x25519
