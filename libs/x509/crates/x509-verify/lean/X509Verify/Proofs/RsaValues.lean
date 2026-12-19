import X509Verify.Proofs.Decoded
import RsaVerify.Proofs.X509

/-!
# rsa-verify's values and this package's

rsa-verify's proofs read identifiers and integers from their contents octets with their own
functions. On contents octets that DER accepts, those give the specification's arcs and integers.
-/

open Aeneas Aeneas.Std Result
open x509_verify
open X509.Spec X509.Spec.Der

namespace X509Verify

/-! ## Octets -/

theorem oct_eq (l : List Std.U8) : RsaVerify.oct l = toByteArray (bytes l) := by
  have : l.map Sha2Hmac.w8 = bytes l :=
    List.map_congr_left fun b _ => UInt8.toNat_inj.mp (by rw [Sha2Hmac.w8_toNat, byte_toNat])
  rw [RsaVerify.oct, this]; rfl

theorem vals_eq (l : List Std.U8) : l.map (·.val) = (bytes l).map (·.toNat) := by
  simp [bytes, Function.comp_def]

/-! ## Object identifiers -/

theorem subIds_of_subs : ∀ (l : Bytes) (acc : Option Nat) (vs : List Nat),
    subs acc l = .ok vs → RsaVerify.subIds (l.map (·.toNat)) (acc.getD 0) = vs
  | [], none, vs, h => by rw [subs_nil_none] at h; cases h; rfl
  | [], some a, vs, h => by rw [subs_nil_some] at h; cases h
  | b :: l, acc, vs, h => by
    have h256 := b.toNat_lt
    rw [List.map_cons, RsaVerify.subIds]
    rcases (subs_cons_ok h).2 with ⟨hb, h⟩ | ⟨hb, vs', hr, rfl⟩
    · rw [ite_eq_right (by omega)]
      have := subIds_of_subs l _ vs h
      rw [Option.getD_some] at this
      rw [← this, show acc.getD 0 * 128 + (b.toNat - 128) = 128 * acc.getD 0 + b.toNat % 128 by omega]
    · have := subIds_of_subs l none vs' hr
      rw [Option.getD_none] at this
      rw [ite_eq_left hb, this,
        show acc.getD 0 * 128 + b.toNat = 128 * acc.getD 0 + b.toNat % 128 by omega]

theorem subIdOctets_high : ∀ (n : Nat), n ≠ 0 →
    RsaVerify.subIdOctets n 128 = (encHigh n).map (·.toNat) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have hb : (UInt8.ofNat (128 + n % 128)).toNat = 128 + n % 128 := by
      rw [UInt8.toNat_ofNat']; omega
    rw [encHigh, dite_eq_right hn, List.map_append, List.map_singleton, hb]
    by_cases h : n < 128
    · rw [RsaVerify.subIdOctets_lt _ _ h, show n / 128 = 0 by omega, encHigh, dite_eq_left rfl]
      simp; omega
    · rw [RsaVerify.subIdOctets_ge _ _ (by omega), ih (n / 128) (by omega) (by omega)]
      congr 2; omega

theorem subIdOctets_eq (n : Nat) : RsaVerify.subIdOctets n = (encSub n).map (·.toNat) := by
  have hb : (UInt8.ofNat (n % 128)).toNat = n % 128 := by rw [UInt8.toNat_ofNat']; omega
  rw [encSub, List.map_append, List.map_singleton, hb]
  by_cases h : n < 128
  · rw [RsaVerify.subIdOctets_lt _ _ h, show n / 128 = 0 by omega, encHigh, dite_eq_left rfl]
    simp; omega
  · rw [RsaVerify.subIdOctets_ge _ _ (by omega), subIdOctets_high _ (by omega)]
    rfl

theorem octets_of_subs : ∀ (vs : List Nat) (l : Bytes), subs none l = .ok vs →
    vs.flatMap (RsaVerify.subIdOctets ·) = l.map (·.toNat)
  | [], l, h => by
    cases l with
    | nil => rfl
    | cons x l => exact absurd h (subs_cons_ne l none x)
  | v :: vs, l, h => by
    obtain ⟨d, rest, rfl, h1, h2⟩ := subs_first l none v vs h (by simp)
    have hn : encHigh 0 = [] := by rw [encHigh, dite_eq_left rfl]
    rw [Option.getD_none, hn, List.nil_append] at h1
    rw [List.flatMap_cons, octets_of_subs vs rest h2, subIdOctets_eq, h1, List.map_append]

theorem oidOf_eq {s : Slice Std.U8} {i : List Nat} (h : decodeOid (bytes s.val) = .ok i) :
    RsaVerify.oidOf s.val = i := by
  unfold decodeOid at h
  split at h
  · cases h
  change (subs none (bytes s.val) >>= _) = _ at h
  cases hs : subs none (bytes s.val) with
  | error e => rw [hs] at h; cases h
  | ok vs =>
    rw [hs] at h
    cases vs with
    | nil => cases h
    | cons v rest =>
      have h1 := subIds_of_subs _ none _ hs
      have h2 := octets_of_subs _ _ hs
      unfold RsaVerify.oidOf RsaVerify.arcsOf
      rw [vals_eq]
      simp only [Option.getD_none] at h1
      simp only [h1]
      have hi : i = (if v < 40 then [0, v] else if v < 80 then [1, v - 40] else [2, v - 80]) ++ rest := by
        simpa [eq_comm] using h
      have ha : RsaVerify.arcOctets (min (v / 40) 2 :: (v - 40 * min (v / 40) 2) :: rest) =
          (bytes s.val).map (·.toNat) := by
        rw [RsaVerify.arcOctets, ← h2, List.flatMap_cons]
        congr 2; omega
      rw [ite_eq_left ha, hi]
      split
      · rw [show min (v / 40) 2 = 0 by omega]; rfl
      split
      · rw [show min (v / 40) 2 = 1 by omega]; rfl
      · rw [show min (v / 40) 2 = 2 by omega]; rfl

/-! ## Integers -/

theorem osn_eq : ∀ l : List Std.U8, RsaVerify.osn l = octetsToNat (bytes l)
  | [] => rfl
  | b :: l => by
    rw [RsaVerify.osn, bytes, List.map_cons, octetsToNat_cons, osn_eq l, List.length_map, byte_toNat]
    rfl

theorem rsaIntOf_eq {s : Slice Std.U8} {i : Int} (h : decodeInteger (bytes s.val) = .ok i) :
    RsaVerify.intOf s.val = i := by
  obtain ⟨b0, rest, hc⟩ : ∃ b0 rest, s.val = b0 :: rest := by
    cases hc : s.val with
    | nil => rw [hc] at h; cases h
    | cons b0 rest => exact ⟨b0, rest, rfl⟩
  have hv : i = twosComplement (bytes s.val) := by
    cases rest with
    | nil => simpa [hc, bytes, decodeInteger, eq_comm] using h
    | cons b1 rest =>
      simp only [hc, bytes, List.map_cons, decodeInteger] at h ⊢
      split at h
      · cases h
      · simpa [eq_comm] using h
  rw [hv, RsaVerify.intOf, osn_eq, hc]
  have h1 : ((bytes (b0 :: rest)).headD 0).toNat = b0.val := by simp [bytes, byte_toNat]
  have h2 : (bytes (b0 :: rest)).length = (b0 :: rest).length := by simp [bytes]
  simp only [twosComplement, h1, h2, List.length_cons, Nat.zero_lt_succ, true_and, ge_iff_le,
    List.getElem!_cons_zero]
  split
  · rw [Nat.pow_mul]; push_cast; norm_num
  · rfl

end X509Verify
