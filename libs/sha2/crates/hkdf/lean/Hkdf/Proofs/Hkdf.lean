import Hkdf.Funs
import Sha2Hmac.Proofs.Common

/-!
# HKDF over any lawful hash

`tL` and `bL` are RFC 5869's `T(i)` and `T(1) | … | T(n)` on byte lists, and `expand_eq` restates
the specification's `expand` through them. The Rust `Hkdf` holds the keyed HMAC of its PRK, so
`HkAbs K hk` says `hk` is HMAC keyed with `K` before any message.
-/

open Aeneas Aeneas.Std Result
open Sha2.Spec sha2_hmac

namespace Hkdf.HkdfP

open Sha2Hmac HmacP Common

/-- `T(i)` of RFC 5869 section 2.3 on byte lists. -/
def tL (Hs : Sha2.Spec.HashFunction) (K info : List UInt8) : Nat → List UInt8
  | 0 => []
  | i + 1 => hmacL Hs K (tL Hs K info i ++ info ++ [UInt8.ofNat (i + 1)])

/-- `T(1) | … | T(n)` of RFC 5869 section 2.3 on byte lists. -/
def bL (Hs : Sha2.Spec.HashFunction) (K info : List UInt8) : Nat → List UInt8
  | 0 => []
  | i + 1 => bL Hs K info i ++ tL Hs K info (i + 1)

section Model
variable (Hs : Sha2.Spec.HashFunction) (K info : List UInt8)

theorem fold_eq (hL : Hs.L ≤ Hs.B) (hHL : ∀ l, (Hs.hash (Model.bytes l)).size = Hs.L) (n : Nat) :
    (List.range n).foldl
      (fun (acc : ByteArray × ByteArray) i =>
        let Ti := hmac Hs (Model.bytes K)
          (acc.2 ++ Model.bytes info ++ ByteArray.mk #[UInt8.ofNat (i + 1)])
        (acc.1 ++ Ti, Ti))
      (ByteArray.empty, ByteArray.empty) =
      (Model.bytes (bL Hs K info n), Model.bytes (tL Hs K info n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih]
    dsimp only [List.foldl_cons, List.foldl_nil]
    rw [show ByteArray.mk #[UInt8.ofNat (n + 1)] = Model.bytes [UInt8.ofNat (n + 1)] from rfl,
      ← bytes_append, ← bytes_append, hmac_eq Hs hL hHL, ← bytes_append]
    rfl

theorem blocks_eq (hL : Hs.L ≤ Hs.B) (hHL : ∀ l, (Hs.hash (Model.bytes l)).size = Hs.L)
    (n : Nat) :
    Hkdf.blocks Hs (Model.bytes K) (Model.bytes info) n = Model.bytes (bL Hs K info n) := by
  unfold Hkdf.blocks
  rw [fold_eq Hs K info hL hHL]

theorem tL_len (hHL : ∀ l, (Hs.hash (Model.bytes l)).size = Hs.L) (i : Nat) :
    (tL Hs K info (i + 1)).length = Hs.L := by
  simp only [tL, hmacL, hl_len Hs hHL]

theorem bL_len (hHL : ∀ l, (Hs.hash (Model.bytes l)).size = Hs.L) (n : Nat) :
    (bL Hs K info n).length = n * Hs.L := by
  induction n with
  | zero => simp [bL]
  | succ n ih => rw [bL, List.length_append, ih, tL_len Hs K info hHL, Nat.succ_mul]

theorem bL_add (c k : Nat) : ∃ X, bL Hs K info (c + k) = bL Hs K info c ++ X := by
  induction k with
  | zero => exact ⟨[], by simp⟩
  | succ k ih =>
    obtain ⟨X, hX⟩ := ih
    exact ⟨X ++ tL Hs K info (c + k + 1), by rw [← Nat.add_assoc, bL, hX, List.append_assoc]⟩

theorem take_bL_le (hHL : ∀ l, (Hs.hash (Model.bytes l)).size = Hs.L) (c d Lo : Nat) (hcd : c ≤ d)
    (hc : Lo ≤ c * Hs.L) : (bL Hs K info c).take Lo = (bL Hs K info d).take Lo := by
  obtain ⟨X, hX⟩ := bL_add Hs K info c (d - c)
  rw [show d = c + (d - c) by omega, hX,
    List.take_append_of_le_length (by rw [bL_len Hs K info hHL]; exact hc)]

/-- Every block count that covers `Lo` bytes gives the same first `Lo` bytes. -/
theorem take_bL (hHL : ∀ l, (Hs.hash (Model.bytes l)).size = Hs.L) (c d Lo : Nat)
    (hc : Lo ≤ c * Hs.L) (hd : Lo ≤ d * Hs.L) :
    (bL Hs K info c).take Lo = (bL Hs K info d).take Lo := by
  rcases Nat.le_total c d with h | h
  · exact take_bL_le Hs K info hHL c d Lo h hc
  · exact (take_bL_le Hs K info hHL d c Lo h hd).symm

theorem expand_eq (hL : Hs.L ≤ Hs.B) (hHL : ∀ l, (Hs.hash (Model.bytes l)).size = Hs.L)
    (Lo : Nat) :
    Hkdf.expand Hs (Model.bytes K) (Model.bytes info) Lo =
      if Lo > 255 * Hs.L then none
      else some (Model.bytes ((bL Hs K info ((Lo + Hs.L - 1) / Hs.L)).take Lo)) := by
  unfold Hkdf.expand
  split
  · rfl
  · simp only [blocks_eq Hs K info hL hHL, extract_bytes]

end Model

theorem min_spec (a b : Std.Usize) : hkdf.min a b ⦃ r => r.val = min a.val b.val ⦄ := by
  unfold hkdf.min
  split <;> simp only [WP.spec_ok] <;> scalar_tac

theorem from_u8_spec (x : Std.U8) :
    lift (core.convert.num.FromUsizeU8.from x) ⦃ y => y.val = x.val ⦄ := by
  simp only [lift, WP.spec_ok]
  exact core.convert.num.FromUsizeU8.from_val_eq x

theorem max_output_len_spec : hkdf.MAX_OUTPUT_LEN ⦃ m => m.val = 64 ⦄ := by
  simp [hkdf.MAX_OUTPUT_LEN, hkdf.sha2_hmac.sha512.SHA512_LEN, sha2_hmac.sha512.SHA512_LEN,
    WP.spec_ok]

theorem wipe_bytes_spec (s : Slice Std.U8) : hkdf.wipe.wipe_bytes s ⦃ _ => True ⦄ := by
  unfold hkdf.wipe.wipe_bytes
  step*

theorem wipe_frames_spec : hkdf.wipe.wipe_frames ⦃ _ => True ⦄ := by
  simp [hkdf.wipe.wipe_frames, WP.spec_ok]

attribute [local step] min_spec from_u8_spec wipe_bytes_spec wipe_frames_spec

section Rust
variable {H D S : Type} {inst : hash.HashFunction H D S} {Hs : Sha2.Spec.HashFunction}
  {Abs : List Std.U8 → H → Prop} {KS : List Std.U8 → S → Prop} {dv : D → List Std.U8}

/-- The expand loop from block `0` fills `okm` with the first `okm.length` bytes of
`T(1) | … | T(N)`. -/
theorem expand_loop_spec (law : Lawful inst Hs Abs KS dv) (K : List Std.U8)
    (self : hkdf.Hkdf H D S) (hk : HAbs Hs Abs KS K [] self.prk) (info okm : Slice Std.U8)
    (i : Std.Usize) (hi : i.val = Hs.L) (hinfo : info.length < 2 ^ 62)
    (hLo : okm.length ≤ 255 * Hs.L) (prev : D) (hprev : (dv prev).length = Hs.L) :
    hkdf.Hkdf.expand_loop inst i self info okm prev 0#u8 0#usize ⦃ res =>
      res.1.length = okm.length ∧ res.1.val.map w8 =
        (bL Hs (K.map w8) (info.val.map w8) ((okm.length + Hs.L - 1) / Hs.L)).take okm.length ⦄ := by
  have hL0 := law.hL0
  have hL64 := law.hL64
  have href := law.as_ref
  have hmut := law.as_mut
  have hM : hkdf.HKDF_MAX_BLOCKS.val = 255 := by simp [hkdf.HKDF_MAX_BLOCKS]
  have hil : info.val.length = info.length := rfl
  unfold hkdf.Hkdf.expand_loop
  apply loop.spec_decr_nat (fun (x : Slice Std.U8 × D × Std.U8 × Std.Usize) =>
      okm.length - x.2.2.2.val)
    (fun x => ∃ c, x.2.2.1.val = c ∧ x.2.2.2.val = min (c * Hs.L) okm.length ∧
      x.1.length = okm.length ∧ (dv x.2.1).length = Hs.L ∧
      Hide ((x.1.val.take x.2.2.2.val).map w8 =
        (bL Hs (K.map w8) (info.val.map w8) c).take x.2.2.2.val ∧
        (c = 0 ∨ (dv x.2.1).map w8 = tL Hs (K.map w8) (info.val.map w8) c)))
  · rintro ⟨o, p, cnt, off⟩ ⟨c, hc, hoff, hol, hpl, hpre⟩
    simp only at hc hoff hol hpl hpre ⊢
    unfold hkdf.Hkdf.expand_loop.body
    dsimp only
    split
    case isTrue hlt =>
      have hlt' : off.val < o.length := by scalar_tac
      have hoffc : off.val = c * Hs.L := by omega
      have hcL : c * Hs.L < okm.length := by omega
      have hc255 : c < 255 := Nat.lt_of_mul_lt_mul_right (a := Hs.L) (by omega)
      clear hoff
      step as ⟨i2, hi2⟩
      step
      step as ⟨counter1, hcnt1⟩
      step with clone_spec law K [] self.prk hk as ⟨mac, hmc⟩
      have hm1 : (if counter1 > 1#u8 then (do
            let s ← inst.coreconvertAsRefSelf_DigestSliceU8Inst.as_ref p
            hmac.Hmac.update_unwiped inst mac s)
          else ok mac) ⦃ mac1 => ∃ mp, HAbs Hs Abs KS K mp mac1 ∧ mp.length ≤ Hs.L ∧
            Hide (mp.map w8 = tL Hs (K.map w8) (info.val.map w8) c) ⦄ := by
        split
        case isTrue hgt =>
          have hc0 : c ≠ 0 := by scalar_tac
          step with href p as ⟨s0, hs0⟩
          apply WP.spec_mono (update_unwiped_spec law K [] mac s0 hmc (by scalar_tac))
          intro mac1 hmac1
          refine ⟨s0.val, by simpa using hmac1, by rw [hs0, hpl], ?_⟩
          rw [Hide, hs0]
          exact hpre.2.resolve_left hc0
        case isFalse hgt =>
          have hc0 : c = 0 := by scalar_tac
          rw [WP.spec_ok]
          exact ⟨[], hmc, by simp, by rw [Hide, hc0]; rfl⟩
      apply WP.spec_bind hm1
      rintro mac1 ⟨mp, hmp, hmpl, hmpw⟩
      step with update_unwiped_spec law K mp mac1 info hmp (by omega) as ⟨mac2, hmac2⟩
      step as ⟨s, hs⟩
      have hsv : s.val = [counter1] := by rw [hs, Array.val_to_slice]; rfl
      have hsl : s.length = 1 := by simp only [Slice.length, hsv, List.length_singleton]
      step with update_unwiped_spec law K (mp ++ info.val) mac2 s hmac2
        (by simp only [List.length_append]; omega) as ⟨mac3, hmac3⟩
      step with finalize_unwiped_spec law K (mp ++ info.val ++ s.val) mac3 hmac3
        (by simp only [List.length_append, hsv, List.length_singleton]; omega) as ⟨prev1, hprev1⟩
      have hT : Hide ((dv prev1).map w8 = tL Hs (K.map w8) (info.val.map w8) (c + 1)) := by
        rw [Hide, hprev1, tL, List.map_append, List.map_append, hmpw, hsv, List.map_singleton,
          w8_ofNat, hcnt1, hc]
      have hp1l : (dv prev1).length = Hs.L := by
        rw [← List.length_map (f := w8), hT, tL_len Hs _ _ law.hHL]
      clear hprev1 hsv hmpw
      step*
      case h =>
        rw [s1_post1, s3_post1]
        omega
      have hcn : counter1.val = c + 1 := by rw [hcnt1, hc]
      have holen : o.len.val = o.length := by scalar_tac
      have hs3 : s3.val = (dv prev1).take take.val := by
        rw [s3_post, s2_post, List.slice, List.drop_zero, Nat.sub_zero]
      have hs3l : s3.val.length = take.val := by rw [hs3, List.length_take, hp1l]; omega
      have hi5 : i5.val = off.val + s3.val.length := by rw [hs3l, i5_post]
      have hbl : (bL Hs (K.map w8) (info.val.map w8) c).length = off.val := by
        rw [bL_len Hs _ _ law.hHL, hoffc]
      refine ⟨?_, ?_, hp1l, ?_, ?_⟩
      · rw [hcn, Nat.succ_mul]
        omega
      · rw [s1_post2 s4]
        simp only [Slice.length, Slice.setSlice!_val, List.length_setSlice!]
        exact hol
      · rw [Hide] at hpre hT ⊢
        refine ⟨?_, Or.inr (by rw [hcn]; exact hT)⟩
        rw [s1_post2 s4, Slice.setSlice!_val, s4_post, hi5,
          setSlice_take o.val s3.val off.val (by have : o.val.length = o.length := rfl; omega),
          List.map_append, hpre.1, List.take_of_length_le (le_of_eq hbl), hcn, bL, ← hbl,
          List.take_append, hs3, List.map_take, hT, List.take_of_length_le (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, List.length_take, hp1l, Nat.min_eq_left (by omega)]
      · omega
    case isFalse hge =>
      have hLo' : okm.length ≤ off.val := by scalar_tac
      have hcover : okm.length ≤ c * Hs.L := by omega
      have hoffLo : off.val = okm.length := by omega
      have hov : o.val.length ≤ off.val := by
        have : o.val.length = o.length := rfl
        omega
      rw [WP.spec_ok]
      refine ⟨hol, ?_⟩
      calc o.val.map w8 = (o.val.take off.val).map w8 := by rw [List.take_of_length_le hov]
        _ = (bL Hs (K.map w8) (info.val.map w8) c).take off.val := hpre.1
        _ = _ := by
          rw [hoffLo]
          exact take_bL Hs _ _ law.hHL c _ _ hcover (ceil_cover _ _ hL0)
  · exact ⟨0, rfl, by simp, rfl, hprev, by simp [Hide]⟩

/-- `Hkdf::expand`: the first `okm.length` bytes of `T(1) | … | T(N)`, or `OutputTooLong` with
`okm` untouched past `255 * HashLen` bytes, as RFC 5869's `expand` decides. -/
theorem expand_spec (law : Lawful inst Hs Abs KS dv) (K : List Std.U8) (self : hkdf.Hkdf H D S)
    (hk : HAbs Hs Abs KS K [] self.prk) (info okm : Slice Std.U8) (hinfo : info.length < 2 ^ 62) :
    hkdf.Hkdf.expand inst self info okm ⦃ r okm' =>
      (r = .Ok () ∧ Hkdf.expand Hs (Model.bytes (K.map w8)) (Model.bytes (info.val.map w8))
        okm.length = some (Model.bytes (okm'.val.map w8))) ∨
      (r = .Err .OutputTooLong ∧ okm' = okm ∧ Hkdf.expand Hs (Model.bytes (K.map w8))
        (Model.bytes (info.val.map w8)) okm.length = none) ⦄ := by
  have hol := law.output_len
  have hzero := law.zero
  have hmut := law.as_mut
  have hL64 := law.hL64
  have hM : hkdf.HKDF_MAX_BLOCKS.val = 255 := by simp [hkdf.HKDF_MAX_BLOCKS]
  rw [expand_eq Hs _ _ law.hLB law.hHL]
  unfold hkdf.Hkdf.expand
  step with hol as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  split
  case isTrue hgt =>
    rw [WP.spec_ok]
    right
    refine ⟨rfl, rfl, ?_⟩
    have h : okm.length > 255 * Hs.L := by scalar_tac
    simp [h]
  case isFalse hle =>
    step with hzero as ⟨prev, hprev⟩
    apply WP.spec_bind (expand_loop_spec law K self hk info okm i1 hi1 hinfo (by scalar_tac) prev
      hprev)
    rintro ⟨okm1, prev1⟩ ⟨h1, h2⟩
    simp only at h1 h2 ⊢
    step with hmut prev1 as ⟨s, back, _, _⟩
    step
    have h : ¬ okm.length > 255 * Hs.L := by scalar_tac
    simp [h, h2, hkdf.wipe.wipe_frames]

theorem salt_or_spec (salt : Option (Slice Std.U8)) (z : Slice Std.U8) :
    hkdf.salt_or salt z ⦃ r => r = salt.getD z ⦄ := by
  cases salt <;> simp [hkdf.salt_or, WP.spec_ok]

/-- `pseudorandom_key`: HMAC of the IKM keyed with the salt, or `HashLen` zero bytes without
one. -/
theorem pseudorandom_key_spec (law : Lawful inst Hs Abs KS dv) (salt : Option (Slice Std.U8))
    (ikm : Slice Std.U8) (hikm : ikm.length < 2 ^ 63) :
    hkdf.pseudorandom_key inst salt ikm ⦃ prk =>
      Model.bytes ((dv prk).map w8) = Hkdf.extract Hs
        (salt.map fun s => Model.bytes (s.val.map w8)) (Model.bytes (ikm.val.map w8)) ⦄ := by
  have hol := law.output_len
  have hL64 := law.hL64
  unfold hkdf.pseudorandom_key
  step with max_output_len_spec as ⟨m, hm⟩
  step with hol as ⟨i, hi⟩
  step
  step*
  step with salt_or_spec salt s as ⟨salt1, hsalt1⟩
  apply WP.spec_mono (hmac_spec law salt1 ikm hikm)
  intro prk hprk
  rw [hprk, hsalt1]
  cases salt with
  | none =>
    have hz : s.val.map w8 = List.replicate Hs.L 0 := by
      rw [s_post, Array.val_to_slice, Array.repeat_val, List.slice, List.drop_zero, Nat.sub_zero,
        List.take_replicate, hi, List.map_replicate, C256.w8_0]
      congr 1
      simp; omega
    simp only [Option.getD_none, Option.map_none, Hkdf.extract, hz, zeroBytes_eq]
  | some sl => rfl

/-- `Hkdf::extract`: the PRK is HMAC of the IKM keyed with the salt, or `HashLen` zero bytes
without one, and the returned `Hkdf` holds HMAC keyed with the PRK. -/
theorem extract_spec (law : Lawful inst Hs Abs KS dv) (salt : Option (Slice Std.U8))
    (ikm : Slice Std.U8) (hikm : ikm.length < 2 ^ 63) :
    hkdf.Hkdf.extract inst salt ikm ⦃ res =>
      Model.bytes ((dv res.1).map w8) = Hkdf.extract Hs
        (salt.map fun s => Model.bytes (s.val.map w8)) (Model.bytes (ikm.val.map w8)) ∧
      HAbs Hs Abs KS (dv res.1) [] res.2.prk ⦄ := by
  have href := law.as_ref
  unfold hkdf.Hkdf.extract
  step with pseudorandom_key_spec law salt ikm hikm as ⟨prk, hprk⟩
  step with href prk as ⟨s1, hs1⟩
  step with new_spec law s1 as ⟨h, hh⟩
  exact ⟨hprk, by rw [← hs1]; exact hh⟩

/-- `Hkdf::new`: HKDF-Extract, keeping only the keyed HMAC of the PRK. -/
theorem new_spec (law : Lawful inst Hs Abs KS dv) (salt : Option (Slice Std.U8))
    (ikm : Slice Std.U8) (hikm : ikm.length < 2 ^ 63) :
    hkdf.Hkdf.new inst salt ikm ⦃ hk => ∃ K : List Std.U8,
      Model.bytes (K.map w8) = Hkdf.extract Hs
        (salt.map fun s => Model.bytes (s.val.map w8)) (Model.bytes (ikm.val.map w8)) ∧
      HAbs Hs Abs KS K [] hk.prk ⦄ := by
  have href := law.as_ref
  have hmut := law.as_mut
  unfold hkdf.Hkdf.new
  step with pseudorandom_key_spec law salt ikm hikm as ⟨prk, hprk⟩
  step with href prk as ⟨s1, hs1⟩
  step with Sha2Hmac.HmacP.new_spec law s1 as ⟨h, hh⟩
  step with hmut prk as ⟨s, back, _, _⟩
  step
  exact ⟨dv prk, hprk, by rw [← hs1]; exact hh⟩

/-- `Hkdf::from_prk`: a PRK shorter than `HashLen` is refused, as RFC 5869 section 2.3 requires
of the caller; otherwise the `Hkdf` holds HMAC keyed with the PRK. -/
theorem from_prk_spec (law : Lawful inst Hs Abs KS dv) (prk : Slice Std.U8) :
    hkdf.Hkdf.from_prk inst prk ⦃ r =>
      (prk.length < Hs.L ∧ r = .Err .PrkTooShort) ∨
      (Hs.L ≤ prk.length ∧ ∃ hk, r = .Ok hk ∧ HAbs Hs Abs KS prk.val [] hk.prk) ⦄ := by
  have hol := law.output_len
  unfold hkdf.Hkdf.from_prk
  step with hol as ⟨i1, hi1⟩
  split
  case isTrue hlt =>
    rw [WP.spec_ok]
    exact Or.inl ⟨by scalar_tac, rfl⟩
  case isFalse hge =>
    step with HmacP.new_spec law prk as ⟨h, hh⟩
    exact Or.inr ⟨by scalar_tac, _, rfl, hh⟩

/-- HKDF (RFC 5869 section 2): `Hkdf::new` then `Hkdf::expand` produce
`HKDF-Expand(HKDF-Extract(salt, IKM), info, L)` for `L = okm.length`, or `OutputTooLong` with
`okm` untouched exactly when the specification gives none. -/
theorem hkdf_spec (law : Lawful inst Hs Abs KS dv) (salt : Option (Slice Std.U8))
    (ikm info okm : Slice Std.U8) (hikm : ikm.length < 2 ^ 63) (hinfo : info.length < 2 ^ 62) :
    (do
      let hk ← hkdf.Hkdf.new inst salt ikm
      hkdf.Hkdf.expand inst hk info okm) ⦃ r okm' =>
      (r = .Ok () ∧ Hkdf.hkdf Hs (salt.map fun s => Model.bytes (s.val.map w8))
        (Model.bytes (ikm.val.map w8)) (Model.bytes (info.val.map w8)) okm.length =
          some (Model.bytes (okm'.val.map w8))) ∨
      (r = .Err .OutputTooLong ∧ okm' = okm ∧ Hkdf.hkdf Hs
        (salt.map fun s => Model.bytes (s.val.map w8)) (Model.bytes (ikm.val.map w8))
        (Model.bytes (info.val.map w8)) okm.length = none) ⦄ := by
  apply WP.spec_bind (new_spec law salt ikm hikm)
  rintro hk ⟨K, hK, habs⟩
  unfold Hkdf.hkdf
  rw [← hK]
  exact expand_spec law K hk habs info okm hinfo

end Rust

end Hkdf.HkdfP
