import Sha2Hmac.Proofs.Common

/-!
# MGF1 over any lawful hash

`gL seed n` is RFC 8017's `T` after `n` counters on byte lists, and `mgf1_eq` restates the
specification's `mgf1` through it. The Rust `mgf1_xor` XORs the mask into a buffer one hash block
at a time; its loop invariants are stated byte by byte.
-/

open Aeneas Aeneas.Std Result
open sha2_hmac

namespace Sha2Hmac.Mgf1P

open HmacP Common

section Model
variable (Hs : Sha2.Spec.HashFunction) (seed : List UInt8)

theorem ofNat_mod (n : Nat) : UInt8.ofNat (n % 256) = UInt8.ofNat n := by
  apply UInt8.toNat_inj.mp
  simp [UInt8.toNat_ofNat']

theorem i2osp_eq (x : Nat) (hx : x < 2 ^ 32) :
    Sha2.Spec.i2osp x 4 = some (Model.bytes (Model.beBytes 4 x)) := by
  unfold Sha2.Spec.i2osp
  have h : ¬ x ≥ 256 ^ 4 := by omega
  simp only [h, ↓reduceIte]
  congr 1
  apply ByteArray.ext
  apply Array.ext
  · simp [Model.bytes, Model.beBytes]
  · intro j h1 h2
    simp [Model.bytes, Model.beBytes, ofNat_mod]

theorem fold_eq (n : Nat) (hn : n ≤ 2 ^ 32) :
    (List.range n).foldlM
      (fun T counter => (Sha2.Spec.i2osp counter 4).bind fun C =>
        some (T ++ Hs.hash (Model.bytes seed ++ C)))
      ByteArray.empty = some (Model.bytes (gL Hs seed n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldlM_append, ih (by omega)]
    simp only [Option.bind_eq_bind, Option.bind_some, List.foldlM_cons, List.foldlM_nil,
      i2osp_eq n (by omega)]
    rw [← bytes_append, ← bytes_hl, ← bytes_append]
    rfl

theorem mgf1_eq (hL0 : 0 < Hs.L) (Lo : Nat) :
    Sha2.Spec.mgf1 Hs (Model.bytes seed) Lo =
      if Lo > 2 ^ 32 * Hs.L then none
      else some (Model.bytes ((gL Hs seed ((Lo + Hs.L - 1) / Hs.L)).take Lo)) := by
  unfold Sha2.Spec.mgf1
  split
  · rfl
  · rename_i h
    have hN : (Lo + Hs.L - 1) / Hs.L ≤ 2 ^ 32 := by
      apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul hL0]
      omega
    simp only [Option.pure_def, Option.bind_eq_bind]
    rw [fold_eq Hs seed _ hN, Option.bind_some, extract_bytes]

end Model

theorem ext_get {α} [Inhabited α] (a b : List α) (hl : a.length = b.length)
    (h : ∀ j < a.length, a[j]! = b[j]!) : a = b := by
  apply List.ext_getElem hl
  intro j h1 h2
  have := h j h1
  rwa [get!_eq _ _ h1, get!_eq _ _ h2] at this

theorem mgf1_min_spec (a b : Std.Usize) : mgf1.min a b ⦃ r => r.val = min a.val b.val ⦄ := by
  unfold mgf1.min
  split <;> simp only [WP.spec_ok] <;> scalar_tac

section Rust
variable {H D S : Type} {inst : hash.HashFunction H D S} {Hs : Sha2.Spec.HashFunction}
  {Abs : List Std.U8 → H → Prop} {KS : List Std.U8 → S → Prop} {dv : D → List Std.U8}

theorem check_len_spec (law : Lawful inst Hs Abs KS dv) (len : Std.Usize) :
    mgf1.check_len inst len ⦃ r => r = if len.val > 2 ^ 32 * Hs.L then .Err () else .Ok () ⦄ := by
  have hol := law.output_len
  have hL64 := law.hL64
  unfold mgf1.check_len
  step as ⟨i, hi⟩
  step with hol as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step with max_blocks_spec as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  split
  case isTrue hgt =>
    simp only [WP.spec_ok]
    rw [eq_comm, ite_eq_left_iff]
    intro h
    exfalso
    scalar_tac
  case isFalse hle =>
    simp only [WP.spec_ok]
    rw [eq_comm, ite_eq_right_iff]
    intro h
    exfalso
    scalar_tac

/-- The inner loop XORs `take` bytes of the block into `data` from `offset`. -/
theorem xor_loop_spec (law : Lawful inst Hs Abs KS dv) (data : Slice Std.U8)
    (offset take : Std.Usize) (block : D) (hb : take.val ≤ (dv block).length)
    (hd : offset.val + take.val ≤ data.length) :
    mgf1.mask_xor_loop0_loop0 inst data offset block take 0#usize ⦃ d =>
      d.length = data.length ∧ ∀ j, d.val[j]! =
        if offset.val ≤ j ∧ j < offset.val + take.val then
          data.val[j]! ^^^ (dv block)[j - offset.val]!
        else data.val[j]! ⦄ := by
  have href := law.as_ref
  unfold mgf1.mask_xor_loop0_loop0
  apply loop.spec_decr_nat (fun (x : Slice Std.U8 × Std.Usize) => take.val - x.2.val)
    (fun x => x.2.val ≤ take.val ∧ x.1.length = data.length ∧ ∀ j, x.1.val[j]! =
        if offset.val ≤ j ∧ j < offset.val + x.2.val then
          data.val[j]! ^^^ (dv block)[j - offset.val]!
        else data.val[j]!)
  · rintro ⟨d, i⟩ ⟨hi, hdl, hdj⟩
    simp only at hi hdl hdj ⊢
    unfold mgf1.mask_xor_loop0_loop0.body
    split
    case isTrue hlt =>
      step with href block as ⟨s, hs⟩
      step*
      have hi4 : i4 = i3 ^^^ i1 := (U8.eq_equiv_bv_eq _ _).mpr i4_post1
      have hlt' : i.val < take.val := by scalar_tac
      have hi2l : i2.val < d.val.length := by
        have : d.val.length = d.length := rfl
        omega
      have hil : i.val < s.val.length := by rw [hs]; omega
      have hi3 : i3 = data.val[i2.val]! := by
        rw [i3_post, ← get!_eq _ _ hi2l, hdj]
        split_ifs with hc
        · omega
        · rfl
      have hi1 : i1 = (dv block)[i2.val - offset.val]! := by
        rw [i1_post, ← get!_eq _ _ hil, hs, i2_post, Nat.add_sub_cancel_left]
      refine ⟨by omega, by rw [s1_post]; simpa [Slice.length] using hdl, ?_, by omega⟩
      intro j
      rw [s1_post, Slice.set_val_eq, get_set _ _ _ _ hi2l, hdj, hi4, hi3, hi1]
      by_cases hj : j = i2.val
      · subst hj
        have hc : offset.val ≤ i2.val ∧ i2.val < offset.val + i5.val := by omega
        simp only [hc, and_self, ↓reduceIte]
      · simp only [hj, ↓reduceIte]
        split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; omega)
    case isFalse hge =>
      have : i.val = take.val := by scalar_tac
      rw [WP.spec_ok]
      exact ⟨hdl, by rw [← this]; exact hdj⟩
  · exact ⟨by simp, rfl, fun j => by simp⟩

/-- The outer loop XORs the first `data.length` bytes of `T` into `data`. -/
theorem outer_spec (law : Lawful inst Hs Abs KS dv) (seed : List Std.U8) (seeded : H)
    (hs : Abs seed seeded) (hseed : seed.length < 2 ^ 63) (data : Slice Std.U8)
    (hLo : data.length ≤ 2 ^ 32 * Hs.L) :
    mgf1.mask_xor_loop0 inst data seeded 0#u64 0#usize ⦃ d =>
      ∃ c, data.length ≤ c * Hs.L ∧ Masked Hs (seed.map w8) data.val d.val c data.length ⦄ := by
  have hL0 := law.hL0
  have hL64 := law.hL64
  have hol := law.output_len
  have hcl := law.clone
  have hup := law.update_unwiped
  have hfin := law.finalize_unwiped
  have hmut := law.as_mut
  unfold mgf1.mask_xor_loop0
  apply loop.spec_decr_nat (fun (x : Slice Std.U8 × Std.U64 × Std.Usize) =>
      data.length - x.2.2.val)
    (fun x => ∃ c, x.2.1.val = c ∧ x.2.2.val = min (c * Hs.L) data.length ∧
      x.1.length = data.length ∧ Masked Hs (seed.map w8) data.val x.1.val c x.2.2.val)
  · rintro ⟨d, cnt, off⟩ ⟨c, hc, hoff, hdl, hd⟩
    simp only at hc hoff hdl hd ⊢
    unfold mgf1.mask_xor_loop0.body
    dsimp only
    split
    case isTrue hlt =>
      have hlt' : off.val < d.length := by scalar_tac
      have hoffc : off.val = c * Hs.L := by omega
      have hcL : c * Hs.L < data.length := by omega
      have hc32 : c < 2 ^ 32 := Nat.lt_of_mul_lt_mul_right (a := Hs.L) (by omega)
      clear hoff
      step with hcl _ _ hs as ⟨hasher, hh⟩
      step with max_blocks_spec as ⟨i1, hi1⟩
      step
      step as ⟨c32, hc32v⟩
      step as ⟨a, ha⟩
      step as ⟨sa, hsa⟩
      step with hup _ _ sa hh (by scalar_tac) as ⟨hasher1, hh1⟩
      step with hfin _ _ hh1 (by scalar_tac) as ⟨block, _, hblock⟩
      have hc32val : c32.val = c := by rw [hc32v]; scalar_tac
      have hsa' : sa.val.map w8 = Model.beBytes 4 c := by
        rw [hsa, Array.val_to_slice, ha, be_bytes_w8 c32 4 rfl, hc32val]
      have hblk : (dv block).map w8 = hl Hs (seed.map w8 ++ Model.beBytes 4 c) := by
        rw [hblock, List.map_append, hsa']
      have hbl : (dv block).length = Hs.L := by
        rw [← List.length_map (f := w8), hblk, hl_len Hs law.hHL]
      clear hblock hsa ha
      step as ⟨i3, hi3⟩
      step with hol as ⟨i4, hi4⟩
      step with mgf1_min_spec i4 i3 as ⟨take, htake⟩
      have hdlen : d.len.val = d.length := by scalar_tac
      step with xor_loop_spec law d off take block (by omega) (by omega) as ⟨d1, hd1l, hd1⟩
      step with hmut block as ⟨s1, back, _, _⟩
      step
      step as ⟨off1, hoff1⟩
      step as ⟨cnt1, hcnt1⟩
      have hcn : cnt1.val = c + 1 := by rw [hcnt1, hc]
      refine ⟨?_, hd1l.trans hdl, ?_, by omega⟩
      · rw [hcn, Nat.succ_mul]
        omega
      · rw [hcn]
        refine masked_step Hs law.hHL _ data.val d.val d1.val c off.val off1.val _ hd hoffc hblk hd1l
          (fun j => ?_) (by omega)
        rw [map_get, hd1 j, hoff1, map_get, map_get]
        split_ifs <;> simp [w8_xor]
    case isFalse hge =>
      have hLo' : data.length ≤ off.val := by scalar_tac
      have hoffLo : off.val = data.length := by omega
      rw [WP.spec_ok]
      exact ⟨c, by omega, by rw [← hoffLo]; exact hd⟩
  · exact ⟨0, rfl, by simp, rfl, masked_zero _ _ _⟩

theorem xor_bytes_eq (a b c : List UInt8) (hl : c.length = a.length) (hb : b.length = a.length)
    (h : ∀ j < a.length, c[j]! = a[j]! ^^^ b[j]!) :
    Model.bytes c = Sha2.Spec.xorBytes (Model.bytes a) (Model.bytes b) := by
  unfold Sha2.Spec.xorBytes Model.bytes
  congr 1
  apply Array.ext
  · simp [hl, hb]
  · intro j h1 h2
    have hj : j < a.length := by simpa [hl] using h1
    have := h j hj
    rw [get!_eq _ _ (by omega), get!_eq _ _ hj, get!_eq _ _ (by omega)] at this
    simp [this]

theorem mask_xor_spec (law : Lawful inst Hs Abs KS dv) (seed data : Slice Std.U8)
    (hseed : seed.length < 2 ^ 63) :
    mgf1.mask_xor inst seed data ⦃ r data' =>
      (r = .Ok () ∧ ∃ mask, Sha2.Spec.mgf1 Hs (Model.bytes (seed.val.map w8)) data.length =
        some mask ∧ Model.bytes (data'.val.map w8) =
          Sha2.Spec.xorBytes (Model.bytes (data.val.map w8)) mask) ∨
      (r = .Err () ∧ data' = data ∧
        Sha2.Spec.mgf1 Hs (Model.bytes (seed.val.map w8)) data.length = none) ⦄ := by
  have hnew := law.new
  have hup := law.update_unwiped
  rw [mgf1_eq Hs _ law.hL0]
  unfold mgf1.mask_xor
  step with check_len_spec law data.len as ⟨r, hr⟩
  have hdl : data.len.val = data.length := by scalar_tac
  rw [hdl] at hr
  by_cases hbig : data.length > 2 ^ 32 * Hs.L
  · simp only [hbig, ↓reduceIte] at hr ⊢
    subst hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_ok]
    simp [WP.spec_ok]
  · simp only [hbig, ↓reduceIte] at hr ⊢
    subst hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hsl : seed.length = seed.val.length := rfl
    step with hnew as ⟨h0, hh0⟩
    step with hup [] h0 seed hh0 (by rw [List.length_nil, Nat.zero_add]; omega) as ⟨h1, hh1⟩
    have hcp := law.counter_pairs
    have hxp := law.xor_pairs
    step with hcp as ⟨p, _⟩
    have key : (if p = true then do
          let data1 ← inst.sealedSealedInst.xor_counter_pairs h1 data
          ok (core.result.Result.Ok (E := mgf1.MaskTooLong) (), data1)
        else do
          let data1 ← mgf1.mask_xor_loop0 inst data h1 0#u64 0#usize
          ok (core.result.Result.Ok (), data1)) ⦃ r d' => r = .Ok () ∧ ∃ c, data.length ≤ c * Hs.L ∧
            Masked Hs (seed.val.map w8) data.val d'.val c data.length ⦄ := by
      split
      · step with hxp seed.val h1 data hh1 hseed (by omega) as ⟨d', c, hc, hm⟩
        exact ⟨c, hc, hm⟩
      · step with outer_spec law seed.val h1 hh1 hseed data (by omega) as ⟨d', c, hc, hm⟩
        exact ⟨c, hc, hm⟩
    apply WP.spec_mono key
    rintro ⟨r, d'⟩ ⟨hr, c, hc, hm⟩
    obtain ⟨hd'l, hd'⟩ := masked_cover Hs law.hHL _ _ _ c _ hm hc (ceil_cover _ _ law.hL0)
    left
    refine ⟨hr, _, rfl, ?_⟩
    apply xor_bytes_eq
    · simpa using hd'l
    · rw [List.length_take, gL_len Hs _ law.hHL, List.length_map]
      exact Nat.min_eq_left (ceil_cover _ _ law.hL0)
    · intro j hj
      rw [List.length_map] at hj
      rw [hd' j, ite_eq_left_of_eq_true _ _ (eq_true (by simpa using hj)), get_take _ _ _ hj]

theorem mgf1_xor_spec (law : Lawful inst Hs Abs KS dv) (seed data : Slice Std.U8)
    (hseed : seed.length < 2 ^ 63) :
    mgf1.mgf1_xor inst seed data ⦃ r data' =>
      (r = .Ok () ∧ ∃ mask, Sha2.Spec.mgf1 Hs (Model.bytes (seed.val.map w8)) data.length =
        some mask ∧ Model.bytes (data'.val.map w8) =
          Sha2.Spec.xorBytes (Model.bytes (data.val.map w8)) mask) ∨
      (r = .Err () ∧ data' = data ∧
        Sha2.Spec.mgf1 Hs (Model.bytes (seed.val.map w8)) data.length = none) ⦄ := by
  simp only [mgf1.mgf1_xor, bind_wipe_frames_pair]
  exact mask_xor_spec law seed data hseed

theorem xor_zero (a b : List UInt8) (ha : ∀ j < a.length, a[j]! = 0) (hb : b.length = a.length) :
    Sha2.Spec.xorBytes (Model.bytes a) (Model.bytes b) = Model.bytes b := by
  unfold Sha2.Spec.xorBytes Model.bytes
  congr 1
  apply Array.ext
  · simp [hb]
  · intro j h1 h2
    have hj : j < a.length := (by simpa using h1 : j < a.length ∧ j < b.length).1
    have := ha j hj
    rw [get!_eq _ _ hj] at this
    simp [this]

theorem mgf1_spec (law : Lawful inst Hs Abs KS dv) (seed mask : Slice Std.U8)
    (hseed : seed.length < 2 ^ 63) :
    mgf1.mgf1 inst seed mask ⦃ r mask' =>
      (r = .Ok () ∧ Sha2.Spec.mgf1 Hs (Model.bytes (seed.val.map w8)) mask.length =
        some (Model.bytes (mask'.val.map w8))) ∨
      (r = .Err () ∧ mask' = mask ∧
        Sha2.Spec.mgf1 Hs (Model.bytes (seed.val.map w8)) mask.length = none) ⦄ := by
  simp only [mgf1.mgf1, bind_wipe_frames_pair]
  step with check_len_spec law mask.len as ⟨r, hr⟩
  have hml : mask.len.val = mask.length := by scalar_tac
  rw [hml] at hr
  by_cases hbig : mask.length > 2 ^ 32 * Hs.L
  · simp only [hbig, ↓reduceIte] at hr
    subst hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_ok]
    rw [mgf1_eq Hs _ law.hL0]
    have hml' : mask.length = mask.val.length := rfl
    simp [WP.spec_ok]
    omega
  · simp only [hbig, ↓reduceIte] at hr
    subst hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with core.slice.Slice.fill.spec core.clone.CloneU8 mask 0#u8 (by simp [WP.spec_ok]) as ⟨z, hzl, hz⟩
    apply WP.spec_mono (mask_xor_spec law seed z hseed)
    rintro ⟨r, m'⟩ h
    rcases h with ⟨hr, mk, hmk, hx⟩ | ⟨_, _, hn⟩
    · left
      refine ⟨hr, ?_⟩
      rw [hzl] at hmk
      rw [hmk, hx]
      congr 1
      rw [mgf1_eq Hs _ law.hL0] at hmk
      have hml' : mask.length = mask.val.length := rfl
      split at hmk
      · exfalso
        omega
      rw [Option.some.injEq] at hmk
      rw [← hmk]
      refine (xor_zero _ _ ?_ ?_).symm
      · intro j hj
        rw [List.length_map] at hj
        have hj' : j < mask.length := by simpa [hzl] using hj
        rw [map_get, hz, get!_eq _ _ (by simpa using hj'), List.getElem_replicate]
        rfl
      · have hzl' : z.val.length = mask.length := hzl
        rw [List.length_take, List.length_map, hzl', gL_len Hs _ law.hHL]
        exact Nat.min_eq_left (ceil_cover _ _ law.hL0)
    · exfalso
      rw [hzl, mgf1_eq Hs _ law.hL0] at hn
      have hml' : mask.length = mask.val.length := rfl
      split at hn
      · omega
      · exact absurd hn (by simp)

end Rust

end Sha2Hmac.Mgf1P
