/-
`src/batch.rs` with `simd128`: `lane_ladders` runs a chunk's leading groups of four points
on the lanes, `run_chunk` runs the rest one at a time, and `x25519_batch_in_place`,
`x25519_batch` and `x25519_batch_array` return, for every point, the octets that the one-point
`x25519` returns for it. The statements are those of the build without `simd128`
(`Ecc25519.Proofs.X25519Batch`).
-/
import X25519.Simd128.Proofs.LanesLadder

open Aeneas Aeneas.Std Result

namespace x25519.wasm32.simd128

open _root_.ecc_25519.wasm32
open _root_.ecc_25519 (octets)

open Ecc25519 hiding Bounded Carried Elem Loose LooseElem Repr limb
open Ecc25519.Ladder Ecc.Spec Ecc.Spec.Montgomery

local instance : Inhabited field.FieldElement :=
  ⟨ecc_25519.wasm32.field.radix25.FieldElement.ZERO⟩

/-! ## The groups of four -/

theorem lanes_eq : lanes.LANES = 4#usize := by unfold lanes.LANES; rfl

/-- The `u` a point's octets stand for. -/
def pointU (io : Slice (Array Std.U8 32#usize)) (j : Nat) : F :=
  ((leNat (io.val[j]!) % 2 ^ 255 : Nat) : F)

/-- The first `n` entries of `x` and `z` are the ladder's results for the first `n` points. -/
def LaddersOf (k : Array Std.U8 32#usize) (io : Slice (Array Std.U8 32#usize)) (n : Nat)
    (x z : Array field.FieldElement 32#usize) : Prop :=
  ∀ j < n, Elem (x.val[j]!) (rustLadder a24F (leNat k) (pointU io j)).1 ∧
    Elem (z.val[j]!) (rustLadder a24F (leNat k) (pointU io j)).2

theorem group_read_spec (io : Slice (Array Std.U8 32#usize)) (d : Std.Usize)
    (hd : d.val + 4 ≤ io.val.length) (hm : d.val + 4 ≤ 32) (us : Array field.FieldElement 4#usize) :
    batch.lane_ladders_loop0_loop0 io d us 0#usize ⦃ r =>
      ∀ j < 4, Elem (r.val[j]!) (pointU io (d.val + j)) ⦄ := by
  unfold batch.lane_ladders_loop0_loop0
  apply loop.spec_decr_nat
    (fun (s : Array field.FieldElement 4#usize × Std.Usize) => 4 - s.2.val)
    (fun s => s.2.val ≤ 4 ∧ ∀ j < s.2.val, Elem (s.1.val[j]!) (pointU io (d.val + j)))
  · rintro ⟨us, l⟩ ⟨hl, h⟩
    simp only at hl h ⊢
    unfold batch.lane_ladders_loop0_loop0.body
    rw [lanes_eq]
    split
    · have hl4 : l.val < 4 := by scalar_tac
      step as ⟨i, hi⟩
      step with Slice.index_usize_spec io i (show i.val < io.val.length by omega) as ⟨a, ha⟩
      rw [← getElem!_pos] at ha
      step with fe_from_bytes_spec a as ⟨fe, hb, hr⟩
      have hfe : Elem fe ((leNat a % 2 ^ 255 : Nat) : F) := ⟨bounded_carried hb, hr⟩
      have hlen : l.val < us.length := by
        show l.val < us.val.length
        rw [Array.length_eq]; exact hl4
      step with Array.update_spec us l fe hlen as ⟨us1, hus⟩
      step as ⟨l1, hl1⟩
      refine ⟨by omega, fun j hj => ?_, by omega⟩
      rw [hus, Array.set_val_eq, getElem!_set_eq _ _ _ _ hlen]
      by_cases hjl : j = l.val
      · subst hjl
        rw [ite_eq_left rfl, pointU, ← hi, ← ha]; exact hfe
      · rw [ite_eq_right hjl]; exact h j (by omega)
    · rw [WP.spec_ok]
      have : l.val = 4 := by scalar_tac
      rwa [this] at h
  · exact ⟨Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero j)⟩

theorem group_write_spec (d : Std.Usize) (hd : d.val + 4 ≤ 32)
    (xs zs : Array field.FieldElement 4#usize) (x z : Array field.FieldElement 32#usize) :
    batch.lane_ladders_loop0_loop1 x z d 0#usize xs zs ⦃ r =>
      (∀ j < d.val, r.1.val[j]! = x.val[j]! ∧ r.2.val[j]! = z.val[j]!) ∧
      ∀ j < 4, r.1.val[d.val + j]! = xs.val[j]! ∧ r.2.val[d.val + j]! = zs.val[j]! ⦄ := by
  unfold batch.lane_ladders_loop0_loop1
  apply loop.spec_decr_nat
    (fun (s : Array field.FieldElement 32#usize × Array field.FieldElement 32#usize × Std.Usize) =>
      4 - s.2.2.val)
    (fun s => s.2.2.val ≤ 4 ∧
      (∀ j < d.val, s.1.val[j]! = x.val[j]! ∧ s.2.1.val[j]! = z.val[j]!) ∧
      ∀ j < s.2.2.val, s.1.val[d.val + j]! = xs.val[j]! ∧ s.2.1.val[d.val + j]! = zs.val[j]!)
  · rintro ⟨x', z', l⟩ ⟨hl, h0, h⟩
    simp only at hl h0 h ⊢
    unfold batch.lane_ladders_loop0_loop1.body
    rw [lanes_eq]
    split
    · have hl4 : l.val < 4 := by scalar_tac
      have h4 : ∀ a : Array field.FieldElement 4#usize, l.val < a.length := fun a => by
        show l.val < a.val.length
        rw [Array.length_eq]; exact hl4
      step with Array.index_usize_spec xs l (h4 xs) as ⟨fe, hfe⟩
      rw [← getElem!_pos] at hfe
      step as ⟨i, hi⟩
      have h32 : ∀ a : Array field.FieldElement 32#usize, i.val < a.length := fun a => by
        show i.val < a.val.length
        rw [Array.length_eq]; show i.val < 32; omega
      have set_get : ∀ (a : Array field.FieldElement 32#usize) (v : field.FieldElement) (j : Nat),
          (a.set i v).val[j]! = if j = i.val then v else a.val[j]! := fun a v j => by
        rw [Array.set_val_eq, getElem!_set_eq _ _ _ _ (h32 a)]
      step with Array.update_spec x' i fe (h32 x') as ⟨x1, hx1⟩
      step with Array.index_usize_spec zs l (h4 zs) as ⟨fe1, hfe1⟩
      rw [← getElem!_pos] at hfe1
      step with Array.update_spec z' i fe1 (h32 z') as ⟨z1, hz1⟩
      step as ⟨l1, hl1⟩
      refine ⟨by omega, fun j hj => ?_, fun j hj => ?_, by omega⟩
      · rw [hx1, hz1, set_get, set_get, ite_eq_right (by omega), ite_eq_right (by omega)]
        exact h0 j hj
      · rw [hx1, hz1, set_get, set_get]
        by_cases hjl : j = l.val
        · subst hjl
          rw [ite_eq_left hi.symm, ite_eq_left hi.symm]
          exact ⟨hfe, hfe1⟩
        · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          exact h j (by omega)
    · rw [WP.spec_ok]
      have : l.val = 4 := by scalar_tac
      rw [this] at h
      exact ⟨h0, h⟩
  · exact ⟨Nat.zero_le _, fun _ _ => ⟨rfl, rfl⟩, fun j hj => absurd hj (Nat.not_lt_zero j)⟩

theorem lane_getElem (a : lanes.Lanes4) (k : Fin 4) :
    (Array.make 4#usize [lane 0 a, lane 1 a, lane 2 a, lane 3 a]).val[k.val]! = lane k a := by
  match k with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl

/-- `lane_ladders` runs the ladder of `done` leading points, at most all of them. -/
theorem lane_ladders_spec (k : Array Std.U8 32#usize) (io : Slice (Array Std.U8 32#usize))
    (h32 : io.val.length ≤ 32) (x z : Array field.FieldElement 32#usize) :
    batch.lane_ladders k io x z ⦃ r =>
      r.1.val ≤ io.val.length ∧ LaddersOf k io r.1.val r.2.1 r.2.2 ⦄ := by
  have hlen : (Slice.len io).val = io.val.length := Slice.len_val io
  unfold batch.lane_ladders batch.lane_ladders_loop0
  apply loop.spec_decr_nat
    (fun (s : Array field.FieldElement 32#usize × Array field.FieldElement 32#usize × Std.Usize) =>
      io.val.length - s.2.2.val)
    (fun s => s.2.2.val ≤ io.val.length ∧ LaddersOf k io s.2.2.val s.1 s.2.1)
  · rintro ⟨x, z, d⟩ ⟨hd, h⟩
    simp only at hd h ⊢
    unfold batch.lane_ladders_loop0.body
    rw [lanes_eq]
    dsimp only
    step as ⟨left, hleft⟩
    split
    · have h4 : d.val + 4 ≤ io.val.length := by scalar_tac
      unfold ecc_25519.field.radix25.FieldElement.ZERO
      rw [bind_ok]
      step with group_read_spec io d h4 (by omega) _ as ⟨us, hus⟩
      step with from_elements_spec us as ⟨l, hl⟩
      have hu : Elems l fun j => pointU io (d.val + j.val) := by
        intro j
        have := hus j.val j.isLt
        rw [getElem!_pos us.val j.val (by rw [Array.length_eq]; exact j.isLt)] at this
        rw [hl j, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [Array.length_eq]; exact j.isLt)]
        exact this
      step with lanes_ladder_spec k hu as ⟨x2, z2, hx2, hz2⟩
      step with to_elements_spec x2 as ⟨xs, hxs⟩
      step with to_elements_spec z2 as ⟨zs, hzs⟩
      step with group_write_spec d (by omega) xs zs x z as ⟨x1, z1, hlow, hnew⟩
      step with lanes_wipe_spec x2
      step with lanes_wipe_spec z2
      step with wipe_spec ecc_25519.field.FieldElement.Insts.Ct_wipeWipePlain
        ecc_25519.wasm32.field.radix25.FieldElement.ZERO rfl xs
      step with wipe_spec ecc_25519.field.FieldElement.Insts.Ct_wipeWipePlain
        ecc_25519.wasm32.field.radix25.FieldElement.ZERO rfl zs
      step as ⟨d1, hd1⟩
      refine ⟨by omega, fun j hj => ?_, by omega⟩
      by_cases hjd : j < d.val
      · rw [(hlow j hjd).1, (hlow j hjd).2]; exact h j hjd
      · obtain ⟨m, rfl⟩ : ∃ m, j = d.val + m := ⟨j - d.val, by omega⟩
        have hm : m < 4 := by omega
        rw [(hnew m hm).1, (hnew m hm).2, hxs, hzs, lane_getElem x2 ⟨m, hm⟩,
          lane_getElem z2 ⟨m, hm⟩]
        exact ⟨hx2 ⟨m, hm⟩, hz2 ⟨m, hm⟩⟩
    · rw [WP.spec_ok]
      exact ⟨hd, h⟩
  · exact ⟨Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero j)⟩

/-! ## A chunk -/

theorem chunk_eq : batch.CHUNK = 32#usize := by unfold batch.CHUNK; rfl

theorem chunk_ladders_spec (k : Array Std.U8 32#usize) (io : Slice (Array Std.U8 32#usize))
    (len : Std.Usize) (hlen : len.val = io.val.length) (h32 : len.val ≤ 32)
    (x z : Array field.FieldElement 32#usize) (d : Std.Usize) (hd : d.val ≤ len.val)
    (h0 : LaddersOf k io d.val x z) :
    batch.run_chunk_loop0 k io len x z d ⦃ r => LaddersOf k io len.val r.1 r.2 ⦄ := by
  unfold batch.run_chunk_loop0
  apply loop.spec_decr_nat
    (fun (s : Array field.FieldElement 32#usize × Array field.FieldElement 32#usize × Std.Usize) =>
      len.val - s.2.2.val)
    (fun s => s.2.2.val ≤ len.val ∧ LaddersOf k io s.2.2.val s.1 s.2.1)
  · rintro ⟨x, z, i⟩ ⟨hi, h⟩
    simp only at hi h ⊢
    unfold batch.run_chunk_loop0.body
    split
    · rename_i hlt
      have hlt : i.val < len.val := by scalar_tac
      have hl : ∀ a : Array field.FieldElement 32#usize, i.val < a.length := fun a => by
        show i.val < a.val.length
        rw [Array.length_eq]; exact lt_of_lt_of_le hlt h32
      have set_get : ∀ (a : Array field.FieldElement 32#usize) (v : field.FieldElement) (j : Nat),
          (a.set i v).val[j]! = if j = i.val then v else a.val[j]! := fun a v j => by
        rw [Array.set_val_eq, getElem!_set_eq _ _ _ _ (hl a)]
      step with Slice.index_usize_spec io i (show i.val < io.val.length by omega) as ⟨a, ha⟩
      rw [← getElem!_pos] at ha
      step with fe_from_bytes_spec a as ⟨fe, hb, hr⟩
      have hfe : Elem fe ((leNat a % 2 ^ 255 : Nat) : F) := ⟨bounded_carried hb, hr⟩
      step with ladder_spec k hfe as ⟨x2, z2, hx2, hz2⟩
      step with Array.update_spec x i x2 (hl x) as ⟨x1, hx1⟩
      step with Array.update_spec z i z2 (hl z) as ⟨z1, hz1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, fun j hj => ?_, by omega⟩
      rw [hx1, hz1, set_get, set_get]
      by_cases hji : j = i.val
      · subst hji
        rw [ite_eq_left rfl, ite_eq_left rfl, pointU, ← ha]
        exact ⟨hx2, hz2⟩
      · rw [ite_eq_right hji, ite_eq_right hji]
        exact h j (by omega)
    · simp only [WP.spec_ok]
      have : i.val = len.val := by scalar_tac
      rwa [this] at h
  · exact ⟨hd, h0⟩

theorem chunk_encode_spec (io : Slice (Array Std.U8 32#usize)) (len : Std.Usize)
    (hlen : len.val = io.val.length) (h32 : len.val ≤ 32) (V : Nat → F)
    (x z : Array field.FieldElement 32#usize)
    (hV : ∀ j < len.val, ∃ a b : F, Elem (x.val[j]!) a ∧ Elem (z.val[j]!) b ∧ a * b = V j) :
    batch.run_chunk_loop1 io len x z 0#usize ⦃ r =>
      r.val.length = len.val ∧ ∀ j < len.val, leNat (r.val[j]!) = (V j).val ⦄ := by
  unfold batch.run_chunk_loop1
  apply loop.spec_decr_nat
    (fun (s : Slice (Array Std.U8 32#usize) × Std.Usize) => len.val - s.2.val)
    (fun s => s.2.val ≤ len.val ∧ s.1.val.length = len.val ∧
      ∀ j < s.2.val, leNat (s.1.val[j]!) = (V j).val)
  · rintro ⟨io, i⟩ ⟨hi, hl, h⟩
    simp only at hi hl h ⊢
    unfold batch.run_chunk_loop1.body
    split
    · rename_i hlt
      have hlt : i.val < len.val := by scalar_tac
      have hl' : ∀ a : Array field.FieldElement 32#usize, i.val < a.length := fun a => by
        show i.val < a.val.length
        rw [Array.length_eq]; exact lt_of_lt_of_le hlt h32
      obtain ⟨a, b, ha, hb, hab⟩ := hV i.val hlt
      step with Array.index_usize_spec x i (hl' x) as ⟨fe, hfe⟩
      step with Array.index_usize_spec z i (hl' z) as ⟨fe1, hfe1⟩
      rw [← getElem!_pos] at hfe hfe1
      rw [← hfe] at ha
      rw [← hfe1] at hb
      step with fe_mul ha hb as ⟨fe2, hfe2⟩
      step with fe_to_bytes_spec hfe2 as ⟨o, ho⟩
      step with Slice.update_spec io i o (show i.val < io.val.length by rw [hl]; exact hlt)
        as ⟨s, hs⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, ?_, fun j hj => ?_, by omega⟩
      · rw [hs, Slice.set_val_eq, List.length_set]; exact hl
      · rw [hs, Slice.set_val_eq, getElem!_set_eq _ _ _ _ (by rw [hl]; exact hlt)]
        by_cases hji : j = i.val
        · subst hji; rw [ite_eq_left rfl, ho, hab]
        · rw [ite_eq_right hji]; exact h j (by omega)
    · simp only [WP.spec_ok]
      have : i.val = len.val := by scalar_tac
      rw [this] at h
      exact ⟨hl, h⟩
  · exact ⟨Nat.zero_le _, hlen.symm, fun j hj => absurd hj (Nat.not_lt_zero j)⟩

/-- `run_chunk` encodes `ratio` for each of its at most 32 points. -/
theorem run_chunk_spec (k : Array Std.U8 32#usize) (io : Slice (Array Std.U8 32#usize))
    (h32 : io.val.length ≤ 32) :
    batch.run_chunk k io ⦃ r => r.val.length = io.val.length ∧
      ∀ j < io.val.length, leNat (r.val[j]!) = (ratio (leNat k) (io.val[j]!)).val ⦄ := by
  have hlen : (Slice.len io).val = io.val.length := Slice.len_val io
  unfold batch.run_chunk
  rw [chunk_eq]
  dsimp only
  step with massert_spec (Slice.len io ≤ 32#usize) (by scalar_tac)
  unfold ecc_25519.field.radix25.FieldElement.ZERO
  simp only [bind_ok]
  step with lane_ladders_spec k io (by omega) _ _ as ⟨done, x1, z1, hd, h1⟩
  step with chunk_ladders_spec k io (Slice.len io) hlen (by omega) x1 z1 done (by omega) h1
    as ⟨x2, z2, h2⟩
  step with invert_batch_spec (Slice.len io) (by omega) x2 z2 (fun j hj => (h2 j hj).1)
    (fun j hj => (h2 j hj).2) as ⟨x3, z3, h3⟩
  step with chunk_encode_spec io (Slice.len io) hlen (by omega)
    (fun j => ratio (leNat k) (io.val[j]!)) x3 z3 h3 as ⟨io1, hl1, hio1⟩
  step with wipe_spec ecc_25519.field.FieldElement.Insts.Ct_wipeWipePlain
    ecc_25519.wasm32.field.radix25.FieldElement.ZERO rfl x3
  step with wipe_spec ecc_25519.field.FieldElement.Insts.Ct_wipeWipePlain
    ecc_25519.wasm32.field.radix25.FieldElement.ZERO rfl z3
  rw [hlen] at hl1 hio1
  exact ⟨hl1, hio1⟩

/-! ## The batch -/

theorem batch_loop_spec (k : Array Std.U8 32#usize) (points : Slice (Array Std.U8 32#usize)) :
    batch.x25519_batch_in_place_loop points k 0#usize ⦃ r =>
      r.val.length = points.val.length ∧ ∀ j < points.val.length,
        leNat (r.val[j]!) = (ratio (leNat k) (points.val[j]!)).val ⦄ := by
  unfold batch.x25519_batch_in_place_loop
  apply loop.spec_decr_nat
    (fun (s : Slice (Array Std.U8 32#usize) × Std.Usize) => points.val.length - s.2.val)
    (fun s => s.2.val ≤ points.val.length ∧ s.1.val.length = points.val.length ∧
      (∀ j < s.2.val, leNat (s.1.val[j]!) = (ratio (leNat k) (points.val[j]!)).val) ∧
      ∀ j < points.val.length, s.2.val ≤ j → s.1.val[j]! = points.val[j]!)
  · rintro ⟨pts, start⟩ ⟨hs, hl, hd, hr⟩
    simp only at hs hl hd hr ⊢
    have hlen : (Slice.len pts).val = points.val.length := (Slice.len_val pts).trans hl
    unfold batch.x25519_batch_in_place_loop.body
    rw [chunk_eq]
    dsimp only
    split
    · rename_i hlt
      have hlt : start.val < points.val.length := by rw [← hlen]; exact hlt
      step as ⟨i2, hi2⟩
      have hi2 : i2.val = points.val.length - start.val := by omega
      apply WP.spec_bind (Pₘ := fun e : Std.Usize => start.val < e.val ∧
        e.val ≤ points.val.length ∧ e.val ≤ start.val + 32)
      · split
        · rename_i h
          have h : i2.val < 32 := h
          rw [WP.spec_ok]
          omega
        · rename_i h
          have h : ¬ i2.val < 32 := h
          step as ⟨e, he⟩
          have he : e.val = start.val + 32 := he
          omega
      · rintro e ⟨he1, he2, he3⟩
        step with core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
          { start := start, «end» := e } pts he1.le (show e.val ≤ pts.val.length by omega)
          as ⟨s, back, hsv, hsl, hback⟩
        have hsl : s.val.length = e.val - start.val := hsl
        step with run_chunk_spec k s (by omega) as ⟨s1, hl1, h1⟩
        have hget : ∀ j < s.val.length, s.val[j]! = points.val[start.val + j]! := fun j hj => by
          rw [hsv, List.getElem!_slice _ _ _ _ (by omega)]
          exact hr _ (by omega) (by omega)
        have hv : (back s1).val = pts.val.setSlice! start.val s1.val := by
          rw [hback, Slice.setSlice!_val]
        refine ⟨he2, ?_, fun j hj => ?_, fun j hj hej => ?_, by omega⟩
        · rw [hv, List.length_setSlice!]; exact hl
        · rw [hv]
          by_cases hjs : j < start.val
          · rw [List.getElem!_setSlice!_prefix _ _ _ _ hjs]; exact hd j hjs
          · rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega), h1 _ (by omega),
              hget _ (by omega), show start.val + (j - start.val) = j by omega]
        · rw [hv, List.getElem!_setSlice!_suffix _ _ _ _ (by omega)]
          exact hr j hj (by omega)
    · rename_i hge
      have hge : ¬ start.val < (Slice.len pts).val := hge
      simp only [WP.spec_ok]
      have : start.val = points.val.length := by omega
      rw [this] at hd
      exact ⟨hl, hd⟩
  · exact ⟨Nat.zero_le _, rfl, fun j hj => absurd hj (Nat.not_lt_zero j), fun _ _ _ => rfl⟩

theorem x25519_batch_in_place_spec (k : Array Std.U8 32#usize)
    (points : Slice (Array Std.U8 32#usize)) :
    batch.x25519_batch_in_place k points ⦃ out => BatchOf k points.val out.val ⦄ := by
  unfold batch.x25519_batch_in_place
  step with guard_set_spec
  step with clamp_spec k as ⟨kc, hdec, h254, h0, h1, h2⟩
  step with batch_loop_spec kc points as ⟨r, hl, hr⟩
  step with wipe_spec U8.Insts.Ct_wipeWipePlain 0#u8 rfl kc
  have hO : ∀ j < points.val.length, octets (r.val[j]!) =
      Ecc.Spec.X25519.x25519 (octets k) (octets (points.val[j]!)) := fun j hj => by
    unfold Ecc.Spec.X25519.x25519
    rw [show Ecc.Spec.X25519.bits = 255 from rfl, hdec, decodeUCoordinate_eq]
    apply encodeUCoordinate_eq
    rw [hr j hj, ratio, ladder_value _ _ h254 h0 h1 h2]
    show ZMod.val ((_ : Nat) : ZMod Ecc.Spec.X25519.p) = _
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Fp.isLt _)]
  refine ⟨hl, fun j hj => ?_, ?_⟩
  · exact WP.spec_mono (x25519_spec k (points.val[j]!)) fun o ho =>
      octets_injective (ho.trans (hO j hj).symm)
  · unfold Ecc.Spec.X25519.x25519Batch
    apply List.ext_getElem
    · simp [hl]
    · intro j h1 h2
      have hj : j < points.val.length := by simpa using h2
      have := hO j hj
      rw [getElem!_pos points.val j hj,
        getElem!_pos r.val j (show j < r.val.length by omega)] at this
      simpa using this

/-- **`x25519_batch`**: with as many output slots as points, every slot gets what `x25519`
returns for its point; otherwise the lengths are reported and nothing is written. -/
theorem x25519_batch_spec (k : Array Std.U8 32#usize)
    (points out : Slice (Array Std.U8 32#usize)) :
    batch.x25519_batch k points out ⦃ r =>
      if points.val.length = out.val.length then
        r.1 = core.result.Result.Ok () ∧ BatchOf k points.val r.2.val
      else r = (core.result.Result.Err
        { points := Slice.len points, outputs := Slice.len out }, out) ⦄ := by
  have hp : (Slice.len points).val = points.val.length := Slice.len_val points
  have ho : (Slice.len out).val = out.val.length := Slice.len_val out
  unfold batch.x25519_batch
  dsimp only
  by_cases h : points.val.length = out.val.length
  · have e : Slice.len points = Slice.len out := UScalar.eq_of_val_eq (by omega)
    rw [ite_eq_right (by simp [e])]
    simp only [h, ↓reduceIte]
    step with core.slice.Slice.copy_from_slice.step_spec _ out points h.symm as ⟨o1, ho1⟩
    rw [ho1]
    step with x25519_batch_in_place_spec k points as ⟨o2, ho2⟩
    exact ho2
  · have e : Slice.len points ≠ Slice.len out := fun he => h (by rw [← hp, ← ho, he])
    rw [ite_eq_left (by simpa using e)]
    simp only [h, ↓reduceIte, WP.spec_ok]

/-- **`x25519_batch_array`**: every element is what `x25519` returns for the point in its
place. -/
theorem x25519_batch_array_spec {N : Std.Usize} (k : Array Std.U8 32#usize)
    (points : Array (Array Std.U8 32#usize) N) :
    batch.x25519_batch_array k points ⦃ out => BatchOf k points.val out.val ⦄ := by
  unfold batch.x25519_batch_array
  step with Array.to_slice_mut_spec points as ⟨s, back, hs, hback⟩
  step with x25519_batch_in_place_spec k s as ⟨s1, h1⟩
  rw [hs] at h1
  rw [hback, Array.from_slice_val _ _ (h1.1.trans (Array.length_eq points))]
  exact h1

end x25519.wasm32.simd128
