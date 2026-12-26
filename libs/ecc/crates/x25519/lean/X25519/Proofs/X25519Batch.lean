/-
`src/batch.rs`: many X25519 evaluations under one scalar. `invert_batch` replaces each `z`
by `1/z` with one inversion (Montgomery's trick), `run_chunk` evaluates at most 32 points that
way, and `x25519_batch_in_place`, `x25519_batch` and `x25519_batch_array` return, for every
point, the octets that `x25519` returns for it, which are RFC 7748 §5's `X25519(k, u)`.
-/
import X25519.Proofs.LadderX25519

open Aeneas Aeneas.Std Result

namespace x25519

open _root_.ecc_25519

open Ecc25519 Ecc25519.Ladder Ecc.Spec Ecc.Spec.Montgomery x25519

local instance : Inhabited field.FieldElement := ⟨field.radix51.FieldElement.ZERO⟩

/-! ## Montgomery's trick -/

/-- What `invert_batch` inverts in place of `z`: 1 for 0. -/
def nz (z : F) : F := if z = 0 then 1 else z

theorem nz_ne (z : F) : nz z ≠ 0 := by
  unfold nz; split
  · exact one_ne_zero
  · assumption

/-- The product of the first `n` factors. -/
def prodTo (Z : Nat → F) (n : Nat) : F := ∏ j ∈ Finset.range n, nz (Z j)

theorem prodTo_succ (Z : Nat → F) (n : Nat) : prodTo Z (n + 1) = prodTo Z n * nz (Z n) :=
  Finset.prod_range_succ _ _

theorem prodTo_ne (Z : Nat → F) (n : Nat) : prodTo Z n ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => nz_ne _

/-- The first loop's state before pass `i`. -/
def Forward (X Z : Nat → F) (n i : Nat) (x z pre : Array field.FieldElement 32#usize)
    (acc : field.FieldElement) : Prop :=
  (∀ j < n, Elem (x.val[j]!) (if j < i then (if Z j = 0 then 0 else X j) else X j)) ∧
    (∀ j < n, Elem (z.val[j]!) (if j < i then nz (Z j) else Z j)) ∧
    (∀ j < i, Elem (pre.val[j]!) (prodTo Z j)) ∧ Elem acc (prodTo Z i)

theorem select_zero {a b : field.FieldElement} {x y : F} (ha : Elem a x) (hb : Elem b y)
    {c : _root_.ct_choice.choice.Choice} {P : Prop} [Decidable P] (hc : Ch c P) :
    field.radix51.FieldElement.select a b c ⦃ r => Elem r (if P then y else x) ⦄ := by
  apply WP.spec_mono (fe_select_spec a b c hc.1)
  rintro r rfl
  by_cases h : c.val = 0
  · rw [ite_eq_left h, ite_eq_right (fun hP => hc.2.mpr hP h)]; exact ha
  · rw [ite_eq_right h, ite_eq_left (hc.2.mp h)]; exact hb

theorem invert_loop_forward {X Z : Nat → F} (n : Std.Usize) (hn : n.val ≤ 32)
    (x z pre : Array field.FieldElement 32#usize) (acc : field.FieldElement) (i : Std.Usize)
    (hi : i.val ≤ n.val) (h : Forward X Z n.val i.val x z pre acc) :
    x25519.batch.invert_batch_loop0 field.radix51.FieldElement.ZERO field.radix51.FieldElement.ONE
      x z n pre acc i ⦃ r =>
      r.2.2.2.2.val = n.val ∧ Forward X Z n.val n.val r.1 r.2.1 r.2.2.1 r.2.2.2.1 ⦄ := by
  unfold x25519.batch.invert_batch_loop0
  apply loop.spec_decr_nat
    (fun (s : Array field.FieldElement 32#usize × Array field.FieldElement 32#usize ×
      Array field.FieldElement 32#usize × field.FieldElement × Std.Usize) =>
        n.val - s.2.2.2.2.val)
    (fun s => s.2.2.2.2.val ≤ n.val ∧ Forward X Z n.val s.2.2.2.2.val s.1 s.2.1 s.2.2.1 s.2.2.2.1)
  · rintro ⟨x, z, pre, acc, i⟩ ⟨hi, hx, hz, hp, ha⟩
    simp only at hi hx hz hp ha ⊢
    unfold x25519.batch.invert_batch_loop0.body
    split
    · rename_i hlt
      have hlt : i.val < n.val := by scalar_tac
      have hi32 : i.val < 32 := by omega
      have hl : ∀ a : Array field.FieldElement 32#usize, i.val < a.length := fun a => by
        show i.val < a.val.length
        rw [Array.length_eq]; exact hi32
      have set_get : ∀ (a : Array field.FieldElement 32#usize) (v : field.FieldElement) (j : Nat),
          (a.set i v).val[j]! = if j = i.val then v else a.val[j]! := fun a v j => by
        rw [Array.set_val_eq, x25519.getElem!_set_eq _ _ _ _ (hl a)]
      have hzi := hz i.val hlt
      have hxi := hx i.val hlt
      rw [ite_eq_right (lt_irrefl _)] at hzi hxi
      step with Array.index_usize_spec z i (hl z) as ⟨fe, hfe⟩
      rw [← getElem!_pos] at hfe
      rw [← hfe] at hzi
      step with fe_is_zero hzi as ⟨c, hc⟩
      step with select_zero hzi one_elem hc as ⟨fe1, hfe1⟩
      step with Array.update_spec z i fe1 (hl z) as ⟨z1, hz1⟩
      step with Array.index_usize_spec x i (hl x) as ⟨fe2, hfe2⟩
      rw [← getElem!_pos] at hfe2
      rw [← hfe2] at hxi
      step with select_zero hxi zero_elem hc as ⟨fe3, hfe3⟩
      step with Array.update_spec x i fe3 (hl x) as ⟨x1, hx1⟩
      step with Array.update_spec pre i acc (hl pre) as ⟨pre1, hpre1⟩
      step with Array.index_usize_spec z1 i (hl z1) as ⟨fe4, hfe4⟩
      have e4 : fe4 = fe1 := by rw [hfe4, ← getElem!_pos, hz1, set_get, ite_eq_left rfl]
      rw [← show nz (Z i.val) = if Z i.val = 0 then 1 else Z i.val from rfl] at hfe1
      rw [e4]
      step with fe_mul ha hfe1 as ⟨acc1, hacc1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, ?_⟩, by omega⟩
      · rw [hx1, set_get, hi1]
        by_cases hji : j = i.val
        · subst hji; rw [ite_eq_left rfl, ite_eq_left (by omega)]; exact hfe3
        · rw [ite_eq_right hji]
          have := hx j hj
          by_cases hj' : j < i.val
          · rw [ite_eq_left hj'] at this; rw [ite_eq_left (by omega)]; exact this
          · rw [ite_eq_right hj'] at this; rw [ite_eq_right (by omega)]; exact this
      · rw [hz1, set_get, hi1]
        by_cases hji : j = i.val
        · subst hji; rw [ite_eq_left rfl, ite_eq_left (by omega)]; exact hfe1
        · rw [ite_eq_right hji]
          have := hz j hj
          by_cases hj' : j < i.val
          · rw [ite_eq_left hj'] at this; rw [ite_eq_left (by omega)]; exact this
          · rw [ite_eq_right hj'] at this; rw [ite_eq_right (by omega)]; exact this
      · rw [hpre1, set_get]
        by_cases hji : j = i.val
        · subst hji; rw [ite_eq_left rfl]; exact ha
        · rw [ite_eq_right hji]; exact hp j (by omega)
      · rw [hi1, prodTo_succ]; exact hacc1
    · simp only [WP.spec_ok]
      have hin : i.val = n.val := by scalar_tac
      rw [hin] at hx hz hp ha
      exact ⟨hin, hx, hz, hp, ha⟩
  · exact ⟨hi, h⟩

theorem invert_loop_back {Z : Nat → F} (n : Nat) (hn : n ≤ 32)
    (z pre : Array field.FieldElement 32#usize) (inv : field.FieldElement) (i : Std.Usize)
    (hi : i.val = n) (hz : ∀ j < n, Elem (z.val[j]!) (nz (Z j)))
    (hp : ∀ j < n, Elem (pre.val[j]!) (prodTo Z j)) (hv : Elem inv (prodTo Z n)⁻¹) :
    x25519.batch.invert_batch_loop1 z pre i inv ⦃ r =>
      ∀ j < n, Elem (r.1.val[j]!) (nz (Z j))⁻¹ ⦄ := by
  unfold x25519.batch.invert_batch_loop1
  apply loop.spec_decr_nat
    (fun (s : Array field.FieldElement 32#usize × Std.Usize × field.FieldElement) => s.2.1.val)
    (fun s => s.2.1.val ≤ n ∧
      (∀ j < n, Elem (s.1.val[j]!) (if j < s.2.1.val then nz (Z j) else (nz (Z j))⁻¹)) ∧
      Elem s.2.2 (prodTo Z s.2.1.val)⁻¹)
  · rintro ⟨z, i, inv⟩ ⟨hi, hz, hv⟩
    simp only at hi hz hv ⊢
    unfold x25519.batch.invert_batch_loop1.body
    split
    · step as ⟨i1, hi1⟩
      have hi1 : i.val = i1.val + 1 := by scalar_tac
      have hzi := hz i1.val (by omega)
      rw [ite_eq_left (by omega)] at hzi
      have hpi := hp i1.val (by omega)
      step with Array.index_usize_spec pre i1 (by simp; omega) as ⟨fe, hfe⟩
      rw [← getElem!_pos] at hfe
      rw [← hfe] at hpi
      step with fe_mul hv hpi as ⟨w, hw⟩
      step with Array.index_usize_spec z i1 (by simp; omega) as ⟨fe1, hfe1⟩
      rw [← getElem!_pos] at hfe1
      rw [← hfe1] at hzi
      step with fe_mul hv hzi as ⟨inv1, hinv1⟩
      step with Array.update_spec z i1 w (by simp; omega) as ⟨z1, hz1⟩
      have hP := prodTo_ne Z i1.val
      have hN := nz_ne (Z i1.val)
      rw [hi1, prodTo_succ] at hw hinv1
      refine ⟨by omega, fun j hj => ?_, ?_, by omega⟩
      · rw [hz1, Array.set_val_eq, x25519.getElem!_set_eq _ _ _ _ (by simp; omega)]
        by_cases hji : j = i1.val
        · subst hji
          rw [ite_eq_left rfl, ite_eq_right (lt_irrefl _)]
          convert hw using 1
          field_simp
        · rw [ite_eq_right hji]
          have := hz j hj
          by_cases hl : j < i1.val
          · rw [ite_eq_left (by omega)] at this; rw [ite_eq_left hl]; exact this
          · rw [ite_eq_right (by omega)] at this; rw [ite_eq_right hl]; exact this
      · convert hinv1 using 1
        field_simp
    · simp only [WP.spec_ok]
      have hi0 : i.val = 0 := by scalar_tac
      intro j hj
      have := hz j hj
      rwa [hi0, ite_eq_right (Nat.not_lt_zero _)] at this
  · refine ⟨hi.le, fun j hj => ?_, hi ▸ hv⟩
    rw [ite_eq_left (by simpa [hi] using hj)]
    exact hz j hj

/-- `invert_batch`: the products `x z` of its outputs are `x / z`, with `1/0 = 0`, for each of
the first `n` pairs. -/
theorem invert_batch_spec {X Z : Nat → F} (n : Std.Usize) (hn : n.val ≤ 32)
    (x z : Array field.FieldElement 32#usize) (hx : ∀ j < n.val, Elem (x.val[j]!) (X j))
    (hz : ∀ j < n.val, Elem (z.val[j]!) (Z j)) :
    x25519.batch.invert_batch x z n ⦃ r => ∀ j < n.val, ∃ a b : F,
      Elem (r.1.val[j]!) a ∧ Elem (r.2.val[j]!) b ∧ a * b = X j * (Z j)⁻¹ ⦄ := by
  unfold x25519.batch.invert_batch ecc_25519.field.radix51.FieldElement.ZERO
    ecc_25519.field.radix51.FieldElement.ONE
  simp only [bind_ok]
  step with invert_loop_forward (X := X) (Z := Z) n hn x z
    (Array.repeat 32#usize field.radix51.FieldElement.ZERO) field.radix51.FieldElement.ONE 0#usize
    (by simp) ⟨fun j hj => by simpa using hx j hj, fun j hj => by simpa using hz j hj,
      fun j hj => by simp at hj, by simpa [prodTo] using one_elem⟩
    as ⟨x1, z1, pre1, acc, i, hi, hF⟩
  obtain ⟨hx1, hz1, hp1, ha⟩ := hF
  step with fe_invert ha as ⟨inv, hinv⟩
  step with invert_loop_back (Z := Z) n.val hn z1 pre1 inv i hi
    (fun j hj => by simpa [hj] using hz1 j hj) hp1 hinv as ⟨z2, inv1, hz2⟩
  step with wipe_spec ecc_25519.field.FieldElement.Insts.Ct_wipeWipePlain field.radix51.FieldElement.ZERO
    rfl pre1
  step with fe_wipe_spec acc
  step with fe_wipe_spec inv1
  intro j hj
  have h1 := hx1 j hj
  rw [ite_eq_left hj] at h1
  refine ⟨_, _, h1, hz2 j hj, ?_⟩
  unfold nz
  by_cases h0 : Z j = 0 <;> simp [h0]

/-! ## A chunk -/

/-- The field value `x25519` encodes for the scalar `K` and the octets `u`. -/
def ratio (K : Nat) (u : Array Std.U8 32#usize) : F :=
  (rustLadder a24F K ((leNat u % 2 ^ 255 : Nat) : F)).1 *
    (rustLadder a24F K ((leNat u % 2 ^ 255 : Nat) : F)).2⁻¹

theorem chunk_eq : x25519.batch.CHUNK = 32#usize := by unfold x25519.batch.CHUNK; rfl

theorem chunk_ladders_spec (k : Array Std.U8 32#usize) (io : Slice (Array Std.U8 32#usize))
    (len : Std.Usize) (hlen : len.val = io.val.length) (h32 : len.val ≤ 32)
    (x z : Array field.FieldElement 32#usize) :
    x25519.batch.run_chunk_loop0 k io len x z 0#usize ⦃ r => ∀ j < len.val,
      Elem (r.1.val[j]!) (rustLadder a24F (leNat k) ((leNat (io.val[j]!) % 2 ^ 255 : Nat) : F)).1 ∧
      Elem (r.2.val[j]!)
        (rustLadder a24F (leNat k) ((leNat (io.val[j]!) % 2 ^ 255 : Nat) : F)).2 ⦄ := by
  unfold x25519.batch.run_chunk_loop0
  apply loop.spec_decr_nat
    (fun (s : Array field.FieldElement 32#usize × Array field.FieldElement 32#usize × Std.Usize) =>
      len.val - s.2.2.val)
    (fun s => s.2.2.val ≤ len.val ∧ ∀ j < s.2.2.val,
      Elem (s.1.val[j]!) (rustLadder a24F (leNat k) ((leNat (io.val[j]!) % 2 ^ 255 : Nat) : F)).1 ∧
      Elem (s.2.1.val[j]!)
        (rustLadder a24F (leNat k) ((leNat (io.val[j]!) % 2 ^ 255 : Nat) : F)).2)
  · rintro ⟨x, z, i⟩ ⟨hi, h⟩
    simp only at hi h ⊢
    unfold x25519.batch.run_chunk_loop0.body
    split
    · rename_i hlt
      have hlt : i.val < len.val := by scalar_tac
      have hl : ∀ a : Array field.FieldElement 32#usize, i.val < a.length := fun a => by
        show i.val < a.val.length
        rw [Array.length_eq]; exact lt_of_lt_of_le hlt h32
      have set_get : ∀ (a : Array field.FieldElement 32#usize) (v : field.FieldElement) (j : Nat),
          (a.set i v).val[j]! = if j = i.val then v else a.val[j]! := fun a v j => by
        rw [Array.set_val_eq, x25519.getElem!_set_eq _ _ _ _ (hl a)]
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
        rw [ite_eq_left rfl, ite_eq_left rfl, ← ha]
        exact ⟨hx2, hz2⟩
      · rw [ite_eq_right hji, ite_eq_right hji]
        exact h j (by omega)
    · simp only [WP.spec_ok]
      have : i.val = len.val := by scalar_tac
      rwa [this] at h
  · exact ⟨Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero j)⟩

theorem chunk_encode_spec (io : Slice (Array Std.U8 32#usize)) (len : Std.Usize)
    (hlen : len.val = io.val.length) (h32 : len.val ≤ 32) (V : Nat → F)
    (x z : Array field.FieldElement 32#usize)
    (hV : ∀ j < len.val, ∃ a b : F, Elem (x.val[j]!) a ∧ Elem (z.val[j]!) b ∧ a * b = V j) :
    x25519.batch.run_chunk_loop1 io len x z 0#usize ⦃ r =>
      r.val.length = len.val ∧ ∀ j < len.val, leNat (r.val[j]!) = (V j).val ⦄ := by
  unfold x25519.batch.run_chunk_loop1
  apply loop.spec_decr_nat
    (fun (s : Slice (Array Std.U8 32#usize) × Std.Usize) => len.val - s.2.val)
    (fun s => s.2.val ≤ len.val ∧ s.1.val.length = len.val ∧
      ∀ j < s.2.val, leNat (s.1.val[j]!) = (V j).val)
  · rintro ⟨io, i⟩ ⟨hi, hl, h⟩
    simp only at hi hl h ⊢
    unfold x25519.batch.run_chunk_loop1.body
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
      · rw [hs, Slice.set_val_eq, x25519.getElem!_set_eq _ _ _ _ (by rw [hl]; exact hlt)]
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
    x25519.batch.run_chunk k io ⦃ r => r.val.length = io.val.length ∧
      ∀ j < io.val.length, leNat (r.val[j]!) = (ratio (leNat k) (io.val[j]!)).val ⦄ := by
  have hlen : (Slice.len io).val = io.val.length := Slice.len_val io
  unfold x25519.batch.run_chunk ecc_25519.field.radix51.FieldElement.ZERO
  rw [chunk_eq]
  simp only [bind_ok]
  step with massert_spec (Slice.len io ≤ 32#usize) (by scalar_tac)
  unfold x25519.batch.lane_ladders
  simp only [bind_ok]
  step with chunk_ladders_spec k io (Slice.len io) hlen (by omega) _ _ as ⟨x2, z2, h2⟩
  step with invert_batch_spec (Slice.len io) (by omega) x2 z2 (fun j hj => (h2 j hj).1)
    (fun j hj => (h2 j hj).2) as ⟨x3, z3, h3⟩
  step with chunk_encode_spec io (Slice.len io) hlen (by omega)
    (fun j => ratio (leNat k) (io.val[j]!)) x3 z3 h3 as ⟨io1, hl1, hio1⟩
  step with wipe_spec ecc_25519.field.FieldElement.Insts.Ct_wipeWipePlain field.radix51.FieldElement.ZERO
    rfl x3
  step with wipe_spec ecc_25519.field.FieldElement.Insts.Ct_wipeWipePlain field.radix51.FieldElement.ZERO
    rfl z3
  rw [hlen] at hl1 hio1
  exact ⟨hl1, hio1⟩

/-! ## The batch -/

theorem batch_loop_spec (k : Array Std.U8 32#usize) (points : Slice (Array Std.U8 32#usize)) :
    x25519.batch.x25519_batch_in_place_loop points k 0#usize ⦃ r =>
      r.val.length = points.val.length ∧ ∀ j < points.val.length,
        leNat (r.val[j]!) = (ratio (leNat k) (points.val[j]!)).val ⦄ := by
  unfold x25519.batch.x25519_batch_in_place_loop
  apply loop.spec_decr_nat
    (fun (s : Slice (Array Std.U8 32#usize) × Std.Usize) => points.val.length - s.2.val)
    (fun s => s.2.val ≤ points.val.length ∧ s.1.val.length = points.val.length ∧
      (∀ j < s.2.val, leNat (s.1.val[j]!) = (ratio (leNat k) (points.val[j]!)).val) ∧
      ∀ j < points.val.length, s.2.val ≤ j → s.1.val[j]! = points.val[j]!)
  · rintro ⟨pts, start⟩ ⟨hs, hl, hd, hr⟩
    simp only at hs hl hd hr ⊢
    have hlen : (Slice.len pts).val = points.val.length := (Slice.len_val pts).trans hl
    unfold x25519.batch.x25519_batch_in_place_loop.body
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

theorem octets_injective {n : Std.Usize} {a b : Array Std.U8 n} (h : octets a = octets b) :
    a = b := by
  apply Aeneas.Std.Array.ext
  refine List.map_injective_iff.mpr (fun x y hxy => ?_) h
  apply UScalar.eq_of_val_eq
  rw [← w8_toNat x, hxy, w8_toNat]

/-- `out` holds, for each point, what one call of `x25519` returns for it, and that is RFC 7748
§5's `X25519`. -/
def BatchOf (k : Array Std.U8 32#usize) (points out : List (Array Std.U8 32#usize)) : Prop :=
  out.length = points.length ∧
    (∀ j < points.length, x25519.x25519 k (points[j]!) ⦃ o => o = out[j]! ⦄) ∧
    out.map octets = Ecc.Spec.X25519.x25519Batch (octets k) (points.map octets)

theorem x25519_batch_in_place_spec (k : Array Std.U8 32#usize)
    (points : Slice (Array Std.U8 32#usize)) :
    x25519.batch.x25519_batch_in_place k points ⦃ out => BatchOf k points.val out.val ⦄ := by
  unfold x25519.batch.x25519_batch_in_place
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
    x25519.batch.x25519_batch k points out ⦃ r =>
      if points.val.length = out.val.length then
        r.1 = core.result.Result.Ok () ∧ BatchOf k points.val r.2.val
      else r = (core.result.Result.Err
        { points := Slice.len points, outputs := Slice.len out }, out) ⦄ := by
  have hp : (Slice.len points).val = points.val.length := Slice.len_val points
  have ho : (Slice.len out).val = out.val.length := Slice.len_val out
  unfold x25519.batch.x25519_batch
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
    x25519.batch.x25519_batch_array k points ⦃ out => BatchOf k points.val out.val ⦄ := by
  unfold x25519.batch.x25519_batch_array
  step with Array.to_slice_mut_spec points as ⟨s, back, hs, hback⟩
  step with x25519_batch_in_place_spec k s as ⟨s1, h1⟩
  rw [hs] at h1
  rw [hback, Array.from_slice_val _ _ (h1.1.trans (Array.length_eq points))]
  exact h1

end x25519
