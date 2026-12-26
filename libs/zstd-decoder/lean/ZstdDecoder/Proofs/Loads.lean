/-
The `wild::Loads` model (FunsExternal.lean) under `fill`: `batch`, `Loads::next` and
`Loads::advance` keep every window inside the frame, and each window is the register
`Reader::load` would give (`load_window_spec`).
-/
module
public import ZstdDecoder.Proofs.Four
@[expose] public section
open Aeneas Aeneas.Std Result
open zstd_decoder.spec

namespace zstd_decoder

theorem usizeMin_le : ∀ (l : List Std.Usize) (m : Std.Usize), usizeMin l = some m → ∀ x ∈ l, m.val ≤ x.val
  | [], _, h, _, _ => by simp [usizeMin] at h
  | y :: ys, m, h, x, hx => by
    simp only [usizeMin, Option.some.injEq] at h
    have ih := usizeMin_le ys
    cases e : usizeMin ys with
    | none =>
      rw [e] at h; dsimp only at h
      have : ys = [] := by cases ys with | nil => rfl | cons _ _ => simp [usizeMin] at e
      subst this; subst h; simp at hx; subst hx; exact le_refl _
    | some m' =>
      rw [e] at h; dsimp only at h
      have hm := ih m' e
      rcases List.mem_cons.1 hx with hx | hx
      · subst hx; split at h <;> (subst h; scalar_tac)
      · have := hm x hx; split at h <;> (subst h; scalar_tac)

theorem usizeMax_ge : ∀ (l : List Std.Usize) (m : Std.Usize), usizeMax l = some m → ∀ x ∈ l, x.val ≤ m.val
  | [], _, h, _, _ => by simp [usizeMax] at h
  | y :: ys, m, h, x, hx => by
    simp only [usizeMax, Option.some.injEq] at h
    have ih := usizeMax_ge ys
    cases e : usizeMax ys with
    | none =>
      rw [e] at h; dsimp only at h
      have : ys = [] := by cases ys with | nil => rfl | cons _ _ => simp [usizeMax] at e
      subst this; subst h; simp at hx; subst hx; exact le_refl _
    | some m' =>
      rw [e] at h; dsimp only at h
      have hm := ih m' e
      rcases List.mem_cons.1 hx with hx | hx
      · subst hx; split at h <;> (subst h; scalar_tac)
      · have := hm x hx; split at h <;> (subst h; scalar_tac)

theorem arr4_mem {α : Type _} [Inhabited α] (A : Std.Array α 4#usize) (j : Nat) (hj : j < 4) :
    A.val[j]! ∈ A.val := by
  have hl : A.val.length = 4 := by have := A.property; simpa using this
  rw [getElem!_pos A.val j (by omega)]
  exact List.getElem_mem _

/-- `batch`: none, or as many windows as every reader may still load inside the frame, each a
move of at most 8 bytes apart. -/
theorem batch_spec (rs : Std.Array (Std.Usize × Std.U32) 4#usize) (len : Std.Usize) :
    wild.batch rs len ⦃ b => b.val = 0 ∨
      ∀ j < 4, (rs.val[j]!).1.val + 8 ≤ len.val ∧ (b.val - 1) * 8 ≤ (rs.val[j]!).1.val ⦄ := by
  unfold wild.batch
  have hcs := Usize.checked_sub_bv_spec len 8#usize
  revert hcs
  cases Usize.checked_sub len 8#usize with
  | none => intro _; simp
  | some last =>
    intro hcs
    obtain ⟨h8, hv, -⟩ := hcs
    dsimp only
    cases e1 : usizeMin (rs.val.map (·.1)) with
    | none => simp
    | some lowest =>
      cases e2 : usizeMax (rs.val.map (·.1)) with
      | none => simp
      | some highest =>
        dsimp only
        split
        · rename_i hle
          have hlw := usizeMin_le _ _ e1
          have hhg := usizeMax_ge _ _ e2
          step*
          right
          intro j hj
          have hm : (rs.val[j]!).1 ∈ rs.val.map (·.1) := List.mem_map_of_mem (arr4_mem rs j hj)
          have a1 := hlw _ hm
          have a2 := hhg _ hm
          have : (8#usize : Std.Usize).val = 8 := rfl
          have hle' : highest.val ≤ last.val := by scalar_tac
          refine ⟨by omega, ?_⟩
          rw [b_post, q_post, Nat.add_sub_cancel]
          have := Nat.div_mul_le_self lowest.val 8
          omega
        · simp

/-- A batch's loads: the frame is `new`'s; each reader stands at a frame bit, at or below where
the batch began; and while windows are left, each may still load that many, a move of at most
8 bytes apart, inside the frame. -/
def LoadsOk (ld : wild.Loads) (frame : Slice Std.U8) : Prop :=
  ld.len = Slice.len frame ∧ ∀ j < 4,
    (∃ q qb, RdOk (rdOf (ld.places.val[j]!)) q ∧ RdOk (rdOf (ld.before.val[j]!)) qb ∧ q ≤ qb) ∧
    (0 < ld.left.val → (ld.places.val[j]!).1.val + 8 ≤ frame.length ∧
      (ld.left.val - 1) * 8 ≤ (ld.places.val[j]!).1.val)

/-- A window `R` a reader at `p` loaded: the reader's eight bytes lie inside the frame, and from
any bit the reader stands at, the register holds the frame bits below it over a marker. -/
def Win (frame : Slice Std.U8) (p : Std.Usize × Std.U32) (R : Std.U64) : Prop :=
  p.1.val + 8 ≤ frame.length ∧ ∀ q, RdOk (rdOf p) q →
    R.val % 2 ^ (p.2.val + 1) = 2 ^ p.2.val ∧ Reg (spec.le (nats frame.val)) q (63 - p.2.val) R.val

theorem window_win (frame : Slice Std.U8) (p : Std.Usize × Std.U32) (hin : p.1.val + 8 ≤ frame.length)
    (hq : ∃ q, RdOk (rdOf p) q) : wild.window frame p ⦃ R => Win frame p R ⦄ := by
  obtain ⟨q, hq⟩ := hq
  apply WP.spec_mono (load_window_spec frame p q hq hin)
  rintro R ⟨hm, hr⟩
  refine ⟨hin, fun q' hq' => ?_⟩
  rw [← rdOk_unique p q q' hq hq']
  exact ⟨hm, hr⟩

theorem windows_spec (frame : Slice Std.U8) (rs : Std.Array (Std.Usize × Std.U32) 4#usize)
    (hin : ∀ j < 4, (rs.val[j]!).1.val + 8 ≤ frame.length)
    (hq : ∀ j < 4, ∃ q, RdOk (rdOf (rs.val[j]!)) q) :
    wild.windows frame rs ⦃ Ms => ∀ j < 4, Win frame (rs.val[j]!) (Ms.val[j]!) ⦄ := by
  unfold wild.windows
  step with window_win frame _ (hin 0 (by omega)) (hq 0 (by omega))
  step with window_win frame _ (hin 1 (by omega)) (hq 1 (by omega))
  step with window_win frame _ (hin 2 (by omega)) (hq 2 (by omega))
  step with window_win frame _ (hin 3 (by omega)) (hq 3 (by omega))
  intro j hj
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
  · simpa [Array.make] using w0_post
  · simpa [Array.make] using w1_post
  · simpa [Array.make] using w2_post
  · simpa [Array.make] using w3_post

/-- `Loads::next` keeps the readers and the batch's bounds, and each window it returns is the
reader's `Win`. -/
theorem next_spec (ld : wild.Loads) (frame : Slice Std.U8) (h : LoadsOk ld frame) :
    wild.Loads.next ld frame ⦃ r => r.2.places = ld.places ∧ LoadsOk r.2 frame ∧
      match r.1 with
      | none => True
      | some Ms => 0 < r.2.left.val ∧ ∀ j < 4, Win frame (ld.places.val[j]!) (Ms.val[j]!) ⦄ := by
  obtain ⟨hlen, hj⟩ := h
  unfold wild.Loads.next
  rw [if_neg (by rw [hlen]; simp)]
  have hq : ∀ j < 4, ∃ q, RdOk (rdOf (ld.places.val[j]!)) q := fun j h => by
    obtain ⟨⟨q, _, hq, _⟩, _⟩ := hj j h; exact ⟨q, hq⟩
  split
  · rename_i hl0
    apply WP.spec_bind (batch_spec ld.places ld.len)
    intro b hb
    split
    · rename_i hb0
      simp only [WP.spec_ok]
      exact ⟨trivial, ⟨hlen, fun j h => ⟨(hj j h).1, fun hl => by simp [hb0] at hl⟩⟩, trivial⟩
    · rename_i hb0
      have hbv : b.val ≠ 0 := by intro e; apply hb0; scalar_tac
      have hb' := hb.resolve_left hbv
      have hfl : ld.len.val = frame.length := by rw [hlen]; simp
      step with windows_spec frame ld.places (fun j h => by have := (hb' j h).1; omega) hq
      refine ⟨⟨hlen, fun j h => ⟨?_, fun _ => ?_⟩⟩, by omega, marked_post⟩
      · obtain ⟨q, hq⟩ := hq j h; exact ⟨q, q, hq, hq, le_refl _⟩
      · have := hb' j h; dsimp only; omega
  · rename_i hl0
    have hl : 0 < ld.left.val := by
      have : ld.left.val ≠ 0 := by intro e; apply hl0; scalar_tac
      omega
    step with windows_spec frame ld.places (fun j h => ((hj j h).2 hl).1) hq
    exact ⟨⟨hlen, hj⟩, hl, marked_post⟩


/-- One reader's move inside the frame: it moves down `c ≥ 1` bits, and its place back at most
7 bytes. -/
theorem move_ok (frame : Slice Std.U8) (p : Std.Usize × Std.U32) (q : Nat) (hq : RdOk (rdOf p) q)
    (hin : p.1.val + 8 ≤ frame.length) (c : Nat) (R : Std.U64)
    (hR : R.val % 2 ^ (p.2.val + c + 1) = 2 ^ (p.2.val + c)) (hc : p.2.val + c < 64) :
    wild.move p R ⦃ p' => RdOk (rdOf p') (q - c) ∧ (8 ≤ p.1.val → p'.1.val ≤ p.1.val ∧ p.1.val ≤ p'.1.val + 7) ⦄ := by
  have hpw : p.1.val + 8 < W := by have := frame.property; have := w_eq_max; simp only [Slice.length] at hin; omega
  have hq' := hq
  obtain ⟨hs, hp, -⟩ := hq'
  dsimp only [rdOf] at hs hp
  rw [Nat.mod_eq_of_lt hpw] at hp
  apply WP.spec_mono (move_spec p q c hq R hR hc (by omega))
  rintro p' ⟨h1, h2⟩
  refine ⟨h1, fun h8 => ?_⟩
  have hw := w_ge
  have hd : (p.2.val + c) / 8 ≤ 7 := by omega
  rw [h2, show p.1.val + (W - (p.2.val + c) / 8) = (p.1.val - (p.2.val + c) / 8) + W by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega

theorem rd_ge (frame : Slice Std.U8) (p : Std.Usize × Std.U32) (q : Nat) (hq : RdOk (rdOf p) q)
    (hin : p.1.val + 8 ≤ frame.length) : 64 ≤ q + p.2.val := by
  have hpw : p.1.val + 8 < W := by have := frame.property; have := w_eq_max; simp only [Slice.length] at hin; omega
  obtain ⟨-, hp, -⟩ := hq
  dsimp only [rdOf] at hp
  rw [Nat.mod_eq_of_lt hpw] at hp
  omega

theorem arr4_get {α : Type _} [Inhabited α] (x0 x1 x2 x3 : α) (j : Nat) :
    (Array.make 4#usize [x0, x1, x2, x3] (by simp)).val[j]! = [x0, x1, x2, x3][j]! := rfl

/-- `Loads::advance`: after a load that each reader read `c j ≥ 1` bits of, the readers move
down those bits and the batch's bounds hold for the windows left. -/
theorem advance_spec (ld : wild.Loads) (frame : Slice Std.U8) (h : LoadsOk ld frame)
    (hl : 0 < ld.left.val) (Ms : Std.Array Std.U64 4#usize) (cs : Nat → Nat)
    (hM : ∀ j < 4, (Ms.val[j]!).val % 2 ^ ((ld.places.val[j]!).2.val + cs j + 1) =
      2 ^ ((ld.places.val[j]!).2.val + cs j) ∧ (ld.places.val[j]!).2.val + cs j < 64 ∧ 1 ≤ cs j) :
    wild.Loads.advance ld Ms ⦃ ld' => LoadsOk ld' frame ∧ ld'.left.val = ld.left.val - 1 ∧
      ∀ j < 4, ∀ q, RdOk (rdOf (ld.places.val[j]!)) q → RdOk (rdOf (ld'.places.val[j]!)) (q - cs j) ⦄ := by
  obtain ⟨hlen, hj⟩ := h
  have hq : ∀ j < 4, ∃ q qb, RdOk (rdOf (ld.places.val[j]!)) q ∧ RdOk (rdOf (ld.before.val[j]!)) qb ∧ q ≤ qb :=
    fun j h => (hj j h).1
  have hin : ∀ j < 4, (ld.places.val[j]!).1.val + 8 ≤ frame.length := fun j h => ((hj j h).2 hl).1
  have hlo : ∀ j < 4, (ld.left.val - 1) * 8 ≤ (ld.places.val[j]!).1.val := fun j h => ((hj j h).2 hl).2
  obtain ⟨q0, qb0, hq0, hb0, hqb0⟩ := hq 0 (by omega)
  obtain ⟨q1, qb1, hq1, hb1, hqb1⟩ := hq 1 (by omega)
  obtain ⟨q2, qb2, hq2, hb2, hqb2⟩ := hq 2 (by omega)
  obtain ⟨q3, qb3, hq3, hb3, hqb3⟩ := hq 3 (by omega)
  unfold wild.Loads.advance
  rw [if_neg (by intro e; rw [e] at hl; simp at hl)]
  step
  have m := fun j (hj : j < 4) (qj : Nat) (hqj : RdOk (rdOf (ld.places.val[j]!)) qj) =>
    move_ok frame _ qj hqj (hin j hj) (cs j) _ (hM j hj).1 (hM j hj).2.1
  step with m 0 (by omega) q0 hq0 as ⟨r0, hr0, hm0⟩
  step with m 1 (by omega) q1 hq1 as ⟨r1, hr1, hm1⟩
  step with m 2 (by omega) q2 hq2 as ⟨r2, hr2, hm2⟩
  step with m 3 (by omega) q3 hq3 as ⟨r3, hr3, hm3⟩
  have hc := fun j hj => (hM j hj).2.2
  split
  · rename_i hbad
    exfalso
    obtain ⟨-, he⟩ := hbad
    have e0 : r0 = ld.before.val[0]! := by
      have := congrArg (·[0]!) he; simpa [Array.make] using this
    have := rdOk_unique _ _ _ hb0 (e0 ▸ hr0)
    have := hc 0 (by omega)
    have := rd_ge frame _ q0 hq0 (hin 0 (by omega))
    have := (hM 0 (by omega)).2.1
    omega
  · simp only [WP.spec_ok]
    refine ⟨⟨hlen, fun j hj' => ⟨?_, fun hl' => ?_⟩⟩, left_post, fun j hj' q hqj => ?_⟩
    · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
      · exact ⟨q0 - cs 0, qb0, hr0, hb0, by omega⟩
      · exact ⟨q1 - cs 1, qb1, hr1, hb1, by omega⟩
      · exact ⟨q2 - cs 2, qb2, hr2, hb2, by omega⟩
      · exact ⟨q3 - cs 3, qb3, hr3, hb3, by omega⟩
    · dsimp only at hl' ⊢
      rw [left_post] at hl' ⊢
      have hfl : frame.length = frame.val.length := rfl
      have h8 := fun (j : Nat) (hj : j < 4) => (show 8 ≤ (ld.places.val[j]!).1.val by have := hlo j hj; omega)
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
      · have := hm0 (h8 0 (by omega)); have := hin 0 (by omega); have := hlo 0 (by omega)
        simp only [arr4_get]; constructor <;> simp <;> omega
      · have := hm1 (h8 1 (by omega)); have := hin 1 (by omega); have := hlo 1 (by omega)
        simp only [arr4_get]; constructor <;> simp <;> omega
      · have := hm2 (h8 2 (by omega)); have := hin 2 (by omega); have := hlo 2 (by omega)
        simp only [arr4_get]; constructor <;> simp <;> omega
      · have := hm3 (h8 3 (by omega)); have := hin 3 (by omega); have := hlo 3 (by omega)
        simp only [arr4_get]; constructor <;> simp <;> omega
    · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
      · rw [rdOk_unique _ _ _ hqj hq0]; exact hr0
      · rw [rdOk_unique _ _ _ hqj hq1]; exact hr1
      · rw [rdOk_unique _ _ _ hqj hq2]; exact hr2
      · rw [rdOk_unique _ _ _ hqj hq3]; exact hr3

end zstd_decoder
