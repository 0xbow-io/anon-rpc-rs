/-
`fill`: the four-stream fast path. While a batch of windows lies inside the frame, each load
decodes `S` symbols of every stream into its chunk, and each reader moves down the bits it read.
-/
module
public import ZstdDecoder.Proofs.Quad
public import ZstdDecoder.Proofs.Loads
@[expose] public section
open Aeneas Aeneas.Std Result
open zstd_decoder.spec

namespace zstd_decoder

/-- One stream of `fill` after `done` chunks: its reader stands at a bit `q` that the decoding
from `a0` reached after `S·done` symbols `L`, and the first `done` chunks hold `L`. -/
def FillLane (full : List Nat) (B F lo a0 : Nat) (S : Std.Usize) (done : Nat) (rd : Reader)
    (cur ch0 : List (Std.Array MU S)) : Prop :=
  ∃ q L As, RdOk rd q ∧ Pos full B F lo a0 (S.val * done) q L ∧ cur = As ++ ch0.drop done ∧
    As.length = done ∧ written (As.flatMap (·.val)) = L.map some

theorem fillLane_step (full : List Nat) (B F lo a0 : Nat) (hc : Complete full B) (hlo : 0 < lo)
    (S : Std.Usize) (done : Nat) (cur ch0 : List (Std.Array MU S)) (hd : done < ch0.length)
    (q : Nat) (L : List Nat) (As : List (Std.Array MU S))
    (hP : Pos full B F lo a0 (S.val * done) q L) (hcur : cur = As ++ ch0.drop done) (hAs : As.length = done)
    (hw : written (As.flatMap (·.val)) = L.map some)
    (s R c : Nat) (l : List Nat) (A : Std.Array MU S)
    (hl : Lane full B F lo q s S.val R A.val (cur[done]!).val c l) (rd : Reader) (hrd : RdOk rd (q - c)) :
    FillLane full B F lo a0 S (done + 1) rd (cur.set done A) ch0 := by
  obtain ⟨hrun, -, hwA⟩ := hl
  have hA0 : ((cur[done]!).val.drop S.val) = [] := by
    have := (cur[done]!).property; simp at this ⊢ <;> omega
  rw [hA0] at hwA
  refine ⟨q - c, L ++ l, As ++ [A], hrd, ?_, ?_, by simp [hAs], ?_⟩
  · rw [show S.val * (done + 1) = S.val * done + S.val by ring]
    exact pos_run full B F lo a0 _ _ _ _ _ c _ L l hc hlo hP hrun
  · rw [hcur, List.set_append_right _ _ (by omega), hAs, Nat.sub_self, set_zero_drop _ _ _ (by omega)]
    simp
  · rw [List.flatMap_append, written_append, hw]
    simp [hwA]

theorem cur_get (cur ch0 As : List (Std.Array MU S)) (done : Nat) (hd : done < ch0.length)
    (hcur : cur = As ++ ch0.drop done) (hAs : As.length = done) :
    done < cur.length := by
  rw [hcur]; simp; omega

theorem lane_marker (full : List Nat) (B F lo q s S R : Nat) (A A0 : List MU) (c : Nat) (l : List Nat)
    (h : Lane full B F lo q s S R A A0 c l) (hSB : S * B ≤ 63 - s) (hS : 0 < S) :
    R % 2 ^ (s + c + 1) = 2 ^ (s + c) ∧ s + c < 64 ∧ 1 ≤ c := by
  obtain ⟨⟨-, hc, hm, -⟩, hic, -⟩ := h
  refine ⟨hm, ?_, by omega⟩
  have : B * S ≤ 63 - s := by rw [Nat.mul_comm]; exact hSB
  omega

/-- Four values, by index. -/
def sel4 (x0 x1 x2 x3 : Nat) : Nat → Nat
  | 0 => x0
  | 1 => x1
  | 2 => x2
  | _ => x3

theorem sel4_forall (P : Nat → Prop) (x0 x1 x2 x3 : Nat) (h0 : P x0) (h1 : P x1) (h2 : P x2) (h3 : P x3) :
    ∀ j, P (sel4 x0 x1 x2 x3 j)
  | 0 => h0
  | 1 => h1
  | 2 => h2
  | _ + 3 => h3

/-- `fill`'s loop state: `done` chunks of each stream decoded, the readers where those left them,
and the batch's bounds. -/
def FillInv (full : List Nat) (B F : Nat) (lo a0 : Nat → Nat) (frame : Slice Std.U8) {S : Std.Usize}
    (a b c d : Slice (Std.Array MU S)) :
    (Slice (Std.Array MU S) × Slice (Std.Array MU S) × Slice (Std.Array MU S) × Slice (Std.Array MU S) ×
      wild.Loads × Std.Usize) → Prop
  | (a', b', c', d', ld, done) => done.val ≤ a.length ∧ LoadsOk ld frame ∧
    FillLane full B F (lo 0) (a0 0) S done.val (rdOf (ld.places.val[0]!)) a'.val a.val ∧
    FillLane full B F (lo 1) (a0 1) S done.val (rdOf (ld.places.val[1]!)) b'.val b.val ∧
    FillLane full B F (lo 2) (a0 2) S done.val (rdOf (ld.places.val[2]!)) c'.val c.val ∧
    FillLane full B F (lo 3) (a0 3) S done.val (rdOf (ld.places.val[3]!)) d'.val d.val

theorem slice_get {α : Type _} [Inhabited α] (s : Slice α) (k : Nat) (h : k < s.val.length) :
    s.val[k]! = s.val[k] := getElem!_pos s.val k h

theorem fill_loop_spec (self : Huffman) (full : List Nat) (B : Nat) (ht : Table self full B)
    {S : Std.Usize} (hS : 0 < S.val) (hSB : S.val * B ≤ 56) (frame : Slice Std.U8)
    (lo a0 : Nat → Nat) (hlo : ∀ j, 0 < lo j)
    (ca0 cb0 cc0 cd0 : Slice (Std.Array MU S)) (hb : cb0.length = ca0.length) (hcc0' : cc0.length = ca0.length)
    (hd : cd0.length = ca0.length) (x : _) (hx : FillInv full B (spec.le (nats frame.val)) lo a0 frame ca0 cb0 cc0 cd0 x) :
    fill_loop self frame x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 ⦃ r =>
      FillInv full B (spec.le (nats frame.val)) lo a0 frame ca0 cb0 cc0 cd0 r ⦄ := by
  have hcm := ht.2.1
  set F := spec.le (nats frame.val)
  unfold fill_loop
  refine loop_run _ (fun x : _ × _ × _ × _ × wild.Loads × Std.Usize => ca0.length - x.2.2.2.2.2.val)
    (FillInv full B F lo a0 frame ca0 cb0 cc0 cd0) (fun _ r => FillInv full B F lo a0 frame ca0 cb0 cc0 cd0 r) ?_ x hx
  rintro ⟨xa, xb, xc, xd, ld1, k⟩ hinv
  have hinv' := hinv
  obtain ⟨hk, hld1, ⟨q0, L0, As0, hr0, hP0, hcur0, hAs0, hw0⟩, ⟨q1, L1, As1, hr1, hP1, hcur1, hAs1, hw1⟩,
    ⟨q2, L2, As2, hr2, hP2, hcur2, hAs2, hw2⟩, ⟨q3, L3, As3, hr3, hP3, hcur3, hAs3, hw3⟩⟩ := hinv'
  have hal : xa.val.length = ca0.length := by rw [hcur0]; simp [Slice.length] at hk ⊢; omega
  have hbl : xb.val.length = ca0.length := by rw [hcur1]; simp [Slice.length] at hk hb ⊢; omega
  have hcl : xc.val.length = ca0.length := by rw [hcur2]; simp [Slice.length] at hk hcc0' ⊢; omega
  have hdl : xd.val.length = ca0.length := by rw [hcur3]; simp [Slice.length] at hk hd ⊢; omega
  dsimp only
  unfold fill_loop.body
  simp only [Slice.len]
  split
  · rename_i hlt
    have hlt' : k.val < ca0.length := by
      have : k.val < xa.val.length := by scalar_tac
      omega
    apply WP.spec_bind (next_spec ld1 frame hld1)
    rintro ⟨o, ld2⟩ ⟨hpl, hld2, ho⟩
    dsimp only at hpl hld2 ho ⊢
    cases o with
    | none =>
      show (ok _ : Result _) ⦃ _ ⦄
      simp only [Steps, WP.spec_ok, FillInv]
      rw [hpl]
      exact ⟨hk, hld2, ⟨q0, L0, As0, hr0, hP0, hcur0, hAs0, hw0⟩, ⟨q1, L1, As1, hr1, hP1, hcur1, hAs1, hw1⟩,
        ⟨q2, L2, As2, hr2, hP2, hcur2, hAs2, hw2⟩, ⟨q3, L3, As3, hr3, hP3, hcur3, hAs3, hw3⟩⟩
    | some Ms =>
      obtain ⟨hleft, hwin⟩ := ho
      step as ⟨A1, bk0, hA1, hbk0⟩
      step as ⟨A2, bk1, hA2, hbk1⟩
      step as ⟨A3, bk2, hA3, hbk2⟩
      step as ⟨A4, bk3, hA4, hbk3⟩
      simp only [quad]
      have hs := sel4_forall (· ≤ 7) _ _ _ _ hr0.1 hr1.1 hr2.1 hr3.1
      have hSB' : ∀ j, S.val * B ≤ 63 - sel4 (ld1.places.val[0]!).2.val (ld1.places.val[1]!).2.val
          (ld1.places.val[2]!).2.val (ld1.places.val[3]!).2.val j :=
        sel4_forall (fun x => S.val * B ≤ 63 - x) _ _ _ _ (by have := hr0.1; dsimp only [rdOf] at this; omega)
          (by have := hr1.1; dsimp only [rdOf] at this; omega) (by have := hr2.1; dsimp only [rdOf] at this; omega)
          (by have := hr3.1; dsimp only [rdOf] at this; omega)
      obtain ⟨hm0, hg0⟩ := (hwin 0 (by omega)).2 q0 hr0
      obtain ⟨hm1, hg1⟩ := (hwin 1 (by omega)).2 q1 hr1
      obtain ⟨hm2, hg2⟩ := (hwin 2 (by omega)).2 q2 hr2
      obtain ⟨hm3, hg3⟩ := (hwin 3 (by omega)).2 q3 hr3
      apply WP.spec_bind (quad_loop_spec self full B ht F lo (sel4 q0 q1 q2 q3) (sel4 (ld1.places.val[0]!).2.val
        (ld1.places.val[1]!).2.val (ld1.places.val[2]!).2.val (ld1.places.val[3]!).2.val) hs hSB'
        A1 A2 A3 A4 Ms A1 A2 A3 A4 0#usize (by simp)
        ⟨0, [], lane_zero full B F (lo 0) q0 _ _ A1.val hm0 hg0⟩
        ⟨0, [], lane_zero full B F (lo 1) q1 _ _ A2.val hm1 hg1⟩
        ⟨0, [], lane_zero full B F (lo 2) q2 _ _ A3.val hm2 hg2⟩
        ⟨0, [], lane_zero full B F (lo 3) q3 _ _ A4.val hm3 hg3⟩)
      rintro ⟨M', R0, R1, R2, R3⟩ ⟨⟨k0, l0, e0⟩, ⟨k1, l1, e1⟩, ⟨k2, l2, e2⟩, ⟨k3, l3, e3⟩⟩
      simp only [sel4] at e0 e1 e2 e3
      have hM : ∀ j < 4, (M'.val[j]!).val % 2 ^ ((ld2.places.val[j]!).2.val + sel4 k0 k1 k2 k3 j + 1) =
          2 ^ ((ld2.places.val[j]!).2.val + sel4 k0 k1 k2 k3 j) ∧
          (ld2.places.val[j]!).2.val + sel4 k0 k1 k2 k3 j < 64 ∧ 1 ≤ sel4 k0 k1 k2 k3 j := by
        intro j hj
        rw [hpl]
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
        · exact lane_marker _ _ _ _ _ _ _ _ _ _ _ _ e0 (hSB' 0) hS
        · exact lane_marker _ _ _ _ _ _ _ _ _ _ _ _ e1 (hSB' 1) hS
        · exact lane_marker _ _ _ _ _ _ _ _ _ _ _ _ e2 (hSB' 2) hS
        · exact lane_marker _ _ _ _ _ _ _ _ _ _ _ _ e3 (hSB' 3) hS
      step with advance_spec ld2 frame hld2 hleft M' (sel4 k0 k1 k2 k3) hM as ⟨ld3, hld3, hleft3, hmv⟩
      step as ⟨k', hk'⟩
      simp only [Steps, FillInv]
      have hxa : A1 = xa.val[k.val]! := by rw [hA1, slice_get]
      have hxb : A2 = xb.val[k.val]! := by rw [hA2, slice_get]
      have hxc : A3 = xc.val[k.val]! := by rw [hA3, slice_get]
      have hxd : A4 = xd.val[k.val]! := by rw [hA4, slice_get]
      rw [hxa] at e0
      rw [hxb] at e1
      rw [hxc] at e2
      rw [hxd] at e3
      refine ⟨⟨by omega, hld3, ?_, ?_, ?_, ?_⟩, by omega, fun _ h => h⟩
      · rw [hbk0, Slice.set_val_eq, hk']
        exact fillLane_step full B F (lo 0) (a0 0) hcm (hlo 0) S k.val xa.val ca0.val hlt' q0 L0 As0 hP0 hcur0
          hAs0 hw0 _ _ k0 l0 R0 e0 _ (hmv 0 (by omega) q0 (hpl ▸ hr0))
      · rw [hbk1, Slice.set_val_eq, hk']
        exact fillLane_step full B F (lo 1) (a0 1) hcm (hlo 1) S k.val xb.val cb0.val (by rw [show cb0.val.length = ca0.length from hb]; exact hlt') q1 L1 As1 hP1 hcur1
          hAs1 hw1 _ _ k1 l1 R1 e1 _ (hmv 1 (by omega) q1 (hpl ▸ hr1))
      · rw [hbk2, Slice.set_val_eq, hk']
        exact fillLane_step full B F (lo 2) (a0 2) hcm (hlo 2) S k.val xc.val cc0.val (by rw [show cc0.val.length = ca0.length from hcc0']; exact hlt') q2 L2 As2 hP2 hcur2
          hAs2 hw2 _ _ k2 l2 R2 e2 _ (hmv 2 (by omega) q2 (hpl ▸ hr2))
      · rw [hbk3, Slice.set_val_eq, hk']
        exact fillLane_step full B F (lo 3) (a0 3) hcm (hlo 3) S k.val xd.val cd0.val (by rw [show cd0.val.length = ca0.length from hd]; exact hlt') q3 L3 As3 hP3 hcur3
          hAs3 hw3 _ _ k3 l3 R3 e3 _ (hmv 3 (by omega) q3 (hpl ▸ hr3))
  · rename_i hge
    simp only [Steps, WP.spec_ok]
    exact hinv

instance : Inhabited Reader := ⟨⟨0#usize, 0#u32⟩⟩

theorem map_get4 {α β : Type _} [Inhabited α] [Inhabited β] (l : List α) (f : α → β) (h : (l.map f).length = 4)
    (j : Nat) (hj : j < 4) : (Array.make 4#usize (l.map f) h).val[j]! = f (l[j]!) := by
  have hl : l.length = 4 := by simpa using h
  rw [Array.make_val]
  rw [getElem!_pos (l.map f) j (by simp; omega), getElem!_pos l j (by omega), List.getElem_map]

/-- `fill`: from readers at the bits `a0 j`, the chunks decoded in lockstep while every reader's
window lies inside the frame; each stream's first `done` chunks hold its decoding from `a0 j`. -/
theorem fill_spec (self : Huffman) (full : List Nat) (B : Nat) (ht : Table self full B)
    {S : Std.Usize} (hS : 0 < S.val) (hSB : S.val * B ≤ 56) (frame : Slice Std.U8)
    (lo a0 : Nat → Nat) (hlo : ∀ j, 0 < lo j) (readers : Std.Array Reader 4#usize)
    (hrd : ∀ j < 4, RdOk (readers.val[j]!) (a0 j))
    (ca0 cb0 cc0 cd0 : Slice (Std.Array MU S)) (hb : cb0.length = ca0.length) (hc : cc0.length = ca0.length)
    (hd : cd0.length = ca0.length) :
    fill self frame readers ca0 cb0 cc0 cd0 ⦃ r => r.1.val ≤ ca0.length ∧
      FillLane full B (spec.le (nats frame.val)) (lo 0) (a0 0) S r.1.val (r.2.1.val[0]!) r.2.2.1.val ca0.val ∧
      FillLane full B (spec.le (nats frame.val)) (lo 1) (a0 1) S r.1.val (r.2.1.val[1]!) r.2.2.2.1.val cb0.val ∧
      FillLane full B (spec.le (nats frame.val)) (lo 2) (a0 2) S r.1.val (r.2.1.val[2]!) r.2.2.2.2.1.val cc0.val ∧
      FillLane full B (spec.le (nats frame.val)) (lo 3) (a0 3) S r.1.val (r.2.1.val[3]!) r.2.2.2.2.2.val cd0.val ⦄ := by
  unfold fill
  simp only [wild.Loads.new, bind_ok]
  have hp : ∀ j < 4, (Array.make 4#usize (readers.val.map fun r => (r.pos, r.shift)) (by simp)).val[j]! =
      ((readers.val[j]!).pos, (readers.val[j]!).shift) := fun j hj => map_get4 _ _ _ j hj
  have hz : ∀ j < 4, ∀ cs : Slice (Std.Array MU S), FillLane full B (spec.le (nats frame.val)) (lo j) (a0 j) S 0
      (rdOf ((Array.make 4#usize (readers.val.map fun r => (r.pos, r.shift)) (by simp)).val[j]!))
      cs.val cs.val := by
    intro j hj cs
    rw [hp j hj]
    exact ⟨a0 j, [], [], hrd j hj, by simpa using pos_zero full B _ (lo j) (a0 j), by simp, rfl, by simp⟩
  have hinit : FillInv full B (spec.le (nats frame.val)) lo a0 frame ca0 cb0 cc0 cd0
      (ca0, cb0, cc0, cd0, (wild.Loads.mk (Slice.len frame)
      (Array.make 4#usize (readers.val.map fun r => (r.pos, r.shift)) (by simp)) 0#usize
      (Array.make 4#usize (readers.val.map fun r => (r.pos, r.shift)) (by simp))), 0#usize) := by
    simp only [FillInv, LoadsOk]
    refine ⟨by simp, ⟨trivial, fun j hj => ⟨?_, fun h => by simp at h⟩⟩,
      hz 0 (by omega) ca0, hz 1 (by omega) cb0, hz 2 (by omega) cc0, hz 3 (by omega) cd0⟩
    rw [hp j hj]
    exact ⟨a0 j, a0 j, hrd j hj, hrd j hj, le_refl _⟩
  apply WP.spec_bind (fill_loop_spec self full B ht hS hSB frame lo a0 hlo ca0 cb0 cc0 cd0 hb hc hd _ hinit)
  rintro ⟨xa, xb, xc, xd, ld, done⟩ ⟨hk, -, f0, f1, f2, f3⟩
  simp only [wild.Loads.readers, bind_ok]
  show (ok _ : Result _) ⦃ _ ⦄
  simp only [WP.spec_ok]
  have hr : ∀ j < 4, (Array.make 4#usize (ld.places.val.map fun p => ({ pos := p.1, shift := p.2 } : Reader))
      (by simp)).val[j]! = rdOf (ld.places.val[j]!) := fun j hj => map_get4 _ _ _ j hj
  rw [hr 0 (by omega), hr 1 (by omega), hr 2 (by omega), hr 3 (by omega)]
  exact ⟨hk, f0, f1, f2, f3⟩

end zstd_decoder
