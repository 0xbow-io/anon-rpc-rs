/-
`quads`: the four quarters cut into whole chunks of `S`, as many as the shortest quarter holds,
decoded by `fill`.
-/
module
public import ZstdDecoder.Proofs.Fill
@[expose] public section
open Aeneas Aeneas.Std Result
open zstd_decoder.spec

namespace zstd_decoder

theorem setSlice_zero {α : Type _} (s s' : List α) (h : s'.length ≤ s.length) :
    s.setSlice! 0 s' = s' ++ s.drop s'.length := by
  unfold List.setSlice!
  simp only [List.take_zero, List.nil_append, Nat.sub_zero, Nat.zero_add]
  rw [Nat.min_eq_left h, List.take_of_length_le (le_refl _)]

/-- One quarter after `quads`: its reader stands at a bit `q` that the decoding from `a0`
reached after `t` symbols `L`, and its first `t` cells hold `L`. -/
def QuadsLane (full : List Nat) (B F lo a0 t : Nat) (rd : Reader) (out' out : List MU) : Prop :=
  ∃ q L, RdOk rd q ∧ Pos full B F lo a0 t q L ∧ written (out'.take t) = L.map some ∧
    out'.length = out.length ∧ t ≤ out.length

theorem quads_lane (full : List Nat) (B F lo a0 : Nat) {S : Std.Usize} (hS : 0 < S.val)
    (x : Slice MU) (count done : Nat) (hc : count ≤ x.val.length / S.val) (rd : Reader)
    (a3 : Slice (Std.Array MU S))
    (hF : FillLane full B F lo a0 S done rd a3.val ((chunksOf S hS x.val).take count)) (hd : done ≤ count) :
    (((chunksOf S hS x.val).setSlice! 0 a3.val).flatMap (·.val) ++
        x.val.drop (x.val.length / S.val * S.val)).length ≤ Usize.max ∧
    QuadsLane full B F lo a0 (S.val * done) rd
      (((chunksOf S hS x.val).setSlice! 0 a3.val).flatMap (·.val) ++
        x.val.drop (x.val.length / S.val * S.val)) x.val := by
  obtain ⟨q, L, As, hrd, hP, hcur, hAs, hw⟩ := hF
  have hcl := chunksOf_length S hS x.val
  have ha3 : a3.val.length = count := by rw [hcur]; simp [hAs, hcl]; omega
  rw [setSlice_zero _ _ (by rw [ha3, hcl]; exact hc), hcur, List.append_assoc, List.flatMap_append,
    List.append_assoc]
  have hlen : (As.flatMap (·.val) ++ ((((chunksOf S hS x.val).take count).drop done ++
      (chunksOf S hS x.val).drop (As ++ ((chunksOf S hS x.val).take count).drop done).length).flatMap (·.val) ++
      x.val.drop (x.val.length / S.val * S.val))).length = x.val.length := by
    have e : (As ++ ((chunksOf S hS x.val).take count).drop done).length = count := by
      simp [hAs, hcl]; omega
    rw [e]
    simp only [List.length_append, flatMap_length, List.length_drop, List.length_take, hcl, hAs,
      List.flatMap_append]
    have := Nat.div_mul_le_self x.val.length S.val
    rw [Nat.min_eq_left hc]
    have h1 : done * S.val + (count - done) * S.val + (x.val.length / S.val - count) * S.val =
        x.val.length / S.val * S.val := by
      rw [← Nat.add_mul, ← Nat.add_mul]; congr 1; omega
    omega
  refine ⟨by rw [hlen]; exact x.property, q, L, hrd, hP, ?_, hlen, ?_⟩
  · rw [List.take_left' (by rw [flatMap_length, hAs, Nat.mul_comm])]
    exact hw
  · have := Nat.div_mul_le_self x.val.length S.val
    have : done * S.val ≤ count * S.val := Nat.mul_le_mul_right _ hd
    have : count * S.val ≤ x.val.length / S.val * S.val := Nat.mul_le_mul_right _ hc
    rw [Nat.mul_comm]; omega

theorem as_chunks_mut_spec {T : Type _} (S : Std.Usize) (hS : 0 < S.val) (s : Slice T) :
    core.slice.Slice.as_chunks_mut S s ⦃ r => r.1.1.val = chunksOf S hS s.val ∧
      r.1.2.val = s.val.drop (s.val.length / S.val * S.val) ∧
      ∀ q : Slice (Std.Array T S) × Slice T, ∀ h : (q.1.val.flatMap (·.val) ++ q.2.val).length ≤ Usize.max,
        r.2 q = Slice.from (q.1.val.flatMap (·.val) ++ q.2.val) h ⦄ := by
  simp only [core.slice.Slice.as_chunks_mut, core.slice.Slice.as_chunks, dif_pos hS, bind_ok, WP.spec_ok]
  refine ⟨Slice.from_val _ _, Slice.from_val _ _, fun q h => ?_⟩
  simp only [dif_pos h]

theorem index_mut_to_spec {T : Type _} (s : Slice T) (n : Std.Usize) (h : n.val ≤ s.length) :
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut { «end» := n } s
      ⦃ r => r.1.val = s.val.take n.val ∧ ∀ s', (r.2 s').val = s.val.setSlice! 0 s'.val ⦄ := by
  simp only [core.slice.index.SliceIndexRangeToUsizeSlice.index_mut, if_pos h, WP.spec_ok]
  refine ⟨by simp [Slice.from_val], fun s' => by simp [Slice.from_val]⟩

/-- `quads`: the four quarters decoded `S` symbols a load in lockstep, `t` symbols each, as many
as whole chunks of the shortest quarter allow and while every window lies inside the frame. -/
theorem quads_spec (self : Huffman) (full : List Nat) (B : Nat) (ht : Table self full B)
    (S : Std.Usize) (hS : 0 < S.val) (hSB : S.val * B ≤ 56) (frame : Slice Std.U8)
    (lo a0 : Nat → Nat) (hlo : ∀ j, 0 < lo j) (readers : Std.Array Reader 4#usize)
    (hrd : ∀ j < 4, RdOk (readers.val[j]!) (a0 j)) (oa ob oc od : Slice MU) :
    quads S self frame readers oa ob oc od ⦃ r =>
      QuadsLane full B (spec.le (nats frame.val)) (lo 0) (a0 0) r.1.val (r.2.1.val[0]!) r.2.2.1.val oa.val ∧
      QuadsLane full B (spec.le (nats frame.val)) (lo 1) (a0 1) r.1.val (r.2.1.val[1]!) r.2.2.2.1.val ob.val ∧
      QuadsLane full B (spec.le (nats frame.val)) (lo 2) (a0 2) r.1.val (r.2.1.val[2]!) r.2.2.2.2.1.val oc.val ∧
      QuadsLane full B (spec.le (nats frame.val)) (lo 3) (a0 3) r.1.val (r.2.1.val[3]!) r.2.2.2.2.2.val od.val ⦄ := by
  unfold quads
  step with as_chunks_mut_spec S hS oa as ⟨cha, ra, bka, hca1, hca2, hca3⟩
  step with as_chunks_mut_spec S hS ob as ⟨chb, rb, bkb, hcb1, hcb2, hcb3⟩
  step with as_chunks_mut_spec S hS oc as ⟨chc, rc, bkc, hcc1, hcc2, hcc3⟩
  step with as_chunks_mut_spec S hS od as ⟨chd, rd, bkd, hcd1, hcd2, hcd3⟩
  step
  step
  step as ⟨count, hcount⟩
  have hla : cha.length = oa.val.length / S.val := by simp [Slice.length, hca1, chunksOf_length]
  have hlb : chb.length = ob.val.length / S.val := by simp [Slice.length, hcb1, chunksOf_length]
  have hlc : chc.length = oc.val.length / S.val := by simp [Slice.length, hcc1, chunksOf_length]
  have hld : chd.length = od.val.length / S.val := by simp [Slice.length, hcd1, chunksOf_length]
  have hcv : count.val = min (min (min (cha.val.length) (chb.val.length)) (chc.val.length)) (chd.val.length) := by
    rw [hcount, core.cmp.impls.OrdUsize.min_val, i4_post, core.cmp.impls.OrdUsize.min_val, i2_post,
      core.cmp.impls.OrdUsize.min_val]
    simp
  simp only [Slice.length] at hla hlb hlc hld
  step with index_mut_to_spec cha count (by simp only [Slice.length]; omega) as ⟨a2, bk2a, ha2, hbk2a⟩
  step with index_mut_to_spec chb count (by simp only [Slice.length]; omega) as ⟨b2, bk2b, hb2, hbk2b⟩
  step with index_mut_to_spec chc count (by simp only [Slice.length]; omega) as ⟨c2, bk2c, hc2, hbk2c⟩
  step with index_mut_to_spec chd count (by simp only [Slice.length]; omega) as ⟨d2, bk2d, hd2, hbk2d⟩
  have hl2a : a2.length = count.val := by simp only [Slice.length]; rw [ha2]; simp; omega
  have hl2b : b2.length = count.val := by simp only [Slice.length]; rw [hb2]; simp; omega
  have hl2c : c2.length = count.val := by simp only [Slice.length]; rw [hc2]; simp; omega
  have hl2d : d2.length = count.val := by simp only [Slice.length]; rw [hd2]; simp; omega
  apply WP.spec_bind (fill_spec self full B ht hS hSB frame lo a0 hlo readers hrd a2 b2 c2 d2
    (by rw [hl2a, hl2b]) (by rw [hl2a, hl2c]) (by rw [hl2a, hl2d]))
  rintro ⟨done, rds, a3, b3, c3, d3⟩ ⟨hdone, f0, f1, f2, f3⟩
  dsimp only at hdone f0 f1 f2 f3 ⊢
  rw [ha2, hca1] at f0
  rw [hb2, hcb1] at f1
  rw [hc2, hcc1] at f2
  rw [hd2, hcd1] at f3
  rw [hl2a] at hdone
  have hcS : count.val * S.val ≤ oa.val.length := by
    have := Nat.div_mul_le_self oa.val.length S.val
    have : count.val * S.val ≤ oa.val.length / S.val * S.val := Nat.mul_le_mul_right _ (by omega)
    omega
  have hmx := oa.property
  have hds : done.val * S.val ≤ Usize.max := by
    have : done.val * S.val ≤ count.val * S.val := Nat.mul_le_mul_right _ hdone
    omega
  step as ⟨i7, hi7⟩
  obtain ⟨hm0, q0⟩ := quads_lane full B _ (lo 0) (a0 0) hS oa count.val done.val (by omega) _ a3 f0 hdone
  obtain ⟨hm1, q1⟩ := quads_lane full B _ (lo 1) (a0 1) hS ob count.val done.val (by omega) _ b3 f1 hdone
  obtain ⟨hm2, q2⟩ := quads_lane full B _ (lo 2) (a0 2) hS oc count.val done.val (by omega) _ c3 f2 hdone
  obtain ⟨hm3, q3⟩ := quads_lane full B _ (lo 3) (a0 3) hS od count.val done.val (by omega) _ d3 f3 hdone
  rw [hi7, Nat.mul_comm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hca3 _ (by rw [hbk2a, hca1, hca2]; exact hm0), Slice.from_val, hbk2a, hca1, hca2]; exact q0
  · rw [hcb3 _ (by rw [hbk2b, hcb1, hcb2]; exact hm1), Slice.from_val, hbk2b, hcb1, hcb2]; exact q1
  · rw [hcc3 _ (by rw [hbk2c, hcc1, hcc2]; exact hm2), Slice.from_val, hbk2c, hcc1, hcc2]; exact q2
  · rw [hcd3 _ (by rw [hbk2d, hcd1, hcd2]; exact hm3), Slice.from_val, hbk2d, hcd1, hcd2]; exact q3

end zstd_decoder
