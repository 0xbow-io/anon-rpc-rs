/-
`Huffman::decode_four` against RFC 8878 sections 3.1.1.3.1 and 4.2.2: the quarters, the
lockstep fast path (`quads`), each quarter's `finish`, and the verdict of `spec.decodeFour`.
-/
module
public import ZstdDecoder.Proofs.Quads
@[expose] public section
open Aeneas Aeneas.Std Result
open zstd_decoder.spec

namespace zstd_decoder

/-- The verdict of a decoding on the frame that stops at the stream's start `lo`. -/
def fv (o : Option (List Nat × Nat)) (lo : Nat) : spec.Stream :=
  match o with
  | none => .pastStart
  | some (l, q) => if q = lo then .ok l else .bitsLeft

/-- Four streams' verdicts, in order: the first that is not `ok` gives the result. -/
def fourOf : Nat → List spec.Stream → List Nat → spec.Four
  | _, [], acc => .ok acc
  | k, r :: rest, acc =>
    match r with
    | .ok l => fourOf (k + 1) rest (acc ++ l)
    | r => .stream k r

theorem fourFrom_eq (full : List Nat) (B n : Nat) : ∀ (bs : List (List Nat)) (k : Nat) (acc : List Nat),
    spec.fourFrom full B n k bs acc =
      fourOf k (bs.mapIdx fun i b => spec.decodeStream full B b (spec.quarterCount n (k + i))) acc
  | [], k, acc => by simp [spec.fourFrom, fourOf]
  | b :: bs, k, acc => by
    simp only [spec.fourFrom, List.mapIdx_cons, Nat.add_zero, fourOf]
    split
    · rename_i l hl
      rw [hl]; dsimp only
      rw [fourFrom_eq full B n bs (k + 1) (acc ++ l)]
      congr 1
      apply List.mapIdx_eq_mapIdx_iff.2
      intro i hi; congr 2; omega
    · rename_i r hr
      split
      · rename_i l hl; exact absurd hl (hr l)
      · rfl

/-- A literal stream inside the frame, as `Bits::new frame start end` takes it: bytes `start` to
`end`, its last byte marked, starting at byte 8 or later; the span is its first bit and the bit
just below the mark. -/
def StreamAt (frame : Slice Std.U8) (sp : Span) (bytes : List Nat) : Prop :=
  ∃ start e t, start ≤ e ∧ e ≤ frame.length ∧ 8 ≤ start ∧
    bytes = nats ((frame.val.drop start).take (e - start)) ∧ spec.streamTop bytes = some t ∧
    sp.start.val = 8 * start ∧ sp.at.val = 8 * start + t

/-- The decoder's verdict on the frame is the RFC's on the stream. -/
theorem fv_stream (full : List Nat) (B : Nat) (hc : Complete full B) (frame : Slice Std.U8) (sp : Span)
    (bytes : List Nat) (hs : StreamAt frame sp bytes) (n : Nat) :
    fv (frameFrom full B (spec.le (nats frame.val)) sp.start.val n sp.at.val) sp.start.val =
      spec.decodeStream full B bytes n := by
  obtain ⟨start, e, t, h1, h2, h8, hby, htop, hst, hat⟩ := hs
  have hB := hc.2.1
  have hfl : frame.length = frame.val.length := rfl
  subst hby
  set bytes := (frame.val.drop start).take (e - start)
  have hbl : bytes.length = e - start := by simp [bytes]; omega
  have hlt := streamTop_lt bytes t htop
  have hX : spec.le (nats bytes) = spec.le (nats frame.val) / 2 ^ (8 * start) % 2 ^ (8 * (e - start)) := by
    rw [le_take, le_drop, show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul, ← Nat.pow_mul]
  have hfe := frame_eq full B (spec.le (nats frame.val)) (8 * start) (8 * (e - start)) (nats bytes)
    hc (by omega) hX n t (by omega)
  rw [hst, hat, hfe]
  unfold spec.decodeStream
  rw [htop]
  dsimp only
  cases decodeFrom full B (nats bytes) n t with
  | none => rfl
  | some p =>
    obtain ⟨l, q⟩ := p
    simp only [Option.map_some, fv]
    cases q with
    | zero => simp
    | succ q => rw [if_neg (by omega)]; rfl


attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- The quarters as RFC 8878 section 3.1.1.3.1 and `decodeFour` split them: too few for four
streams, or the first three quarters' size. -/
theorem quarter_spec (len : Std.Usize) :
    quarter len ⦃ r => if len.val < 6 ∨ len.val < 3 * ((len.val + 3) / 4) then r = .Err QUARTERS
      else ∃ q : Std.Usize, r = .Ok q ∧ q.val = (len.val + 3) / 4 ⦄ := by
  unfold quarter
  have h6 : FOUR_STREAMS_LEAST.val = 6 := by unfold FOUR_STREAMS_LEAST; rfl
  have hmax := usize_bits_ge32
  split
  · rename_i hlt
    have : len.val < 6 := by scalar_tac
    simp only [WP.spec_ok]
    rw [if_pos (Or.inl this)]; trivial
  · rename_i hge
    have hge' : 6 ≤ len.val := by scalar_tac
    simp only [core.num.Usize.div_ceil]
    apply WP.spec_bind (UScalar.div_ceil.spec len 4#usize (by decide))
    intro q hq
    rw [Nat.ceilDiv_eq_add_pred_div] at hq
    have hq' : q.val = (len.val + 3) / 4 := by rw [hq]; rfl
    have hlm := len.hBounds
    step
    split
    · rename_i hgt
      have : len.val < 3 * ((len.val + 3) / 4) := by scalar_tac
      simp only [WP.spec_ok]
      rw [if_pos (Or.inr this)]; trivial
    · rename_i hle
      have : ¬ (len.val < 6 ∨ len.val < 3 * ((len.val + 3) / 4)) := by scalar_tac
      simp only [WP.spec_ok]
      rw [if_neg this]
      exact ⟨q, rfl, hq'⟩

/-- `quarters`: the output's four consecutive quarters, the last the rest, and writing them back
is the four in order. -/
theorem quarters_spec (out : Slice MU) (q : Std.Usize) (h : 3 * q.val ≤ out.length) :
    quarters out q ⦃ r => r.1.1.val = out.val.take q.val ∧ r.1.2.1.val = (out.val.drop q.val).take q.val ∧
      r.1.2.2.1.val = (out.val.drop (2 * q.val)).take q.val ∧ r.1.2.2.2.val = out.val.drop (3 * q.val) ∧
      ∀ a b c d : Slice MU, a.length = q.val → b.length = q.val → c.length = q.val →
        d.length = out.length - 3 * q.val → (r.2 (a, b, c, d)).val = a.val ++ b.val ++ c.val ++ d.val ⦄ := by
  unfold quarters
  step as ⟨a1, r1, bk1, hl1, hr1, ht1, hd1, hb1⟩
  have hq1 : q.val ≤ r1.length := by omega
  step with core.slice.Slice.split_at_mut.spec r1 q hq1 as ⟨a2, r2, bk2, hl2, hr2, ht2, hd2, hb2⟩
  have hq2 : q.val ≤ r2.length := by omega
  step with core.slice.Slice.split_at_mut.spec r2 q hq2 as ⟨a3, r3, bk3, hl3, hr3, ht3, hd3, hb3⟩
  refine ⟨ht1, by rw [ht2, hd1], by rw [ht3, hd2, hd1, List.drop_drop]; congr 2; omega,
    by rw [hd3, hd2, hd1, List.drop_drop, List.drop_drop]; congr 1; omega, fun a b c d ha hb hc hd => ?_⟩
  have e3 := hb3 c d hc (by rw [hd, hr2, hr1]; omega)
  have e2 := hb2 b (bk3 (c, d)) hb (by rw [e3.2]; omega)
  have e1 := hb1 a (bk2 (b, bk3 (c, d))) ha (by rw [e2.2]; omega)
  rw [e1.1, e2.1, e3.1]
  simp

theorem idx_from_spec {T : Type _} (s : Slice T) (n : Std.Usize) (h : n.val ≤ s.length) :
    core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut { start := n } s
      ⦃ r => r.1.val = s.val.drop n.val ∧ ∀ s', (r.2 s').val = s.val.setSlice! n.val s'.val ⦄ := by
  simp only [core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut, if_pos h, WP.spec_ok]
  exact ⟨by simp [Slice.drop], fun s' => by simp [Slice.from_val]⟩

/-- What a verdict on the frame says of the code's result, with `L` decoded before. -/
def VerdictPost (L : List Nat) (v : spec.Stream) (r : core.result.Result Unit Error)
    (w : List (Option Nat)) : Prop :=
  match v with
  | .ok L' => r = .Ok () ∧ L.map some ++ w = L'.map some
  | .pastStart => r = .Err (Error.Invalid PAST_START)
  | .bitsLeft => r = .Err (Error.Invalid BITS_LEFT)
  | .noMark => False

/-- `finish_quarter`: from a reader where the decoding from `a0` stood after `t` symbols `L`, the
rest of the quarter and its verdict are the frame decoding's. -/
theorem finish_quarter_spec (self : Huffman) (full : List Nat) (B : Nat) (ht : Table self full B)
    (frame : Slice Std.U8) (start : Std.Usize) (a0 t : Nat) (L : List Nat) (rd : Reader) (q : Nat)
    (hrd : RdOk rd q) (hP : Pos full B (spec.le (nats frame.val)) start.val a0 t q L) (h64 : 64 ≤ start.val)
    (ha0 : start.val ≤ a0) (hat : a0 ≤ 8 * frame.length) (hm : 8 * frame.length + 8 ≤ Usize.max)
    (s4 : Slice MU) :
    Huffman.finish_quarter self frame start rd s4 ⦃ r => VerdictPost L
      (fv (frameFrom full B (spec.le (nats frame.val)) start.val (t + s4.length) a0) start.val)
      r.1 (written r.2.val) ⦄ := by
  unfold Huffman.finish_quarter
  step with reader_at_spec rd q hrd as ⟨i, hi⟩
  have hq : q ≤ a0 := hP.2.1
  apply WP.spec_mono (finish_spec self full B ht { frame := frame, start := start, «at» := i }
    ⟨h64, by dsimp only; omega, hm⟩ a0 t L ha0 (by dsimp only; rw [hi]; exact hP) s4)
  intro r hr
  dsimp only at hr
  revert hr
  cases frameFrom full B (spec.le (nats frame.val)) start.val (t + s4.length) a0 with
  | none => intro hr; exact hr
  | some p =>
    obtain ⟨L', q'⟩ := p
    intro hr
    dsimp only at hr
    simp only [fv]
    by_cases h : q' = start.val
    · rw [if_pos h] at hr ⊢; exact hr
    · rw [if_neg h] at hr ⊢; exact hr

/-- What four-stream decoding gives, as the code's result. -/
def FourPost (f : spec.Four) (r : core.result.Result Unit Error × Slice MU) : Prop :=
  match f with
  | .ok l => r.1 = .Ok () ∧ written r.2.val = l.map some
  | .quarters => r.1 = .Err QUARTERS
  | .stream _ .pastStart => r.1 = .Err (Error.Invalid PAST_START)
  | .stream _ .bitsLeft => r.1 = .Err (Error.Invalid BITS_LEFT)
  | .stream _ _ => False

instance : Inhabited Span := ⟨⟨0#usize, 0#usize⟩⟩

/-- The four streams' verdicts on the frame for `n` symbols, split as `decodeFour` splits them. -/
def fourFrame (full : List Nat) (B F : Nat) (spans : Std.Array Span 4#usize) (n : Nat) : spec.Four :=
  if n < 6 ∨ n < 3 * ((n + 3) / 4) then .quarters
  else fourOf 0
    [fv (frameFrom full B F (spans.val[0]!).start.val (spec.quarterCount n 0) (spans.val[0]!).at.val)
        (spans.val[0]!).start.val,
     fv (frameFrom full B F (spans.val[1]!).start.val (spec.quarterCount n 1) (spans.val[1]!).at.val)
        (spans.val[1]!).start.val,
     fv (frameFrom full B F (spans.val[2]!).start.val (spec.quarterCount n 2) (spans.val[2]!).at.val)
        (spans.val[2]!).start.val,
     fv (frameFrom full B F (spans.val[3]!).start.val (spec.quarterCount n 3) (spans.val[3]!).at.val)
        (spans.val[3]!).start.val] []

theorem fv_ok_len (full : List Nat) (B F lo n a : Nat) (L : List Nat)
    (h : fv (frameFrom full B F lo n a) lo = .ok L) : L.length = n := by
  revert h
  cases e : frameFrom full B F lo n a with
  | none => simp [fv]
  | some p =>
    obtain ⟨l, q⟩ := p
    simp only [fv]
    split
    · intro h; cases h; exact frameFrom_length full B F lo n a _ q e
    · intro h; cases h

theorem back_written (a1 o : List MU) (t : Nat) (L L' : List Nat) (hL : L.length = t) (ht : t ≤ a1.length)
    (hw : written (a1.take t) = L.map some) (hL' : L'.length = t + (a1.length - t))
    (ho : L.map some ++ written o = L'.map some) :
    written (a1.setSlice! t o) = L'.map some ∧ (a1.setSlice! t o).length = a1.length := by
  have hol : o.length = a1.length - t := by
    have := congrArg List.length ho
    simp only [List.length_append, List.length_map, written_length, hL, hL'] at this
    omega
  rw [setSlice_full _ _ _ hol, written_append, hw, ho]
  simp [hol]; omega

theorem arr4_len {α : Type _} (A : Std.Array α 4#usize) : A.val.length = 4 := by
  have := A.property; simpa using this

theorem arr_get4 {α : Type _} [Inhabited α] (A : Std.Array α 4#usize) (j : Nat) (hj : j < 4) :
    A.val[j]! = A.val[j]'(by rw [arr4_len]; exact hj) :=
  getElem!_pos A.val j _

theorem decode_four_by_spec (self : Huffman) (full : List Nat) (B : Nat) (ht : Table self full B)
    (S : Std.Usize) (hS : 0 < S.val) (hSB : S.val * B ≤ 56) (frame : Slice Std.U8)
    (hm : 8 * frame.length + 8 ≤ Usize.max) (spans : Std.Array Span 4#usize)
    (hsp : ∀ j < 4, 64 ≤ (spans.val[j]!).start.val ∧ (spans.val[j]!).start.val ≤ (spans.val[j]!).at.val ∧
      (spans.val[j]!).at.val ≤ 8 * frame.length)
    (out : Slice MU) :
    Huffman.decode_four_by S self frame spans out ⦃ r =>
      FourPost (fourFrame full B (spec.le (nats frame.val)) spans out.length) r ⦄ := by
  have hc := ht.2.1
  have hlong : self.longest.val = B := ht.1
  set F := spec.le (nats frame.val)
  unfold Huffman.decode_four_by
  step
  simp only [massert, WINDOW_BITS]
  rw [if_pos (by scalar_tac), bind_ok]
  apply WP.spec_bind (quarter_spec (Slice.len out))
  intro r hr
  simp only [Slice.len_val] at hr
  unfold fourFrame
  split at hr
  · rename_i hbad
    subst hr
    rw [if_pos hbad]
    simp [FourPost]
  · rename_i hgood
    obtain ⟨Q, rfl, hQ⟩ := hr
    rw [if_neg hgood]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hol : out.length = out.val.length := rfl
    step with quarters_spec out Q (by omega) as ⟨a, b, c, d, qb, ha, hb, hc', hd, hqb⟩
    have hla : a.length = Q.val := by simp only [Slice.length]; rw [ha]; simp <;> omega
    have hlb : b.length = Q.val := by simp only [Slice.length]; rw [hb]; simp <;> omega
    have hlc : c.length = Q.val := by simp only [Slice.length]; rw [hc']; simp <;> omega
    have hld : d.length = out.length - 3 * Q.val := by simp only [Slice.length]; rw [hd]; simp <;> omega
    obtain ⟨h0a, h0b, h0c⟩ := hsp 0 (by omega)
    obtain ⟨h1a, h1b, h1c⟩ := hsp 1 (by omega)
    obtain ⟨h2a, h2b, h2c⟩ := hsp 2 (by omega)
    obtain ⟨h3a, h3b, h3c⟩ := hsp 3 (by omega)
    step as ⟨s0, hs0⟩
    step with reader_new_spec s0.at (by rw [hs0, ← arr_get4 spans 0 (by omega)]; omega) as ⟨r1, hr1⟩
    step as ⟨s1, hs1⟩
    step with reader_new_spec s1.at (by rw [hs1, ← arr_get4 spans 1 (by omega)]; omega) as ⟨r2, hr2⟩
    step as ⟨s2, hs2⟩
    step with reader_new_spec s2.at (by rw [hs2, ← arr_get4 spans 2 (by omega)]; omega) as ⟨r3, hr3⟩
    step as ⟨s3, hs3⟩
    step with reader_new_spec s3.at (by rw [hs3, ← arr_get4 spans 3 (by omega)]; omega) as ⟨r4, hr4⟩
    have e0 : spans.val[0]! = s0 := by rw [hs0, arr_get4 spans 0 (by omega)]
    have e1 : spans.val[1]! = s1 := by rw [hs1, arr_get4 spans 1 (by omega)]
    have e2 : spans.val[2]! = s2 := by rw [hs2, arr_get4 spans 2 (by omega)]
    have e3 : spans.val[3]! = s3 := by rw [hs3, arr_get4 spans 3 (by omega)]
    rw [e0] at h0a h0b h0c
    rw [e1] at h1a h1b h1c
    rw [e2] at h2a h2b h2c
    rw [e3] at h3a h3b h3c
    rw [e0, e1, e2, e3]
    have hrd : ∀ j < 4, RdOk ((Array.make 4#usize [r1, r2, r3, r4] (by simp)).val[j]!)
        (sel4 s0.at.val s1.at.val s2.at.val s3.at.val j) := by
      intro j hj
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
      · simpa [Array.make, sel4] using hr1
      · simpa [Array.make, sel4] using hr2
      · simpa [Array.make, sel4] using hr3
      · simpa [Array.make, sel4] using hr4
    apply WP.spec_bind (quads_spec self full B ht S hS hSB frame
      (sel4 s0.start.val s1.start.val s2.start.val s3.start.val) (sel4 s0.at.val s1.at.val s2.at.val s3.at.val)
      (sel4_forall (0 < ·) _ _ _ _ (by omega) (by omega) (by omega) (by omega)) _ hrd a b c d)
    rintro ⟨done, rds, a1, b1, c1, d1⟩ ⟨⟨q0, L0, hq0, hP0, hw0, hl0, ht0⟩, ⟨q1, L1, hq1, hP1, hw1, hl1, ht1⟩,
      ⟨q2, L2, hq2, hP2, hw2, hl2, ht2⟩, ⟨q3, L3, hq3, hP3, hw3, hl3, ht3⟩⟩
    simp only [sel4] at hP0 hP1 hP2 hP3
    dsimp only at hq0 hq1 hq2 hq3 hw0 hw1 hw2 hw3 hl0 hl1 hl2 hl3 ht0 ht1 ht2 ht3 ⊢
    have hn0 : spec.quarterCount out.length 0 = Q.val := by simp [spec.quarterCount, hQ]
    have hn1 : spec.quarterCount out.length 1 = Q.val := by simp [spec.quarterCount, hQ]
    have hn2 : spec.quarterCount out.length 2 = Q.val := by simp [spec.quarterCount, hQ]
    have hn3 : spec.quarterCount out.length 3 = out.length - 3 * Q.val := by simp [spec.quarterCount, hQ]
    rw [hn0, hn1, hn2, hn3]
    -- The first quarter.
    step as ⟨rr0, hrr0⟩
    rw [← arr_get4 rds 0 (by omega)] at hrr0
    subst hrr0
    step with idx_from_spec a1 done (by simp only [Slice.length] at hla ⊢; omega) as ⟨s4, bk4, hs4, hbk4⟩
    step with finish_quarter_spec self full B ht frame s0.start s0.at.val done.val L0 _ q0 hq0 hP0 h0a h0b h0c hm s4
      as ⟨res0, o0, hv0⟩
    have hs4l : done.val + s4.length = Q.val := by
      simp only [Slice.length] at hla hl0 ⊢; rw [hs4]; simp; omega
    rw [hs4l] at hv0
    generalize hv : fv (frameFrom full B F s0.start.val Q.val s0.at.val) s0.start.val = v0 at hv0 ⊢
    cases v0 with
    | noMark => exact absurd hv0 id
    | pastStart =>
      simp only [VerdictPost] at hv0; subst hv0
      simp [fourOf, FourPost]
    | bitsLeft =>
      simp only [VerdictPost] at hv0; subst hv0
      simp [fourOf, FourPost]
    | ok M0 =>
      obtain ⟨rfl, hwo0⟩ := hv0
      simp only [bind_ok]
      -- Quarter 1.
      step as ⟨rr1, hrr1⟩
      rw [← arr_get4 rds 1 (by omega)] at hrr1
      subst hrr1
      step with idx_from_spec b1 done (by simp only [Slice.length] at hlb ⊢; omega) as ⟨s14, bk14, hs14, hbk14⟩
      step with finish_quarter_spec self full B ht frame s1.start s1.at.val done.val L1 _ q1 hq1 hP1 h1a h1b h1c hm
        s14 as ⟨res1, o1, hv1⟩
      have hs1l : done.val + s14.length = Q.val := by
        simp only [Slice.length] at hlb hl1 ⊢; rw [hs14]; simp; omega
      rw [hs1l] at hv1
      generalize hv1' : fv (frameFrom full B F s1.start.val (Q.val) s1.at.val) s1.start.val = v1 at hv1 ⊢
      cases v1 with
      | noMark => exact absurd hv1 id
      | pastStart =>
        simp only [VerdictPost] at hv1; subst hv1
        simp [fourOf, FourPost]
      | bitsLeft =>
        simp only [VerdictPost] at hv1; subst hv1
        simp [fourOf, FourPost]
      | ok M1 =>
      obtain ⟨rfl, hwo1⟩ := hv1
      simp only [bind_ok]
      -- Quarter 2.
      step as ⟨rr2, hrr2⟩
      rw [← arr_get4 rds 2 (by omega)] at hrr2
      subst hrr2
      step with idx_from_spec c1 done (by simp only [Slice.length] at hlc ⊢; omega) as ⟨s24, bk24, hs24, hbk24⟩
      step with finish_quarter_spec self full B ht frame s2.start s2.at.val done.val L2 _ q2 hq2 hP2 h2a h2b h2c hm
        s24 as ⟨res2, o2, hv2⟩
      have hs2l : done.val + s24.length = Q.val := by
        simp only [Slice.length] at hlc hl2 ⊢; rw [hs24]; simp; omega
      rw [hs2l] at hv2
      generalize hv2' : fv (frameFrom full B F s2.start.val (Q.val) s2.at.val) s2.start.val = v2 at hv2 ⊢
      cases v2 with
      | noMark => exact absurd hv2 id
      | pastStart =>
        simp only [VerdictPost] at hv2; subst hv2
        simp [fourOf, FourPost]
      | bitsLeft =>
        simp only [VerdictPost] at hv2; subst hv2
        simp [fourOf, FourPost]
      | ok M2 =>
      obtain ⟨rfl, hwo2⟩ := hv2
      simp only [bind_ok]
      -- Quarter 3.
      step as ⟨rr3, hrr3⟩
      rw [← arr_get4 rds 3 (by omega)] at hrr3
      subst hrr3
      step with idx_from_spec d1 done (by simp only [Slice.length] at hld ⊢; omega) as ⟨s34, bk34, hs34, hbk34⟩
      step with finish_quarter_spec self full B ht frame s3.start s3.at.val done.val L3 _ q3 hq3 hP3 h3a h3b h3c hm
        s34 as ⟨res3, o3, hv3⟩
      have hs3l : done.val + s34.length = out.length - 3 * Q.val := by
        simp only [Slice.length] at hld hl3 ⊢; rw [hs34]; simp; omega
      rw [hs3l] at hv3
      generalize hv3' : fv (frameFrom full B F s3.start.val (out.length - 3 * Q.val) s3.at.val) s3.start.val = v3 at hv3 ⊢
      cases v3 with
      | noMark => exact absurd hv3 id
      | pastStart =>
        simp only [VerdictPost] at hv3; subst hv3
        simp [fourOf, FourPost]
      | bitsLeft =>
        simp only [VerdictPost] at hv3; subst hv3
        simp [fourOf, FourPost]
      | ok M3 =>
      obtain ⟨rfl, hwo3⟩ := hv3
      have hm0 := fv_ok_len _ _ _ _ _ _ _ hv
      have hm1 := fv_ok_len _ _ _ _ _ _ _ hv1'
      have hm2 := fv_ok_len _ _ _ _ _ _ _ hv2'
      have hm3 := fv_ok_len _ _ _ _ _ _ _ hv3'
      simp only [Slice.length] at hla hlb hlc hld hl0 hl1 hl2 hl3 ht0 ht1 ht2 ht3
      obtain ⟨wa, la⟩ := back_written a1.val o0.val done.val L0 M0 hP0.1 (by rw [hl0]; exact ht0)
        hw0 (by rw [hm0, hl0, hla, Nat.add_sub_cancel' (hla ▸ ht0)]) hwo0
      obtain ⟨wb, lb⟩ := back_written b1.val o1.val done.val L1 M1 hP1.1 (by rw [hl1]; exact ht1)
        hw1 (by rw [hm1, hl1, hlb, Nat.add_sub_cancel' (hlb ▸ ht1)]) hwo1
      obtain ⟨wc, lc⟩ := back_written c1.val o2.val done.val L2 M2 hP2.1 (by rw [hl2]; exact ht2)
        hw2 (by rw [hm2, hl2, hlc, Nat.add_sub_cancel' (hlc ▸ ht2)]) hwo2
      obtain ⟨wd, ld⟩ := back_written d1.val o3.val done.val L3 M3 hP3.1 (by rw [hl3]; exact ht3)
        hw3 (by rw [hm3, hl3, hld, Nat.add_sub_cancel' (hld ▸ ht3)]) hwo3
      rw [← hbk4] at wa la
      rw [← hbk14] at wb lb
      rw [← hbk24] at wc lc
      rw [← hbk34] at wd ld
      simp only [fourOf, FourPost, List.nil_append]
      refine ⟨trivial, ?_⟩
      rw [hqb _ _ _ _ (by simp only [Slice.length]; rw [la, hl0, hla])
        (by simp only [Slice.length]; rw [lb, hl1, hlb]) (by simp only [Slice.length]; rw [lc, hl2, hlc])
        (by simp only [Slice.length]; rw [ld, hl3, hld])]
      simp only [written_append, wa, wb, wc, wd, List.map_append]

theorem decode_four_frame (self : Huffman) (full : List Nat) (B : Nat) (ht : Table self full B)
    (frame : Slice Std.U8) (hm : 8 * frame.length + 8 ≤ Usize.max) (spans : Std.Array Span 4#usize)
    (hsp : ∀ j < 4, 64 ≤ (spans.val[j]!).start.val ∧ (spans.val[j]!).start.val ≤ (spans.val[j]!).at.val ∧
      (spans.val[j]!).at.val ≤ 8 * frame.length)
    (out : Slice MU) :
    Huffman.decode_four self frame spans out ⦃ r =>
      FourPost (fourFrame full B (spec.le (nats frame.val)) spans out.length) r ⦄ := by
  have hlong : self.longest.val = B := ht.1
  have hB := ht.2.1.2.1
  unfold Huffman.decode_four
  split
  · rename_i h
    have : self.longest.val ≤ 8 := by scalar_tac
    exact decode_four_by_spec self full B ht 7#usize (by decide) (by simp; omega) frame hm spans hsp out
  · rename_i h
    have : 8 < self.longest.val := by scalar_tac
    split
    · exact decode_four_by_spec self full B ht 6#usize (by decide) (by simp; omega) frame hm spans hsp out
    · exact decode_four_by_spec self full B ht 5#usize (by decide) (by simp; omega) frame hm spans hsp out

theorem streamAt_span (frame : Slice Std.U8) (sp : Span) (bytes : List Nat) (h : StreamAt frame sp bytes) :
    64 ≤ sp.start.val ∧ sp.start.val ≤ sp.at.val ∧ sp.at.val ≤ 8 * frame.length := by
  obtain ⟨start, e, t, h1, h2, h8, hby, htop, hst, hat⟩ := h
  subst hby
  have hlt := streamTop_lt _ t htop
  have hbl : ((frame.val.drop start).take (e - start)).length = e - start := by
    simp; simp only [Slice.length] at h2; omega
  rw [hbl] at hlt
  omega

/-- Four literal streams (RFC 8878 sections 3.1.1.3.1 and 4.2.2): for four streams that
`Bits::new` accepts, given as their spans, `decode_four` writes the RFC's symbols and returns `Ok`
exactly when `decodeFour` decodes them, and otherwise returns the RFC's refusal: `QUARTERS` for a
split with no last stream, or the first failing stream's `PAST_START` or `BITS_LEFT`. -/
theorem decode_four_spec (self : Huffman) (full : List Nat) (B : Nat) (ht : Table self full B)
    (frame : Slice Std.U8) (hm : 8 * frame.length + 8 ≤ Usize.max) (spans : Std.Array Span 4#usize)
    (b0 b1 b2 b3 : List Nat) (h0 : StreamAt frame (spans.val[0]!) b0) (h1 : StreamAt frame (spans.val[1]!) b1)
    (h2 : StreamAt frame (spans.val[2]!) b2) (h3 : StreamAt frame (spans.val[3]!) b3)
    (out : Slice (core.mem.maybe_uninit.MaybeUninit Std.U8)) :
    Huffman.decode_four self frame spans out ⦃ r =>
      match spec.decodeFour full B [b0, b1, b2, b3] out.length with
      | .ok l => r.1 = .Ok () ∧ written r.2.val = l.map some
      | .quarters => r.1 = .Err QUARTERS
      | .stream _ .pastStart => r.1 = .Err (Error.Invalid PAST_START)
      | .stream _ .bitsLeft => r.1 = .Err (Error.Invalid BITS_LEFT)
      | .stream _ _ => False ⦄ := by
  have hc := ht.2.1
  have hsp : ∀ j < 4, 64 ≤ (spans.val[j]!).start.val ∧ (spans.val[j]!).start.val ≤ (spans.val[j]!).at.val ∧
      (spans.val[j]!).at.val ≤ 8 * frame.length := by
    intro j hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · exact streamAt_span _ _ _ h0
    · exact streamAt_span _ _ _ h1
    · exact streamAt_span _ _ _ h2
    · exact streamAt_span _ _ _ h3
  have he : fourFrame full B (spec.le (nats frame.val)) spans out.length =
      spec.decodeFour full B [b0, b1, b2, b3] out.length := by
    unfold fourFrame spec.decodeFour
    split
    · rfl
    · rw [fourFrom_eq]
      simp only [List.mapIdx_cons, List.mapIdx_nil, Nat.zero_add]
      rw [fv_stream full B hc frame _ b0 h0, fv_stream full B hc frame _ b1 h1,
        fv_stream full B hc frame _ b2 h2, fv_stream full B hc frame _ b3 h3]
  apply WP.spec_mono (decode_four_frame self full B ht frame hm spans hsp out)
  intro r hr
  rw [he] at hr
  exact hr

theorem streamAt_one (frame : Slice Std.U8) (hf : nats frame.val = [0, 0, 0, 0, 0, 0, 0, 0, 105, 105, 105, 105])
    (sp : Span) (k : Nat) (hk : k < 4) (hs : sp.start.val = 8 * (8 + k)) (ha : sp.at.val = 8 * (8 + k) + 6) :
    StreamAt frame sp [105] := by
  have hl : frame.length = 12 := by
    have := congrArg List.length hf; simp [nats] at this; exact this
  have hb : nats ((frame.val.drop (8 + k)).take (9 + k - (8 + k))) = [105] := by
    simp only [nats, List.map_take, List.map_drop] at hf ⊢; rw [hf]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> rfl
  exact ⟨8 + k, 9 + k, 6, by omega, by omega, by omega, hb.symm, by decide, hs, ha⟩

/-- `Huffman::read` then `decode_four`, end to end: the RFC's example tree (section 4.2.1.3)
and four one-byte streams `0b0110_1001`, each the symbols 0, 1, 2, reach `Ok` and write them
four times over. -/
theorem four_example (self : Huffman) (bytes : Bytes) (frame0 : Slice Std.U8)
    (hb : bytes.val = [132#u8, 0x43#u8, 0x20#u8, 0x10#u8])
    (frame : Slice Std.U8) (hf : nats frame.val = [0, 0, 0, 0, 0, 0, 0, 0, 105, 105, 105, 105])
    (spans : Std.Array Span 4#usize)
    (hsp : spans.val.map (fun s => (s.start.val, s.at.val)) = [(64, 70), (72, 78), (80, 86), (88, 94)])
    (out : Slice (core.mem.maybe_uninit.MaybeUninit Std.U8)) (hout : out.length = 12) :
    (do let r ← Huffman.read self bytes frame0; Huffman.decode_four r.2.2 frame spans out) ⦃ r =>
      r.1 = .Ok () ∧ written r.2.val =
        [some 0, some 1, some 2, some 0, some 1, some 2, some 0, some 1, some 2, some 0, some 1, some 2] ⦄ := by
  apply WP.spec_bind (read_direct self bytes frame0 132#u8 _ hb (by decide))
  intro r hr
  have hw : directWeights ((132#u8 : Std.U8).val - 127)
      (([0x43#u8, 0x20#u8, 0x10#u8].take (((132#u8 : Std.U8).val - 127 + 1) / 2)).map (·.val)) =
      [4, 3, 2, 0, 1] := by decide
  rw [if_neg (by decide), hw] at hr
  obtain ⟨-, hagree, -⟩ := hr
  have ht := table_of_agrees _ _ _ _ _ _ hagree example_weights
  have hl : frame.length = 12 := by
    have := congrArg List.length hf; simp [nats] at this; exact this
  have hm : 8 * frame.length + 8 ≤ Usize.max := by
    have := usize_size_max; simp only [UScalar.size_def] at this; omega
  have hsl : spans.val.length = 4 := arr4_len spans
  have hget : ∀ k, (hk : k < 4) → ((spans.val[k]!).start.val, (spans.val[k]!).at.val) =
      [(64, 70), (72, 78), (80, 86), (88, 94)][k]! := by
    intro k hk
    rw [← hsp, getElem!_pos (spans.val.map _) k (by simp; omega), getElem!_pos spans.val k (by omega),
      List.getElem_map]
  have hs := fun k (hk : k < 4) => (Prod.mk.inj (hget k hk))
  apply WP.spec_mono (decode_four_spec r.2.2 _ _ ht frame hm spans [105] [105] [105] [105]
    (streamAt_one frame hf _ 0 (by omega) (hs 0 (by omega)).1 (hs 0 (by omega)).2)
    (streamAt_one frame hf _ 1 (by omega) (hs 1 (by omega)).1 (hs 1 (by omega)).2)
    (streamAt_one frame hf _ 2 (by omega) (hs 2 (by omega)).1 (hs 2 (by omega)).2)
    (streamAt_one frame hf _ 3 (by omega) (hs 3 (by omega)).1 (hs 3 (by omega)).2) out)
  intro r' hr'
  have hd : spec.decodeFour [4, 3, 2, 0, 1, 1] 4 [[105], [105], [105], [105]] 12 =
      .ok [0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2] := by decide
  rw [hout, hd] at hr'
  simpa using hr'

end zstd_decoder
