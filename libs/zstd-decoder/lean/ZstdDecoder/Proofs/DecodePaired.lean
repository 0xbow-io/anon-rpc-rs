/-
`Huffman::decode_paired` against RFC 8878 sections 3.1.1.3.1 and 4.2.2: the parts, the paired
rounds, each part's finish by `decode`, and the verdicts of `spec.decodeStream` and
`spec.decodeFour`.
-/
module
public import ZstdDecoder.Proofs.Paired
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow
open zstd_decoder.spec

namespace zstd_decoder

/-- A table's symbols fit a byte: each entry is a `u16` holding the symbol above the code
length. -/
theorem table_sym (self : Huffman) (full : List Nat) (B : Nat) (ht : Table self full B) :
    ∀ x < 2 ^ B, ∀ s n, decodeWindow full B x = some (s, n) → s < 256 := by
  intro x hx s n h
  obtain ⟨-, ⟨hB1, hB, hle, htot⟩, he⟩ := ht
  have hK : 0 < 2 ^ (11 - B) := Nat.two_pow_pos _
  have hy : x * 2 ^ (11 - B) < 2048 := by
    have h2 : 2 ^ B * 2 ^ (11 - B) = 2048 := by
      rw [← Nat.pow_add, show B + (11 - B) = 11 by omega]
    calc x * 2 ^ (11 - B) < 2 ^ B * 2 ^ (11 - B) := Nat.mul_lt_mul_of_pos_right hx hK
      _ = 2048 := h2
  obtain ⟨s', n', h1, h2⟩ := treeTable_decode full B hB1 hB hle htot _ hy
  rw [Nat.mul_div_cancel _ hK, h] at h1
  simp only [Option.some.injEq, Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  rw [← he, List.getElem?_map] at h2
  cases hg : self.entries.val[x * 2 ^ (11 - B)]? with
  | none => rw [hg] at h2; cases h2
  | some e =>
    rw [hg] at h2
    simp only [Option.map_some, Option.some.injEq] at h2
    have he16 : e.val ≤ 65535 := by scalar_tac
    unfold entryVal at h2
    omega

/-- Where part `k` of `part` symbols each starts, cut at the `n` symbols there are. -/
def pst (n part k : Nat) : Nat := min (k * part) n

theorem pst_mono (n part j k : Nat) (h : j ≤ k) : pst n part j ≤ pst n part k := by
  unfold pst
  exact min_le_min_right _ (Nat.mul_le_mul_right _ h)

/-- The parts' verdicts on the frame, in order (RFC 8878 section 4.2.2): part `k` holds the
symbols from `pst k` to `pst (k + 1)`, read from its stream's span. -/
def partVerdicts {N : Std.Usize} (full : List Nat) (B F : Nat) (spans : Std.Array Span N) (n part : Nat) :
    List spec.Stream :=
  (List.range N.val).map fun k =>
    fv (frameFrom full B F (spans.val[k]!).start.val (pst n part (k + 1) - pst n part k) (spans.val[k]!).at.val)
      (spans.val[k]!).start.val

/-- What `decode_paired` gives: the first part that does not decode gives the result, and
otherwise all the parts' symbols in order. -/
def pairedOf {N : Std.Usize} (full : List Nat) (B F : Nat) (spans : Std.Array Span N) (n part : Nat) : spec.Four :=
  fourOf 0 (partVerdicts full B F spans n part) []

theorem verdicts_drop {N : Std.Usize} (full : List Nat) (B F : Nat) (spans : Std.Array Span N) (n part k : Nat)
    (hk : k < N.val) :
    (partVerdicts full B F spans n part).drop k =
      fv (frameFrom full B F (spans.val[k]!).start.val (pst n part (k + 1) - pst n part k) (spans.val[k]!).at.val)
        (spans.val[k]!).start.val :: (partVerdicts full B F spans n part).drop (k + 1) := by
  have hl : k < (partVerdicts full B F spans n part).length := by simp [partVerdicts, hk]
  rw [List.drop_eq_getElem_cons hl]
  simp [partVerdicts]

theorem take_setSlice {α : Type _} (o s : List α) (p : Nat) (h : p + s.length ≤ o.length) (x : Nat)
    [Inhabited α] (hx : p ≤ x) (hx2 : x < p + s.length) : (o.setSlice! p s)[x]! = s[x - p]! :=
  List.getElem!_setSlice!_middle _ _ _ _ ⟨hx, by omega, by omega⟩

theorem app_written_get (L0 L' : List Nat) (s : List MU) (h : L0.map some ++ written s = L'.map some)
    (j : Nat) (hj : j < L'.length) :
    (if j < L0.length then some L0[j]! else (s[j - L0.length]!).map UScalar.val) = some L'[j]! := by
  have hlen := congrArg List.length h
  simp only [List.length_append, List.length_map] at hlen
  have h2 := congrArg (fun l => l[j]?) h
  simp only [List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some] at h2
  by_cases hj0 : j < L0.length
  · rw [if_pos hj0]
    rw [List.getElem?_append_left (by simp only [List.length_map]; exact hj0), List.getElem?_map,
      List.getElem?_eq_getElem hj0, Option.map_some] at h2
    rw [getElem!_pos L0 j hj0, getElem!_pos L' j hj]; exact Option.some.inj h2
  · rw [if_neg hj0]
    rw [List.getElem?_append_right (by simp only [List.length_map]; omega), List.length_map,
      List.getElem?_map, List.getElem?_eq_getElem (by omega), Option.map_some] at h2
    rw [getElem!_pos s _ (by omega), getElem!_pos L' j hj]
    simpa using h2

/-- `decode_paired`'s last loop: each part finishes from where the rounds left it, by
`decode`, and the first that fails gives the result. -/
theorem finish_parts_spec {N : Std.Usize} (self : Huffman) (full : List Nat) (B : Nat) (ht : Table self full B)
    (frame : Slice Std.U8) (hm : 8 * frame.length + 7 ≤ Usize.max) (spans : Std.Array Span N)
    (hsp : ∀ k < N.val, 64 ≤ (spans.val[k]!).start.val ∧ (spans.val[k]!).start.val ≤ (spans.val[k]!).at.val ∧
      (spans.val[k]!).at.val ≤ 8 * frame.length)
    (ends ats : Std.Array Std.Usize N) (readers : Std.Array Reader N) (n part : Nat)
    (hends : ∀ k < N.val, (ends.val[k]!).val = pst n part (k + 1))
    (hats : ∀ k < N.val, pst n part k ≤ (ats.val[k]!).val ∧ (ats.val[k]!).val ≤ pst n part (k + 1))
    (hn : pst n part N.val = n) (out : Slice MU) (hol : out.length = n)
    (hl : ∀ k < N.val, PLane full B (spec.le (nats frame.val)) (spans.val[k]!).start.val (spans.val[k]!).at.val
      (pst n part k) (readers.val[k]!) (ats.val[k]!).val out.val) :
    Huffman.decode_paired_loop2 self frame spans out ends ats readers 0#usize ⦃ r =>
      FourPost (pairedOf full B (spec.le (nats frame.val)) spans n part) r ⦄ := by
  set F := spec.le (nats frame.val)
  set vs := partVerdicts full B F spans n part
  unfold Huffman.decode_paired_loop2
  refine loop_run _ (fun x : Slice MU × Std.Usize => N.val - x.2.val)
    (fun x => x.2.val ≤ N.val ∧ x.1.length = n ∧
      (∀ j, x.2.val ≤ j → j < N.val → PLane full B F (spans.val[j]!).start.val (spans.val[j]!).at.val
        (pst n part j) (readers.val[j]!) (ats.val[j]!).val x.1.val) ∧
      ∃ acc : List Nat, acc.length = pst n part x.2.val ∧
        pairedOf full B F spans n part = fourOf x.2.val (vs.drop x.2.val) acc ∧
        ∀ y < pst n part x.2.val, (x.1.val[y]!).map UScalar.val = some acc[y]!)
    (fun _ r => FourPost (pairedOf full B F spans n part) r)
    ?_ (out, 0#usize) ⟨by simp, hol, fun j _ hj => hl j hj, [], by simp [pst], by simp [pairedOf, vs],
      fun y hy => absurd hy (by simp [pst])⟩
  rintro ⟨o, k⟩ ⟨hk, hol', hpl, acc, hacc, hpo, hpre⟩
  dsimp only at hk hol' hpl hacc hpo hpre ⊢
  unfold Huffman.decode_paired_loop2.body
  split
  · rename_i hlt
    have hkN : k.val < N.val := by scalar_tac
    obtain ⟨hs64, hsa, ha8⟩ := hsp k.val hkN
    obtain ⟨q, L0, hq, hP, hst, hL0⟩ := hpl k.val (le_refl _) hkN
    obtain ⟨hpa, hpb⟩ := hats k.val hkN
    have hend := hends k.val hkN
    have hsl : k.val < spans.val.length := by rw [spans.property]; exact hkN
    have hrl : k.val < readers.val.length := by rw [readers.property]; exact hkN
    have hal : k.val < ats.val.length := by rw [ats.property]; exact hkN
    have hel : k.val < ends.val.length := by rw [ends.property]; exact hkN
    step as ⟨s, hs⟩
    step as ⟨r, hr⟩
    have hsk : s = spans.val[k.val]! := by rw [hs, getElem!_pos spans.val k.val hsl]
    have hrk : r = readers.val[k.val]! := by rw [hr, getElem!_pos readers.val k.val hrl]
    step with reader_at_spec r q (by rw [hrk]; exact hq) as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    have hi1v : i1.val = (ats.val[k.val]!).val := by rw [hi1, getElem!_pos ats.val k.val hal]
    have hi2v : i2.val = pst n part (k.val + 1) := by rw [hi2, ← getElem!_pos ends.val k.val hel, hend]
    have hpn : pst n part (k.val + 1) ≤ n := min_le_right _ _
    step as ⟨s1, back, hs1, hs1l, hback⟩
    have hP' := hP
    obtain ⟨hL0l, hqa, -⟩ := hP'
    have hIn : InFrame ({ frame, start := s.start, «at» := i } : Bits) := by
      refine ⟨by rw [hsk]; exact hs64, ?_, hm⟩
      show i.val ≤ 8 * frame.length
      rw [hi]; omega
    apply WP.spec_bind (decode_pos_spec self full B ht { frame, start := s.start, «at» := i } hIn
      (spans.val[k.val]!).at.val ((ats.val[k.val]!).val - pst n part k.val) L0
      (by rw [hsk]; exact hsa) ha8 (by rw [hsk]; show Pos _ _ _ _ _ _ i.val L0; rw [hi]; exact hP) s1)
    rintro ⟨fin, s2⟩ hpost
    dsimp only at hpost
    have hlen : (ats.val[k.val]!).val - pst n part k.val + s1.length = pst n part (k.val + 1) - pst n part k.val := by
      rw [hs1l, hi1v, hi2v]; omega
    rw [hlen, hsk] at hpost
    have hdrop := verdicts_drop full B F spans n part k.val hkN
    rw [hdrop] at hpo
    cases hff : frameFrom full B F (spans.val[k.val]!).start.val (pst n part (k.val + 1) - pst n part k.val)
        (spans.val[k.val]!).at.val with
    | none =>
      rw [hff] at hpost hpo
      simp only [fv, fourOf] at hpo
      rw [hpost]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, Steps, WP.spec_ok]
      rw [hpo]
      simp [FourPost, core.convert.FromSame]
    | some p =>
      obtain ⟨L', q'⟩ := p
      rw [hff] at hpost hpo
      simp only [fv] at hpost hpo
      split at hpost
      · rename_i hqs
        rw [if_pos hqs] at hpo
        simp only [fourOf] at hpo
        obtain ⟨hfin, hw⟩ := hpost
        rw [hfin]
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        have hk1 : k.val + 1 ≤ Usize.max := by scalar_tac
        step as ⟨k1, hk1v⟩
        have hL'l : L'.length = pst n part (k.val + 1) - pst n part k.val :=
          frameFrom_length full B F _ _ _ _ _ hff
        have hs2l : s2.length = s1.length := by
          have h3 := congrArg List.length hw
          simp only [List.length_append, List.length_map] at h3
          have h4 := hs1l
          simp only [Slice.length] at h4 ⊢
          rw [hi1v, hi2v] at h4
          omega
        have hob : ∀ y, ((back s2).val[y]!) =
            if (ats.val[k.val]!).val ≤ y ∧ y < pst n part (k.val + 1) then s2.val[y - (ats.val[k.val]!).val]!
            else o.val[y]! := by
          intro y
          rw [hback, Slice.setSlice!_val, hi1v]
          split_ifs with hy
          · exact List.getElem!_setSlice!_middle _ _ _ _ ⟨hy.1, by simp only [Slice.length] at hs2l hs1l; omega,
              by simp only [Slice.length] at hol'; omega⟩
          · exact List.getElem!_setSlice!_same _ _ _ _ (by simp only [Slice.length] at hs2l hs1l; omega)
        refine ⟨⟨by dsimp only; omega, by dsimp only; rw [hback, Slice.setSlice!_length]; exact hol',
          fun j hj1 hj2 => ?_, acc ++ L', ?_, ?_, fun y hy => ?_⟩, by dsimp only; omega, fun _ h => h⟩
        · dsimp only at hj1 ⊢
          have hpj := hpl j (by omega) hj2
          obtain ⟨qj, Lj, hqj, hPj, hstj, hLj⟩ := hpj
          refine ⟨qj, Lj, hqj, hPj, hstj, fun y hy => ?_⟩
          rw [hob, if_neg]
          · exact hLj y hy
          · have := pst_mono n part (k.val + 1) j (by omega); omega
        · dsimp only; simp only [List.length_append]; rw [hacc, hL'l, hk1v]
          have := pst_mono n part k.val (k.val + 1) (by omega); omega
        · dsimp only; rw [hpo, hk1v]
        · dsimp only at hy ⊢
          rw [hk1v] at hy
          rw [hob]
          by_cases hyk : y < pst n part k.val
          · rw [if_neg (by omega), hpre y hyk, getElem!_append_left' (by omega)]
          · have hyl : y - pst n part k.val < L'.length := by omega
            have hg := app_written_get L0 L' s2.val hw (y - pst n part k.val) hyl
            rw [getElem!_append_right' (by omega), hacc, ← hg]
            by_cases hya : (ats.val[k.val]!).val ≤ y
            · rw [if_pos ⟨hya, by omega⟩, if_neg (by omega)]
              congr 2; omega
            · rw [if_neg (by omega), if_pos (by omega)]
              have := hL0 (y - pst n part k.val) (by omega)
              rw [show pst n part k.val + (y - pst n part k.val) = y by omega] at this
              exact this
      · rename_i hqs
        rw [if_neg hqs] at hpo
        simp only [fourOf] at hpo
        rw [hpost]
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, Steps, WP.spec_ok]
        rw [hpo]
        simp [FourPost, core.convert.FromSame]
  · simp only [Steps, WP.spec_ok]
    have hkN : k.val = N.val := by scalar_tac
    rw [hkN, List.drop_eq_nil_of_le (by simp [vs, partVerdicts])] at hpo
    simp only [fourOf] at hpo
    rw [hpo]
    refine ⟨rfl, ?_⟩
    dsimp only
    rw [hkN, hn] at hacc hpre
    apply List.ext_getElem (by simp only [written, List.length_map]; rw [hacc]; exact hol')
    intro y h1 h2
    simp only [written, List.length_map] at h1 h2 ⊢
    rw [List.getElem_map, List.getElem_map]
    have := hpre y (by simp only [Slice.length] at hol'; omega)
    rw [getElem!_pos o.val y h1, getElem!_pos acc y h2] at this
    exact this

/-- `decode_paired`'s middle loop: rounds of paired lookups while every part has room, each
moving every part on. -/
theorem paired_rounds_spec {N : Std.Usize} (self : Huffman) (full : List Nat) (B : Nat) (ht : Table self full B)
    (pairs : Std.Array Std.U32 2048#usize) (hpaired : self.paired = true) (hps : self.pairs = some pairs)
    (hpt : PairTable pairs full B) (frame : Slice Std.U8) (out : Slice MU)
    (ends ats : Std.Array Std.Usize N) (readers : Std.Array Reader N) (lo a0 st : Nat → Nat) (hN : 0 < N.val)
    (hap : Apart N.val st (fun k => (ends.val[k]!).val) out.length) (hlo : ∀ k < N.val, 64 ≤ lo k)
    (hl : ∀ k < N.val, PLane full B (spec.le (nats frame.val)) (lo k) (a0 k) (st k) (readers.val[k]!)
      (ats.val[k]!).val out.val ∧ (ats.val[k]!).val ≤ (ends.val[k]!).val) :
    Huffman.decode_paired_loop1 self frame out ends ats readers ⦃ r =>
      r.1.length = out.length ∧ ∀ k < N.val, PLane full B (spec.le (nats frame.val)) (lo k) (a0 k) (st k)
        (r.2.2.val[k]!) (r.2.1.val[k]!).val r.1.val ∧ (r.2.1.val[k]!).val ≤ (ends.val[k]!).val ⦄ := by
  set F := spec.le (nats frame.val)
  have hsym := table_sym self full B ht
  have hc := ht.2.1
  unfold Huffman.decode_paired_loop1
  refine loop_run _ (fun x : Slice MU × Std.Array Std.Usize N × Std.Array Reader N =>
      (ends.val[0]!).val - (x.2.1.val[0]!).val)
    (fun x => x.1.length = out.length ∧ ∀ k < N.val, PLane full B F (lo k) (a0 k) (st k)
        (x.2.2.val[k]!) (x.2.1.val[k]!).val x.1.val ∧ (x.2.1.val[k]!).val ≤ (ends.val[k]!).val)
    (fun _ (r : Slice MU × Std.Array Std.Usize N × Std.Array Reader N) =>
      r.1.length = out.length ∧ ∀ k < N.val, PLane full B F (lo k) (a0 k) (st k)
        (r.2.2.val[k]!) (r.2.1.val[k]!).val r.1.val ∧ (r.2.1.val[k]!).val ≤ (ends.val[k]!).val)
    ?_ (out, ats, readers) ⟨rfl, hl⟩
  rintro ⟨o, ps, rs⟩ ⟨hol, hln⟩
  dsimp only at hol hln ⊢
  unfold Huffman.decode_paired_loop1.body
  apply WP.spec_bind (rounds_spec ends ps (fun k hk => (hln k hk).2))
  intro rn hrn
  split
  · simp only [Steps, WP.spec_ok]; exact ⟨hol, hln⟩
  · rename_i hne
    have hrn1 : 1 ≤ rn.val := by
      by_contra h0
      exact hne (UScalar.eq_of_val_eq (by simp; omega))
    step with pair_windows_spec self full B hc hsym pairs hpaired hps hpt frame o rs ps rn lo a0 st
      (fun k => (ends.val[k]!).val) (by rw [hol]; exact hap)
      (fun k hk => by have := hrn k hk; have := (hln k hk).2; omega) hlo (fun k hk => (hln k hk).1)
      as ⟨b, o', rs', ps', hol', hpw⟩
    split
    · rename_i hb
      apply WP.spec_bind (moved_spec ps ps' rn (fun k hk => (hpw k hk).2.2.2 hb))
      intro b1 hb1
      subst hb1
      simp only [massert, if_true, bind_ok, Steps, WP.spec_ok]
      refine ⟨⟨by rw [hol', hol], fun k hk => ⟨(hpw k hk).1, by have := (hpw k hk).2.2.1; omega⟩⟩, ?_,
        fun _ h => h⟩
      have h1 := (hpw 0 hN).2.2.2 hb
      have h2 := (hpw 0 hN).2.2.1
      omega
    · simp only [Steps, WP.spec_ok]
      exact ⟨by rw [hol', hol], fun k hk => ⟨(hpw k hk).1, by have := (hpw k hk).2.2.1; omega⟩⟩

/-- The paired path (RFC 8878 section 4.2.2): `N` streams, part `k` of the `n` symbols from
`k * part` to `(k + 1) * part` (cut at `n`), give the RFC's symbols in order or the first
failing part's refusal. -/
theorem decode_paired_spec {N : Std.Usize} (self : Huffman) (full : List Nat) (B : Nat) (ht : Table self full B)
    (pairs : Std.Array Std.U32 2048#usize) (hpaired : self.paired = true) (hps : self.pairs = some pairs)
    (hpt : PairTable pairs full B)
    (frame : Slice Std.U8) (hm : 8 * frame.length + 7 ≤ Usize.max) (spans : Std.Array Span N)
    (hsp : ∀ k < N.val, 64 ≤ (spans.val[k]!).start.val ∧ (spans.val[k]!).start.val ≤ (spans.val[k]!).at.val ∧
      (spans.val[k]!).at.val ≤ 8 * frame.length)
    (out : Slice MU) (part : Std.Usize) (hN : 0 < N.val) (hNp : N.val * part.val ≤ Usize.max)
    (hge : out.length ≤ N.val * part.val) (hle : (N.val - 1) * part.val ≤ out.length) :
    Huffman.decode_paired self frame spans out part ⦃ r =>
      FourPost (pairedOf full B (spec.le (nats frame.val)) spans out.length part.val) r ⦄ := by
  set F := spec.le (nats frame.val)
  set n := out.length
  unfold Huffman.decode_paired
  step as ⟨i, hi⟩
  have hmi : i ≥ Slice.len out := by simp only [ge_iff_le]; scalar_tac
  step
  step as ⟨i2, hi2⟩
  have hi2p : i2.val * part.val ≤ Usize.max := by rw [hi2]; exact le_trans (Nat.mul_le_mul_right _ (by omega)) hNp
  step as ⟨i3, hi3⟩
  have hmi3 : i3 ≤ Slice.len out := by scalar_tac
  step
  have hsp7 : ∀ k < N.val, (spans.val[k]!).at.val + 7 ≤ Usize.max := fun k hk => by
    have := (hsp k hk).2.2; omega
  apply WP.spec_bind (init_parts_spec spans out part hNp hsp7 _ _ _)
  rintro ⟨e1, a1, r1⟩ hinit
  dsimp only at hinit
  have hkp : ∀ k < N.val, k * part.val ≤ n := fun k hk =>
    le_trans (Nat.mul_le_mul_right _ (by omega)) hle
  have hends : ∀ k < N.val, (e1.val[k]!).val = pst n part.val (k + 1) := fun k hk => (hinit k hk).1
  have hats : ∀ k < N.val, (a1.val[k]!).val = pst n part.val k := fun k hk => by
    rw [(hinit k hk).2.1]; unfold pst; exact (min_eq_left (hkp k hk)).symm
  have hap : Apart N.val (pst n part.val) (fun k => (e1.val[k]!).val) out.length := by
    refine ⟨fun k hk => ⟨?_, ?_⟩, fun j k hjk hk => ?_⟩ <;> dsimp only
    · rw [hends k hk]; exact pst_mono _ _ _ _ (by omega)
    · rw [hends k hk]; exact min_le_right _ _
    · rw [hends j (by omega)]; exact pst_mono _ _ _ _ hjk
  apply WP.spec_bind (paired_rounds_spec self full B ht pairs hpaired hps hpt frame out e1 a1 r1
    (fun k => (spans.val[k]!).start.val) (fun k => (spans.val[k]!).at.val) (pst n part.val) hN hap
    (fun k hk => (hsp k hk).1)
    (fun k hk => ⟨⟨(spans.val[k]!).at.val, [], (hinit k hk).2.2,
      by rw [hats k hk, Nat.sub_self]; exact pos_zero _ _ _ _ _, by rw [hats k hk], fun j hj => absurd hj (by simp)⟩,
      by rw [hats k hk, hends k hk]; exact pst_mono _ _ _ _ (by omega)⟩))
  rintro ⟨o, a2, r2⟩ ⟨hol, hln⟩
  dsimp only at hol hln
  exact finish_parts_spec self full B ht frame hm spans hsp e1 a2 r2 n part.val hends
    (fun k hk => ⟨by obtain ⟨_, _, _, _, h, _⟩ := (hln k hk).1; exact h, by rw [← hends k hk]; exact (hln k hk).2⟩)
    (by unfold pst; exact min_eq_right hge) o hol (fun k hk => (hln k hk).1)

/-- The paired path on one stream (RFC 8878 sections 3.1.1.3.1 and 4.2.2), with one part of
all `n` symbols, as `decode_literals` calls it: the RFC's symbols and `Ok` exactly when
`decodeStream` decodes the stream, and otherwise its refusal. -/
theorem decode_paired_one (self : Huffman) (full : List Nat) (B : Nat) (ht : Table self full B)
    (pairs : Std.Array Std.U32 2048#usize) (hpaired : self.paired = true) (hps : self.pairs = some pairs)
    (hpt : PairTable pairs full B)
    (frame : Slice Std.U8) (hm : 8 * frame.length + 7 ≤ Usize.max) (spans : Std.Array Span 1#usize)
    (bytes : List Nat) (h0 : StreamAt frame (spans.val[0]!) bytes)
    (out : Slice MU) (part : Std.Usize) (hpart : part.val = out.length) :
    Huffman.decode_paired self frame spans out part ⦃ r =>
      match spec.decodeStream full B bytes out.length with
      | .ok l => r.1 = .Ok () ∧ written r.2.val = l.map some
      | .pastStart => r.1 = .Err (Error.Invalid PAST_START)
      | .bitsLeft => r.1 = .Err (Error.Invalid BITS_LEFT)
      | .noMark => False ⦄ := by
  have hc := ht.2.1
  have hsp : ∀ k < (1#usize).val, 64 ≤ (spans.val[k]!).start.val ∧
      (spans.val[k]!).start.val ≤ (spans.val[k]!).at.val ∧ (spans.val[k]!).at.val ≤ 8 * frame.length := by
    intro k hk
    have : k = 0 := by simp at hk; omega
    subst this
    exact streamAt_span _ _ _ h0
  have hol : out.length ≤ Usize.max := out.property
  have h1 : (1#usize).val = 1 := by simp
  apply WP.spec_mono (decode_paired_spec self full B ht pairs hpaired hps hpt frame hm spans hsp out part
    (by rw [h1]; omega) (by rw [h1, hpart]; omega) (by rw [h1, hpart]; omega) (by rw [h1]; simp))
  intro r hr
  have he : pairedOf full B (spec.le (nats frame.val)) spans out.length part.val =
      fourOf 0 [spec.decodeStream full B bytes out.length] [] := by
    unfold pairedOf partVerdicts
    rw [show List.range (1#usize).val = [0] from rfl]
    simp only [List.map_cons, List.map_nil]
    rw [show pst out.length part.val (0 + 1) - pst out.length part.val 0 = out.length by
      unfold pst; rw [hpart]; simp]
    rw [fv_stream full B hc frame _ bytes h0]
  rw [he] at hr
  revert hr
  cases spec.decodeStream full B bytes out.length <;> simp [fourOf, FourPost]

/-- The paired path on four streams (RFC 8878 sections 3.1.1.3.1 and 4.2.2), each part of
`(n + 3) / 4` symbols but the last, as `decode_literals` calls it once `quarter` accepts the
split: the RFC's symbols and `Ok` exactly when `decodeFour` decodes them, and otherwise the first
failing stream's refusal. -/
theorem decode_paired_four (self : Huffman) (full : List Nat) (B : Nat) (ht : Table self full B)
    (pairs : Std.Array Std.U32 2048#usize) (hpaired : self.paired = true) (hps : self.pairs = some pairs)
    (hpt : PairTable pairs full B)
    (frame : Slice Std.U8) (hm : 8 * frame.length + 7 ≤ Usize.max) (spans : Std.Array Span 4#usize)
    (b0 b1 b2 b3 : List Nat) (h0 : StreamAt frame (spans.val[0]!) b0) (h1 : StreamAt frame (spans.val[1]!) b1)
    (h2 : StreamAt frame (spans.val[2]!) b2) (h3 : StreamAt frame (spans.val[3]!) b3)
    (out : Slice MU) (part : Std.Usize) (hpart : part.val = (out.length + 3) / 4)
    (hq : ¬ (out.length < 6 ∨ out.length < 3 * ((out.length + 3) / 4))) (hn3 : out.length + 3 ≤ Usize.max) :
    Huffman.decode_paired self frame spans out part ⦃ r =>
      FourPost (spec.decodeFour full B [b0, b1, b2, b3] out.length) r ⦄ := by
  have hc := ht.2.1
  have hsp : ∀ k < (4#usize).val, 64 ≤ (spans.val[k]!).start.val ∧
      (spans.val[k]!).start.val ≤ (spans.val[k]!).at.val ∧ (spans.val[k]!).at.val ≤ 8 * frame.length := by
    intro k hk
    have : k < 4 := by simpa using hk
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
    · exact streamAt_span _ _ _ h0
    · exact streamAt_span _ _ _ h1
    · exact streamAt_span _ _ _ h2
    · exact streamAt_span _ _ _ h3
  have h4 : (4#usize).val = 4 := by simp
  apply WP.spec_mono (decode_paired_spec self full B ht pairs hpaired hps hpt frame hm spans hsp out part
    (by rw [h4]; omega) (by rw [h4, hpart]; omega) (by rw [h4, hpart]; omega) (by rw [h4, hpart]; omega))
  intro r hr
  have hcnt : ∀ k < 4, pst out.length part.val (k + 1) - pst out.length part.val k =
      spec.quarterCount out.length k := by
    intro k hk
    unfold pst spec.quarterCount
    rw [hpart]
    split_ifs with hk3
    · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> omega
    · have : k = 3 := by omega
      subst this; omega
  have he : pairedOf full B (spec.le (nats frame.val)) spans out.length part.val =
      spec.decodeFour full B [b0, b1, b2, b3] out.length := by
    unfold pairedOf partVerdicts spec.decodeFour
    rw [if_neg hq, fourFrom_eq]
    simp only [List.mapIdx_cons, List.mapIdx_nil]
    rw [show List.range (4#usize).val = [0, 1, 2, 3] from rfl]
    simp only [List.map_cons, List.map_nil]
    rw [hcnt 0 (by omega), hcnt 1 (by omega), hcnt 2 (by omega), hcnt 3 (by omega),
      fv_stream full B hc frame _ b0 h0, fv_stream full B hc frame _ b1 h1,
      fv_stream full B hc frame _ b2 h2, fv_stream full B hc frame _ b3 h3]
  rw [he] at hr
  exact hr

/-- `Huffman::read`, `pair` and `decode_paired`, end to end: the RFC's example tree (section
4.2.1.3), paired for a block of 4096 symbols, and four one-byte streams `0b0110_1001`, each the
symbols 0, 1, 2, reach `Ok` and write them four times over. Every premise of
`decode_paired_four` holds here. -/
theorem paired_example (self : Huffman) (bytes : Bytes) (frame0 : Slice Std.U8)
    (hb : bytes.val = [132#u8, 0x43#u8, 0x20#u8, 0x10#u8])
    (frame : Slice Std.U8) (hf : nats frame.val = [0, 0, 0, 0, 0, 0, 0, 0, 105, 105, 105, 105])
    (spans : Std.Array Span 4#usize)
    (hsp : spans.val.map (fun s => (s.start.val, s.at.val)) = [(64, 70), (72, 78), (80, 86), (88, 94)])
    (out : Slice (core.mem.maybe_uninit.MaybeUninit Std.U8)) (hout : out.length = 12)
    (size compressed part : Std.Usize) (hsize : size.val = 4096) (hcomp : compressed.val = 0)
    (hpart : part.val = 3) :
    (do
      let r ← Huffman.read self bytes frame0
      let p ← Huffman.pair r.2.2 size compressed
      Huffman.decode_paired p.2 frame spans out part) ⦃ r =>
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
  have hag := hagree
  simp only [OfAgrees, example_weights] at hag
  obtain ⟨hpf, -, -, -, -, hlen⟩ := hag
  have hmax := usize_size_max
  simp only [UScalar.size_def] at hmax
  apply WP.spec_bind (pair_spec r.2.2 _ _ ht hlen (fun h => by rw [hpf] at h; cases h) size compressed
    (by omega) (by omega))
  intro p hp
  obtain ⟨hb1, hent, hlong, -, hpd, hpp⟩ := hp
  have hp1 : p.1 = true := by rw [hb1, hsize, hcomp]; decide
  have hpaired := hpd hp1
  obtain ⟨pr, hps, hpt⟩ := hpp hpaired
  have ht' : Table p.2 _ _ := ⟨by rw [hlong]; exact ht.1, ht.2.1, by rw [hent]; exact ht.2.2⟩
  have hl : frame.length = 12 := by
    have := congrArg List.length hf; simp [nats] at this; exact this
  have hm : 8 * frame.length + 7 ≤ Usize.max := by omega
  have hsl : spans.val.length = 4 := arr4_len spans
  have hget : ∀ k, (hk : k < 4) → ((spans.val[k]!).start.val, (spans.val[k]!).at.val) =
      [(64, 70), (72, 78), (80, 86), (88, 94)][k]! := by
    intro k hk
    rw [← hsp, getElem!_pos (spans.val.map _) k (by simp; omega), getElem!_pos spans.val k (by omega),
      List.getElem_map]
  have hs := fun k (hk : k < 4) => (Prod.mk.inj (hget k hk))
  apply WP.spec_mono (decode_paired_four p.2 _ _ ht' pr hpaired hps hpt frame hm spans [105] [105] [105] [105]
    (streamAt_one frame hf _ 0 (by omega) (hs 0 (by omega)).1 (hs 0 (by omega)).2)
    (streamAt_one frame hf _ 1 (by omega) (hs 1 (by omega)).1 (hs 1 (by omega)).2)
    (streamAt_one frame hf _ 2 (by omega) (hs 2 (by omega)).1 (hs 2 (by omega)).2)
    (streamAt_one frame hf _ 3 (by omega) (hs 3 (by omega)).1 (hs 3 (by omega)).2) out part
    (by rw [hpart, hout]) (by rw [hout]; decide) (by omega))
  intro r' hr'
  have hd : spec.decodeFour [4, 3, 2, 0, 1, 1] 4 [[105], [105], [105], [105]] 12 =
      .ok [0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2] := by decide
  rw [hout, hd] at hr'
  simpa [FourPost] using hr'

end zstd_decoder
