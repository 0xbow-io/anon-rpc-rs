/-
`spread` (src/lib.rs), the FSE decoding table's symbol spread, proved on the extracted code: within
its assertions it returns for every list of counts without a panic, and for counts of at least -1,
as the FSE table description gives them, it builds the table of RFC 8878 section 4.1.1, written
from the RFC in `Spec.Fse`, or refuses with `COUNTS` exactly when the counts do not fill it.
-/
module
public import ZstdDecoder.Proofs.Scatter
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow
open zstd_decoder.spec

namespace zstd_decoder

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- The symbol `spread` puts in cell `i` of a table of 2^log cells: the RFC table's, with every
negative count taken as -1. -/
def cellOf (log : Nat) (counts : List Int) (i : Nat) : Nat :=
  let size := 2 ^ log
  let high := size - (negs counts).length
  if i < high then (spreadOrder counts).getD ((visits size high).idxOf i) 0
  else (negs counts).getD (size - 1 - i) 0

/-- What `spread` leaves: each count's magnitude in `next`, and either `Ok`, with the counts
filling the table and each cell holding `cellOf`'s symbol, or `COUNTS` when they do not fill it. -/
def Spread {T : Type} {SLOTS : Std.Usize} (log : Nat) (f : Std.U8 → T) (counts : List Int)
    (symbols0 : List T) (next0 : List Std.U16) (r : core.result.Result Unit Error)
    (symbols : Std.Array T SLOTS) (next : Slice Std.U16) : Prop :=
  next.val.length = next0.length ∧
  (∀ s < counts.length, (next.val.getD s 0#u16).val = (counts.getD s 0).natAbs) ∧
  (∀ s, counts.length ≤ s → next.val[s]? = next0[s]?) ∧
  match r with
  | .Ok () => (spreadOrder counts).length + (negs counts).length = 2 ^ log ∧
    (∀ i < 2 ^ log, ∃ b : Std.U8, symbols.val[i]? = some (f b) ∧ b.val = cellOf log counts i) ∧
    ∀ i, 2 ^ log ≤ i → symbols.val[i]? = symbols0[i]?
  | .Err e => e = COUNTS ∧ (spreadOrder counts).length + (negs counts).length ≠ 2 ^ log

/-- `spread` returns for every list of counts within its assertions, without a panic, with what
`Spread` says. -/
theorem spread_spec {T : Type} {SLOTS : Std.Usize} (copy : core.marker.Copy T)
    (inst : core.convert.From T Std.U8) (f : Std.U8 → T) (hf : ∀ b, inst.from b = ok (f b))
    (log : Std.U8) (counts : Slice Std.I16) (symbols : Std.Array T SLOTS) (next : Slice Std.U16)
    (h4 : 4 ≤ log.val) (hS : SLOTS.val ≤ 512) (hL : 2 ^ log.val ≤ SLOTS.val)
    (hc : counts.val.length ≤ 256) (hn : counts.val.length ≤ next.val.length) :
    spread copy inst log counts symbols next ⦃ r =>
      Spread log.val f (ints counts) symbols.val next.val r.1 r.2.1 r.2.2 ⦄ := by
  have hl9 : log.val ≤ 9 := by
    by_contra h
    have : 2 ^ 10 ≤ 2 ^ log.val := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hnb : 32 ≤ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> omega
  have hU := usize_big
  have hsb : STATE_BITS.val = 9 := by unfold STATE_BITS; rfl
  have hshift : ∀ n : Nat, n ≤ 9 → 1 <<< n % Usize.size = 2 ^ n := fun n hn => by
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt]
    exact lt_of_lt_of_le (Nat.pow_lt_pow_right (by norm_num) (by omega : n < 32)) hU
  unfold spread
  step*
  have hi1 : i1.val = 2 ^ log.val := by rw [i1_post, hshift _ hl9]
  have hlay := lay_out_spec copy inst f hf i1 counts symbols next (Array.repeat 520#usize 0#u8) hc
    (by omega) hS (by have := Nat.two_pow_pos log.val; omega) hn
  step*
  · rename_i hcf
    cases r with
    | Err e => simp only [hcf] at cf_post; cases cf_post
    | Ok high =>
      simp only [hcf, core.ops.control_flow.ControlFlow.Continue.injEq] at cf_post
      subst cf_post
      obtain ⟨hnl, hn1, hn2, hhigh, hsum, hsym, hord⟩ := r_post
      have hsc := scatter_spec copy inst f hf log.val h4 i1 val hi1 (by omega) hL (by omega)
        order1 symbols1
      step*
      obtain ⟨hw1, hw2⟩ := symbols2_post
      refine ⟨hnl, hn1, hn2, by omega, fun i hi => ?_, fun i hi => ?_⟩
      · have hhv : 2 ^ log.val - (negs (ints counts)).length = val.val := by omega
        simp only [cellOf, hhv]
        by_cases hlt : i < val.val
        · rw [ite_eq_left hlt]
          obtain ⟨K, hK, hKe⟩ := place_surj log.val h4 i hi
          have hp : fsePlace (2 ^ log.val) K < val.val := by rw [hKe]; exact hlt
          have hw := hw1 K hK hp
          have hbl := below_lt log.val h4 val.val (by omega) K hK hp
          have ho := hord _ hbl
          obtain ⟨hvb, hv⟩ := visits_getElem (2 ^ log.val) val.val K hK hp
          have hidx : (visits (2 ^ log.val) val.val).idxOf i = below (2 ^ log.val) val.val K := by
            rw [← hKe, ← hv]; exact List.Nodup.idxOf_getElem (visits_nodup log.val h4 val.val) _ hvb
          rw [hidx]
          have hso : below (2 ^ log.val) val.val K < (spreadOrder (ints counts)).length := by omega
          rw [List.getElem?_eq_getElem hso] at ho
          rcases ho' : order1.val[below (2 ^ log.val) val.val K]? with _ | b
          · rw [ho'] at ho; simp at ho
          · rw [ho'] at ho hw
            refine ⟨b, by rw [← hKe, hw]; rfl, ?_⟩
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hso]
            simpa using ho
        · rw [ite_eq_right hlt]
          have h2 := hw2 i (by omega)
          obtain ⟨h1, _⟩ := hsym i (by omega)
          obtain ⟨b, hb1, hb2⟩ := h1 ⟨by omega, by omega⟩
          exact ⟨b, by rw [h2, hb1], by rw [hb2, hi1]⟩
      · rw [hw2 i (by omega)]
        rcases Nat.lt_or_ge i SLOTS.val with hs | hs
        · exact (hsym i hs).2 (by omega)
        · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  · rename_i hcf
    cases r with
    | Ok high => simp only [hcf] at cf_post; cases cf_post
    | Err e' =>
      simp only [hcf, core.ops.control_flow.ControlFlow.Break.injEq] at cf_post
      subst cf_post
      simp only [core.result.Result.Err.injEq] at residual_post
      subst residual_post e_post r1_post
      obtain ⟨hnl, hn1, hn2, he, hne⟩ := r_post
      exact ⟨hnl, hn1, hn2, he, by rw [← hi1]; exact hne⟩

/-- With the counts at least -1, `cellOf` is the RFC table's cell. -/
theorem cellOf_table (log : Nat) (counts : List Int) (hv : ∀ c ∈ counts, -1 ≤ c) (i : Nat)
    (hi : i < 2 ^ log) : cellOf log counts i = (spreadTable log counts).getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [table_length]; exact hi),
    Option.getD_some, table_getElem log counts i hi]
  simp only [cellOf, negs_eq_lows counts hv]

/-- `spread` against RFC 8878 section 4.1.1, for counts of at least -1 as the FSE table
description gives them: it returns `Ok` exactly when the counts fill the table, and then each of
the 2^log cells holds the symbol `spreadTable` puts there, so each symbol takes `weight` cells
(`spec.table_count`) and the symbols with a count of -1 take the top cells (`spec.table_low`);
otherwise it refuses with `COUNTS`. Each count's magnitude lands in `next`. -/
theorem spread_rfc {T : Type} {SLOTS : Std.Usize} (copy : core.marker.Copy T)
    (inst : core.convert.From T Std.U8) (f : Std.U8 → T) (hf : ∀ b, inst.from b = ok (f b))
    (log : Std.U8) (counts : Slice Std.I16) (symbols : Std.Array T SLOTS) (next : Slice Std.U16)
    (h4 : 4 ≤ log.val) (hS : SLOTS.val ≤ 512) (hL : 2 ^ log.val ≤ SLOTS.val)
    (hc : counts.val.length ≤ 256) (hn : counts.val.length ≤ next.val.length)
    (hv : ∀ c ∈ ints counts, -1 ≤ c) :
    spread copy inst log counts symbols next ⦃ r =>
      (r.1 = .Ok () ↔ Fills log.val (ints counts)) ∧ (r.1 ≠ .Ok () → r.1 = .Err COUNTS) ∧
      (r.1 = .Ok () → ∀ i < 2 ^ log.val, ∃ b : Std.U8,
        r.2.1.val[i]? = some (f b) ∧ b.val = (spreadTable log.val (ints counts)).getD i 0) ∧
      ∀ s < counts.val.length, (r.2.2.val.getD s 0#u16).val = ((ints counts).getD s 0).natAbs ⦄ :=
          by
  apply WP.spec_mono (spread_spec copy inst f hf log counts symbols next h4 hS hL hc hn)
  rintro ⟨r, symbols', next'⟩ ⟨hnl, hn1, hn2, hr⟩
  have hnext : ∀ s < counts.val.length, (next'.val.getD s 0#u16).val =
      ((ints counts).getD s 0).natAbs := fun s hs => hn1 s (by simpa using hs)
  simp only [Fills, ← negs_eq_lows _ hv]
  cases r with
  | Ok u =>
    obtain ⟨hsum, hcell, _⟩ := hr
    refine ⟨by simp [hsum], by simp, fun _ i hi => ?_, hnext⟩
    obtain ⟨b, hb1, hb2⟩ := hcell i hi
    exact ⟨b, hb1, by rw [hb2, cellOf_table _ _ hv i hi]⟩
  | Err e =>
    obtain ⟨he, hne⟩ := hr
    exact ⟨by simp [hne], fun _ => by rw [he], fun h => (by cases h), hnext⟩

end zstd_decoder
