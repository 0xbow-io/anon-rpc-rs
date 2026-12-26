/-
Inflate's Huffman tables (src/huffman.rs) against RFC 1951 section 3.2.2, in the terms of
`Inflate.Proofs.HuffmanRef`:

- `build_spec`: `Huffman::build` accepts exactly the lengths `Code.build` accepts and then builds a
  table that decodes that code (`Built`); `build_accepts` and `find_canonical` say which lengths
  those are and that the code is RFC 1951's canonical code;
- `complete_spec`, `fixed_literal_code_ok`, `fixed_distance_code_ok`: `Huffman::complete` builds
  the fixed codes of section 3.2.6, as `Spec.fixedLiterals` and `Spec.fixedDistances` are built;
- `pairs_build_spec`: `Pairs::build` fills the pair table of a literal/length table (`PairsOf`);
- the entry and pair accessors return the fields of `entryOf` and of `pairOf`'s three cases.
-/
import Inflate.Proofs.HuffmanRef
open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

section

/-! ## Bits read most significant first -/

theorem msbFirst_zero (h : Nat) : msbFirst 0 h = 0 := rfl

theorem msbFirst_succ (l h : Nat) : msbFirst (l + 1) h = 2 * msbFirst l h + (h >>> l) % 2 := by
  simp only [msbFirst, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem msbFirst_lt (l h : Nat) : msbFirst l h < 2 ^ l := by
  induction l with
  | zero => simp [msbFirst_zero]
  | succ l ih =>
    rw [msbFirst_succ, Nat.pow_succ]
    have := Nat.mod_lt (h >>> l) (show 2 > 0 by omega)
    omega

theorem msbFirst_append (l m h : Nat) :
    msbFirst (l + m) h = 2 ^ m * msbFirst l h + msbFirst m (h >>> l) := by
  induction m with
  | zero => simp [msbFirst_zero]
  | succ m ih =>
    rw [← Nat.add_assoc, msbFirst_succ, msbFirst_succ m, ih, Nat.shiftRight_add, Nat.pow_succ]
    ring

theorem msbFirst_div (l m h : Nat) : msbFirst (l + m) h / 2 ^ m = msbFirst l h := by
  rw [msbFirst_append, Nat.mul_add_div (Nat.two_pow_pos m), Nat.div_eq_of_lt (msbFirst_lt m _),
    Nat.add_zero]

theorem msbFirst_one (h : Nat) : msbFirst 1 h = h % 2 := by
  simp [msbFirst]

theorem msbFirst_cons (l y : Nat) : msbFirst (l + 1) y = 2 ^ l * (y % 2) + msbFirst l (y / 2) := by
  rw [Nat.add_comm, msbFirst_append, msbFirst_one, Nat.shiftRight_eq_div_pow, Nat.pow_one]

/-- Reading `l` bits most significant first twice gives the bits back. -/
theorem msbFirst_inv (l h : Nat) : msbFirst l (msbFirst l h) = h % 2 ^ l := by
  induction l generalizing h with
  | zero => simp [msbFirst_zero, Nat.mod_one]
  | succ l ih =>
    rw [msbFirst_cons, msbFirst_succ]
    have hb : (h >>> l) % 2 < 2 := Nat.mod_lt _ (by omega)
    have e1 : (2 * msbFirst l h + (h >>> l) % 2) % 2 = (h >>> l) % 2 := by omega
    have e2 : (2 * msbFirst l h + (h >>> l) % 2) / 2 = msbFirst l h := by omega
    rw [e1, e2, ih, Nat.mod_pow_succ, Nat.shiftRight_eq_div_pow]
    ring

theorem bit_mod (h m i : Nat) (hi : i < m) : ((h % 2 ^ m) >>> i) % 2 = (h >>> i) % 2 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have e : 2 ^ m = 2 ^ i * 2 ^ (m - i) := by rw [← Nat.pow_add]; congr 1; omega
  rw [e, Nat.mod_mul_right_div_self]
  obtain ⟨k, hk⟩ : ∃ k, m - i = k + 1 := ⟨m - i - 1, by omega⟩
  rw [hk, Nat.pow_succ, Nat.mod_mul_left_mod]

theorem msbFirst_mod (l m h : Nat) (hl : l ≤ m) : msbFirst l (h % 2 ^ m) = msbFirst l h := by
  induction l with
  | zero => rfl
  | succ l ih => rw [msbFirst_succ, msbFirst_succ, ih (by omega), bit_mod _ _ _ (by omega)]

/-- The first `len` bits of `p` read most significant first are the code `c` exactly when `p`'s
low `len` bits are `c` reversed. -/
theorem msbFirst_eq_iff (len p c : Nat) (hc : c < 2 ^ len) :
    msbFirst len p = c ↔ p % 2 ^ len = msbFirst len c := by
  constructor
  · intro h; rw [← h, msbFirst_inv]
  · intro h; rw [← msbFirst_mod len len p (Nat.le_refl _), h, msbFirst_inv, Nat.mod_eq_of_lt hc]

theorem reverseBits_eq (n : Nat) : reverseBits n = msbFirst 32 n := by
  have key : ∀ k ≤ 32, (List.range k).foldl (fun acc i => acc + n / 2 ^ i % 2 * 2 ^ (31 - i)) 0
      = msbFirst k n * 2 ^ (32 - k) := by
    intro k hk
    induction k with
    | zero => simp [msbFirst_zero]
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil,
        msbFirst_succ, Nat.shiftRight_eq_div_pow]
      rw [show 32 - k = (31 - k) + 1 by omega, Nat.pow_succ, show 32 - (k + 1) = 31 - k by omega]
      ring
  have := key 32 (Nat.le_refl _)
  simpa [reverseBits] using this

theorem reverse_shift (n b : Nat) (hb : b ≤ 32) : msbFirst 32 n >>> (32 - b) = msbFirst b n := by
  rw [Nat.shiftRight_eq_div_pow]
  have := msbFirst_div b (32 - b) n
  rwa [show b + (32 - b) = 32 by omega] at this

theorem or_bit (x y : Nat) : 2 * x ||| (y &&& 1) = 2 * x + y % 2 := by
  rw [Nat.and_one_is_mod, show 2 * x = x <<< 1 by rw [Nat.shiftLeft_eq]; ring]
  have h2 : y % 2 < 2 ^ 1 := by have := Nat.mod_lt y (show 2 > 0 by omega); simpa using this
  rw [← Nat.shiftLeft_add_eq_or_of_lt h2]

/-! ## `find` as the first length whose code matches -/

/-- One round of `find`'s fold. -/
def findStep (code : Code) (hold : Nat) (st : Nat × Nat × Nat × Option (Nat × Nat)) (i : Nat) :
    Nat × Nat × Nat × Option (Nat × Nat) :=
  match st with
  | (value, first, index, some r) => (value, first, index, some r)
  | (value, first, index, none) =>
    let value := value ||| (hold >>> i &&& 1)
    let count := code.counts[i + 1]!
    if value < first + count then
      (value, first, index, some (code.symbols[index + (value - first)]!, i + 1))
    else (value <<< 1, (first + count) <<< 1, index + count, none)

theorem find_eq (code : Code) (hold : Nat) :
    find code hold =
      ((List.range (max code.longest 1)).foldl (findStep code hold) (0, 0, 0, none)).2.2.2 := rfl

/-- The first code of length `n + 1`, as `find` keeps it. -/
def fi (code : Code) : Nat → Nat
  | 0 => 0
  | n + 1 => (fi code n + code.counts[n + 1]!) * 2

/-- How many symbols have codes shorter than `n + 1`. -/
def ii (code : Code) : Nat → Nat
  | 0 => 0
  | n + 1 => ii code n + code.counts[n + 1]!

/-- A code of length `n + 1` matches. -/
abbrev hit (code : Code) (hold n : Nat) : Prop :=
  msbFirst (n + 1) hold < fi code n + code.counts[n + 1]!

/-- The symbol of the code of length `n + 1` that `hold` starts with. -/
def symAt (code : Code) (hold n : Nat) : Nat :=
  code.symbols[ii code n + (msbFirst (n + 1) hold - fi code n)]!

/-- The first match among the first `n` lengths. -/
def fm (code : Code) (hold : Nat) : Nat → Option (Nat × Nat)
  | 0 => none
  | n + 1 => match fm code hold n with
    | some r => some r
    | none => if hit code hold n then some (symAt code hold n, n + 1) else none

theorem find_fold (code : Code) (hold n : Nat) :
    ((List.range n).foldl (findStep code hold) (0, 0, 0, none)).2.2.2 = fm code hold n ∧
    (fm code hold n = none →
      (List.range n).foldl (findStep code hold) (0, 0, 0, none) =
        (2 * msbFirst n hold, fi code n, ii code n, none)) := by
  induction n with
  | zero => simp [fm, fi, ii, msbFirst_zero]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨ih1, ih2⟩ := ih
    cases hf : fm code hold n with
    | some r =>
      generalize hst : List.foldl (findStep code hold) (0, 0, 0, none) (List.range n) = st at ih1 ⊢
      obtain ⟨a, b, c, d⟩ := st
      simp only at ih1
      rw [hf] at ih1
      subst ih1
      simp [findStep, fm, hf]
    | none =>
      rw [ih2 hf]
      simp only [findStep, or_bit, ← msbFirst_succ]
      by_cases hh : hit code hold n
      · simp only [hit] at hh
        simp [hh, fm, hf, symAt]
      · simp only [hit] at hh
        simp only [hh, ite_false, fm, hf, fi, ii, Nat.shiftLeft_eq]
        simp
        omega

theorem find_fm (code : Code) (hold : Nat) : find code hold = fm code hold (max code.longest 1) := by
  rw [find_eq]; exact (find_fold code hold _).1

theorem fm_none (code : Code) (hold n : Nat) : fm code hold n = none ↔ ∀ m < n, ¬ hit code hold m := by
  induction n with
  | zero => simp [fm]
  | succ n ih =>
    simp only [fm]
    cases hf : fm code hold n with
    | some r =>
      simp only [reduceCtorEq, false_iff]
      intro hall
      have := ih.mpr (fun m hm => hall m (by omega))
      rw [hf] at this; simp at this
    | none =>
      have h1 := ih.mp hf
      by_cases hh : hit code hold n
      · simp only [hh, ite_true, reduceCtorEq, false_iff]
        intro hall; exact hall n (by omega) hh
      · simp only [hh, ite_false, true_iff]
        intro m hm
        rcases Nat.lt_or_ge m n with h | h
        · exact h1 m h
        · have : m = n := by omega
          subst this; exact hh

theorem fm_some (code : Code) (hold n s len : Nat) :
    fm code hold n = some (s, len) ↔
      ∃ m, len = m + 1 ∧ m < n ∧ hit code hold m ∧ (∀ k < m, ¬ hit code hold k) ∧
        s = symAt code hold m := by
  induction n generalizing s len with
  | zero => simp [fm]
  | succ n ih =>
    simp only [fm]
    cases hf : fm code hold n with
    | some r =>
      obtain ⟨s', len'⟩ := r
      obtain ⟨m, hm1, hm2, hm3, hm4, hm5⟩ := (ih s' len').mp hf
      constructor
      · intro h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨m, hm1, by omega, hm3, hm4, hm5⟩
      · rintro ⟨m', h1, h2, h3, h4, h5⟩
        have : m = m' := by
          rcases Nat.lt_trichotomy m m' with h | h | h
          · exact absurd hm3 (h4 m h)
          · exact h
          · exact absurd h3 (hm4 m' h)
        subst this
        simp [h1, hm1, h5, hm5]
    | none =>
      have h1 := (fm_none code hold n).mp hf
      by_cases hh : hit code hold n
      · simp only [hh, ite_true, Option.some.injEq, Prod.mk.injEq]
        constructor
        · rintro ⟨rfl, rfl⟩
          exact ⟨n, rfl, by omega, hh, h1, rfl⟩
        · rintro ⟨m, h1', h2, h3, h4, h5⟩
          have : m = n := by
            rcases Nat.lt_or_ge m n with h | h
            · exact absurd h3 (h1 m h)
            · omega
          subst this
          exact ⟨h5.symm, h1'.symm⟩
      · simp only [hh, ite_false, reduceCtorEq, false_iff]
        rintro ⟨m, _, h2, h3, _, _⟩
        rcases Nat.lt_or_ge m n with h | h
        · exact h1 m h h3
        · have : m = n := by omega
          subst this; exact hh h3

/-- `find` reads only the bits of the code it finds: it finds the same code of at most `m` bits
in `hold` as in `hold`'s low `m` bits. -/
theorem hit_mod (code : Code) (hold m n : Nat) (hn : n < m) :
    hit code (hold % 2 ^ m) n ↔ hit code hold n := by
  simp only [hit, msbFirst_mod (n + 1) m hold (by omega)]

theorem symAt_mod (code : Code) (hold m n : Nat) (hn : n < m) :
    symAt code (hold % 2 ^ m) n = symAt code hold n := by
  simp only [symAt, msbFirst_mod (n + 1) m hold (by omega)]

theorem find_mod (code : Code) (hold m s len : Nat) (hl : len ≤ m) :
    find code (hold % 2 ^ m) = some (s, len) ↔ find code hold = some (s, len) := by
  rw [find_fm, find_fm, fm_some, fm_some]
  constructor
  · rintro ⟨k, h1, h2, h3, h4, h5⟩
    refine ⟨k, h1, h2, (hit_mod code hold m k (by omega)).mp h3,
      fun j hj => (hit_mod code hold m j (by omega)).not.mp (h4 j hj), ?_⟩
    rw [h5, symAt_mod code hold m k (by omega)]
  · rintro ⟨k, h1, h2, h3, h4, h5⟩
    refine ⟨k, h1, h2, (hit_mod code hold m k (by omega)).mpr h3,
      fun j hj => (hit_mod code hold m j (by omega)).not.mpr (h4 j hj), ?_⟩
    rw [h5, symAt_mod code hold m k (by omega)]

end

section

/-! ## The canonical code of a list of lengths -/

/-- How many symbols have length `l`. -/
def cnt (L : _root_.Array Nat) (l : Nat) : Nat := (L.toList.filter (· = l)).length

/-- `Code.build`'s counts. -/
def countsOf (L : _root_.Array Nat) : _root_.Array Nat :=
  _root_.Array.foldl (fun b a => b.modify a fun x => x + 1) (_root_.Array.replicate 16 0) L

/-- `Code.build`'s longest length. -/
def longestOf (L : _root_.Array Nat) : Nat :=
  List.foldl (fun top len => if len > 0 ∧ (countsOf L)[len]! > 0 then len else top) 0 (List.range 16)

/-- `Code.build`'s symbols. -/
def symbolsOf (L : _root_.Array Nat) : _root_.Array Nat :=
  List.foldl (fun acc len => acc ++
      (List.filter (fun s => decide (len > 0 ∧ (L[s]! == len) = true)) (List.range L.size)).toArray)
    #[] (List.range 16)

/-- `Code.build`'s code. -/
def codeOf (L : _root_.Array Nat) : Code :=
  { counts := countsOf L, symbols := symbolsOf L, longest := longestOf L }

/-- `Code.build`'s run of `left`: `some none` once it is negative. -/
def leftRun (cs : _root_.Array Nat) : List Nat → Int → Option (Option Code) × Int
  | [], left => (none, left)
  | len :: ls, left =>
    if (2 : Int) * left - ((cs[len]! : Nat) : Int) < 0 then (some none, (2 : Int) * left - ((cs[len]! : Nat) : Int))
    else leftRun cs ls ((2 : Int) * left - ((cs[len]! : Nat) : Int))

theorem forIn_leftRun (cs : _root_.Array Nat) (ls : List Nat) (left : Int) :
    (forIn (m := Id) ls ((none : Option (Option Code)), left)
      fun len (s : Option (Option Code) × Int) =>
        if (2 : Int) * s.2 - ((cs[len]! : Nat) : Int) < 0 then pure (ForInStep.done (some none, (2 : Int) * s.2 - ((cs[len]! : Nat) : Int)))
        else pure (ForInStep.yield (none, (2 : Int) * s.2 - ((cs[len]! : Nat) : Int)))) = leftRun cs ls left := by
  induction ls generalizing left with
  | nil => rfl
  | cons len ls ih =>
    rw [List.forIn_cons]
    by_cases hn : (2 : Int) * left - ((cs[len]! : Nat) : Int) < 0
    · simp [hn, leftRun]; rfl
    · simp only [hn, leftRun, ite_false, pure_bind]
      exact ih _

/-- The final `left`. -/
def leftFold (cs : _root_.Array Nat) (ls : List Nat) (left : Int) : Int :=
  ls.foldl (fun l len => (2 : Int) * l - ((cs[len]! : Nat) : Int)) left

theorem leftFold_neg (cs : _root_.Array Nat) (ls : List Nat) (left : Int) (h : left < 0) :
    leftFold cs ls left < 0 := by
  induction ls generalizing left with
  | nil => exact h
  | cons len ls ih =>
    simp only [leftFold, List.foldl_cons] at *
    apply ih
    have : (0 : Int) ≤ ((cs[len]! : Nat) : Int) := Int.natCast_nonneg _
    omega

theorem leftRun_spec (cs : _root_.Array Nat) (ls : List Nat) (left : Int) (h : 0 ≤ left) :
    ((leftRun cs ls left).1 = none ↔ 0 ≤ leftFold cs ls left) ∧
    ((leftRun cs ls left).1 = none → (leftRun cs ls left).2 = leftFold cs ls left) := by
  induction ls generalizing left with
  | nil => simp [leftRun, leftFold, h]
  | cons len ls ih =>
    simp only [leftRun]
    split
    · rename_i hn
      have := leftFold_neg cs ls _ hn
      simp only [leftFold, List.foldl_cons] at this ⊢
      constructor
      · simp only [reduceCtorEq, false_iff]; omega
      · simp
    · rename_i hn
      have := ih ((2 : Int) * left - ((cs[len]! : Nat) : Int)) (by omega)
      simpa only [leftFold, List.foldl_cons] using this

theorem leftRun_fst (cs : _root_.Array Nat) (ls : List Nat) (left : Int) :
    (leftRun cs ls left).1 = none ∨ (leftRun cs ls left).1 = some none := by
  induction ls generalizing left with
  | nil => simp [leftRun]
  | cons len ls ih =>
    simp only [leftRun]
    split
    · simp
    · exact ih _

/-- `Code.build` without its loops: the code stands when it is empty, or when `left` never goes
negative and ends at zero, or the code is the one one-bit code where allowed. -/
theorem build_eq (L : _root_.Array Nat) (ob : Bool) :
    Code.build L ob =
      if longestOf L = 0 then some (codeOf L)
      else if leftFold (countsOf L) (List.range' 1 15) 1 < 0 then none
      else if leftFold (countsOf L) (List.range' 1 15) 1 > 0 ∧ ¬ (ob = true ∧ longestOf L = 1)
        then none
      else some (codeOf L) := by
  unfold Code.build
  simp only [_root_.Array.forIn_pure_yield_eq_foldl, Std.Legacy.Range.forIn_eq_forIn_range', Id.run,
    pure_bind]
  rw [show (_root_.Array.foldl (fun b a => b.modify a fun x => x + 1) (_root_.Array.replicate 16 0) L)
    = countsOf L from rfl]
  rw [show List.foldl (fun top len => if len > 0 ∧ (countsOf L)[len]! > 0 then len else top) 0
    (List.range 16) = longestOf L from rfl]
  rw [show List.foldl (fun acc len => acc ++
      (List.filter (fun s => decide (len > 0 ∧ (L[s]! == len) = true)) (List.range L.size)).toArray)
    #[] (List.range 16) = symbolsOf L from rfl]
  rw [show ({ counts := countsOf L, symbols := symbolsOf L, longest := longestOf L } : Code)
    = codeOf L from rfl]
  rw [show ([1:16] : Std.Legacy.Range).size = 15 from rfl, forIn_leftRun]
  have hs := leftRun_spec (countsOf L) (List.range' 1 15) 1 (by omega)
  have hf := leftRun_fst (countsOf L) (List.range' 1 15) 1
  generalize hr : leftRun (countsOf L) (List.range' 1 15) 1 = r at hs hf
  obtain ⟨r1, r2⟩ := r
  simp only at hs hf
  by_cases h0 : longestOf L = 0
  · simp only [h0, beq_self_eq_true, ite_true]; rfl
  · simp only [h0, beq_iff_eq, ite_false]
    rcases hf with hf | hf
    · subst hf
      have hge := hs.1.mp rfl
      have h2 := hs.2 rfl
      subst h2
      have hn : ¬ leftFold (countsOf L) (List.range' 1 15) 1 < 0 := by omega
      simp only [hn, ite_false]
      by_cases hpos : leftFold (countsOf L) (List.range' 1 15) 1 > 0
      · by_cases hob : ob = true ∧ longestOf L = 1
        · simp only [hpos, hob, true_and, not_true, and_false, ite_false]
          show (if _ then _ else _) = _
          simp [hpos, hob]; rfl
        · simp only [hpos, hob, not_false_eq_true, and_self, ite_true]
          show (if _ then _ else _) = _
          simp only [gt_iff_lt] at hpos
          simp only [not_and] at hob
          have : (ob = false ∨ ¬longestOf L = 1) := by
            cases ob <;> simp_all
          simp [hpos]; rfl
      · show (if _ then _ else _) = _
        simp only [gt_iff_lt] at hpos
        simp [hpos]; rfl
    · subst hf
      have hx : leftFold (countsOf L) (List.range' 1 15) 1 < 0 := by
        have := hs.1; simp at this; omega
      simp only [hx, ite_true]
      rfl

end

section

/-! ## Counts, Kraft sums and first codes -/

theorem countsOf_size (L : _root_.Array Nat) : (countsOf L).size = 16 := by
  unfold countsOf
  rw [← _root_.Array.foldl_toList]
  generalize L.toList = xs
  have : ∀ (acc : _root_.Array Nat), acc.size = 16 →
      (xs.foldl (fun b a => b.modify a fun x => x + 1) acc).size = 16 := by
    induction xs with
    | nil => intro acc h; exact h
    | cons x xs ih => intro acc h; exact ih _ (by simp [h])
  exact this _ (by simp)

theorem countsOf_get (L : _root_.Array Nat) (l : Nat) (hl : l < 16) : (countsOf L)[l]! = cnt L l := by
  unfold countsOf cnt
  rw [← _root_.Array.foldl_toList]
  generalize L.toList = xs
  have : ∀ (acc : _root_.Array Nat), acc.size = 16 →
      (xs.foldl (fun b a => b.modify a fun x => x + 1) acc)[l]! = acc[l]! + (xs.filter (· = l)).length := by
    induction xs with
    | nil => intro acc _; simp
    | cons x xs ih =>
      intro acc h
      rw [List.foldl_cons, ih _ (by simp [h])]
      have hl' : l < acc.size := by omega
      rw [getElem!_pos (acc.modify x _) l (by simp; omega), getElem!_pos acc l hl',
        _root_.Array.getElem_modify]
      simp only [List.filter_cons]
      by_cases hx : x = l
      · subst hx; simp; omega
      · simp [hx]
  rw [this _ (by simp)]
  simp [getElem!_pos (_root_.Array.replicate 16 0) l (by simp; omega)]

theorem cnt_eq_zero (L : _root_.Array Nat) (h15 : ∀ x ∈ L.toList, x ≤ 15) (l : Nat) (hl : 15 < l) :
    cnt L l = 0 := by
  unfold cnt
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro x hx
  have := h15 x hx
  simp; omega

/-- With lengths of at most 15, `Code.build`'s counts are the lengths' counts at every length. -/
theorem countsOf_get' (L : _root_.Array Nat) (h15 : ∀ x ∈ L.toList, x ≤ 15) (l : Nat) :
    (countsOf L)[l]! = cnt L l := by
  rcases Nat.lt_or_ge l 16 with h | h
  · exact countsOf_get L l h
  · rw [getElem!_neg _ _ (by rw [countsOf_size]; omega), cnt_eq_zero L h15 l (by omega)]; rfl

theorem blCount_eq (L : _root_.Array Nat) (l : Nat) (hl : 0 < l) : blCount L l = cnt L l := by
  simp [blCount, cnt, Nat.pos_iff_ne_zero.mp hl]

theorem blCount_zero (L : _root_.Array Nat) : blCount L 0 = 0 := by simp [blCount]

/-- The Kraft sum of the lengths up to `n`, in units of `2^-n`. -/
def K (L : _root_.Array Nat) (n : Nat) : Nat :=
  (L.toList.map fun len => if len = 0 ∨ n < len then 0 else 2 ^ (n - len)).sum

theorem K_zero (L : _root_.Array Nat) : K L 0 = 0 := by
  unfold K
  generalize L.toList = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    by_cases h : x = 0 <;> simp [h] <;> omega

theorem K_succ (L : _root_.Array Nat) (n : Nat) : K L (n + 1) = 2 * K L n + blCount L (n + 1) := by
  rw [blCount_eq L (n + 1) (by omega)]
  unfold K cnt
  generalize L.toList = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.filter_cons]
    have hx : (if x = 0 ∨ n + 1 < x then 0 else 2 ^ (n + 1 - x)) =
        2 * (if x = 0 ∨ n < x then 0 else 2 ^ (n - x)) + (if x = n + 1 then 1 else 0) := by
      by_cases h0 : x = 0
      · simp [h0]
      · by_cases h1 : x = n + 1
        · subst h1; simp
        · by_cases h2 : n < x
          · simp [h0, h2, h1, show n + 1 < x by omega]
          · simp only [h0, h2, h1, false_or, ite_false, show ¬ n + 1 < x by omega, Nat.add_zero]
            rw [show n + 1 - x = (n - x) + 1 by omega, Nat.pow_succ]; ring
    rw [hx]
    by_cases h1 : x = n + 1
    · simp only [h1, ite_true, decide_true, List.length_cons]; ring
    · simp only [h1, ite_false, decide_false, Nat.add_zero]
      simp only [Bool.false_eq_true, ite_false]; ring

theorem nextCode_zero (L : _root_.Array Nat) : nextCode L 0 = 0 := rfl

theorem nextCode_succ (L : _root_.Array Nat) (n : Nat) :
    nextCode L (n + 1) = 2 * (nextCode L n + blCount L n) := by
  simp only [nextCode, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
    Nat.shiftLeft_eq]
  ring

theorem nextCode_K (L : _root_.Array Nat) (n : Nat) : nextCode L n + blCount L n = K L n := by
  induction n with
  | zero => rw [nextCode_zero, blCount_zero, K_zero]
  | succ n ih => rw [nextCode_succ, ih, K_succ]

theorem nextCode_succ_K (L : _root_.Array Nat) (n : Nat) : nextCode L (n + 1) = 2 * K L n := by
  rw [nextCode_succ, nextCode_K]

theorem K_mono (L : _root_.Array Nat) (a j : Nat) : 2 ^ j * K L a ≤ K L (a + j) := by
  induction j with
  | zero => simp
  | succ j ih => rw [← Nat.add_assoc, K_succ, Nat.pow_succ]; nlinarith

theorem K_le (L : _root_.Array Nat) (a b : Nat) (h : a ≤ b) (hb : K L b ≤ 2 ^ b) : K L a ≤ 2 ^ a := by
  have := K_mono L a (b - a)
  rw [show a + (b - a) = b by omega] at this
  have e : 2 ^ b = 2 ^ (b - a) * 2 ^ a := by rw [← Nat.pow_add]; congr 1; omega
  rw [e] at hb
  have hp : 0 < 2 ^ (b - a) := Nat.two_pow_pos _
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans this hb) hp

theorem kraft_K (L : _root_.Array Nat) (h15 : ∀ x ∈ L.toList, x ≤ 15) : kraft L = K L 15 := by
  unfold kraft K
  congr 1
  apply List.map_congr_left
  intro x hx
  have := h15 x hx
  by_cases h0 : x = 0 <;> simp [h0, show ¬ 15 < x by omega]

/-- `left` after the lengths up to `n` is `2^n` less the Kraft sum. -/
theorem leftFold_K (L : _root_.Array Nat) (n : Nat) (hn : n ≤ 15) :
    leftFold (countsOf L) (List.range' 1 n) 1 = 2 ^ n - (K L n : Int) := by
  induction n with
  | zero => simp [leftFold, K_zero]
  | succ n ih =>
    have ih' := ih (by omega)
    simp only [leftFold] at ih' ⊢
    rw [List.range'_1_concat, List.foldl_append, ih']
    simp only [List.foldl_cons, List.foldl_nil]
    rw [countsOf_get L (1 + n) (by omega), K_succ, ← blCount_eq L (1 + n) (by omega),
      Nat.add_comm 1 n]
    push_cast
    ring

/-! ## The longest length -/

theorem longest_fold (c : _root_.Array Nat) (n : Nat) :
    let T := (List.range n).foldl (fun top len => if len > 0 ∧ c[len]! > 0 then len else top) 0
    (T = 0 ∧ ∀ l, 0 < l → l < n → c[l]! = 0) ∨
      (0 < T ∧ T < n ∧ 0 < c[T]! ∧ ∀ l, T < l → l < n → c[l]! = 0) := by
  induction n with
  | zero => left; simp
  | succ n ih =>
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases h : n > 0 ∧ c[n]! > 0
    · rw [if_pos h]
      right
      exact ⟨h.1, by omega, h.2, fun l h1 h2 => by omega⟩
    · rw [if_neg h]
      have hn : n = 0 ∨ c[n]! = 0 := by omega
      rcases ih with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
      · left
        refine ⟨h1, fun l hl1 hl2 => ?_⟩
        rcases Nat.lt_or_ge l n with h' | h'
        · exact h2 l hl1 h'
        · have : l = n := by omega
          subst this; omega
      · right
        refine ⟨h1, by omega, h3, fun l hl1 hl2 => ?_⟩
        rcases Nat.lt_or_ge l n with h' | h'
        · exact h4 l hl1 h'
        · have : l = n := by omega
          subst this; omega

/-- What the longest length is, for lengths of at most 15. -/
theorem longestOf_spec (L : _root_.Array Nat) (h15 : ∀ x ∈ L.toList, x ≤ 15) :
    longestOf L ≤ 15 ∧ (∀ l, longestOf L < l → 0 < l → cnt L l = 0) ∧
      (0 < longestOf L → 0 < cnt L (longestOf L)) := by
  have := longest_fold (countsOf L) 16
  simp only at this
  rw [show List.foldl (fun top len => if len > 0 ∧ (countsOf L)[len]! > 0 then len else top) 0
    (List.range 16) = longestOf L from rfl] at this
  rcases this with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
  · refine ⟨by omega, fun l hl hl0 => ?_, fun h => by omega⟩
    rcases Nat.lt_or_ge l 16 with h | h
    · rw [← countsOf_get L l h]; exact h2 l hl0 h
    · exact cnt_eq_zero L h15 l (by omega)
  · refine ⟨by omega, fun l hl hl0 => ?_, fun _ => ?_⟩
    · rcases Nat.lt_or_ge l 16 with h | h
      · rw [← countsOf_get L l h]; exact h4 l hl h
      · exact cnt_eq_zero L h15 l (by omega)
    · rw [← countsOf_get L _ h2]; exact h3

theorem cnt_pos_le_longest (L : _root_.Array Nat) (h15 : ∀ x ∈ L.toList, x ≤ 15) (l : Nat)
    (hl : 0 < l) (hc : 0 < cnt L l) : l ≤ longestOf L := by
  have := (longestOf_spec L h15).2.1 l
  by_contra h
  have := this (by omega) hl
  omega

theorem K_top (L : _root_.Array Nat) (h15 : ∀ x ∈ L.toList, x ≤ 15) (j : Nat) :
    K L (longestOf L + j) = 2 ^ j * K L (longestOf L) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, K_succ, ih, blCount_eq L _ (by omega),
      (longestOf_spec L h15).2.1 _ (by omega) (by omega), Nat.pow_succ]
    ring

/-! ## Filters of `range` -/

theorem filter_range_succ (p : Nat → Bool) (n : Nat) :
    (List.range (n + 1)).filter p = (List.range n).filter p ++ (if p n then [n] else []) := by
  rw [List.range_succ, List.filter_append]
  simp [List.filter_cons]

theorem filter_range_mono (p : Nat → Bool) (a b : Nat) (h : a ≤ b) :
    ((List.range a).filter p).length ≤ ((List.range b).filter p).length := by
  induction b with
  | zero => have : a = 0 := by omega
            subst this; exact Nat.le_refl _
  | succ b ih =>
    rcases Nat.lt_or_ge a (b + 1) with h' | h'
    · rw [filter_range_succ]; simp only [List.length_append]
      have := ih (by omega); omega
    · have : a = b + 1 := by omega
      subst this; exact Nat.le_refl _

theorem filter_range_lt (p : Nat → Bool) (s n : Nat) (hs : s < n) (hp : p s = true) :
    ((List.range s).filter p).length < ((List.range n).filter p).length := by
  have := filter_range_mono p (s + 1) n (by omega)
  rw [filter_range_succ] at this
  simp [hp] at this
  omega

theorem filter_range_get (p : Nat → Bool) (n s : Nat) (hs : s < n) (hp : p s = true) :
    ((List.range n).filter p)[((List.range s).filter p).length]? = some s := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [filter_range_succ]
    rcases Nat.lt_or_ge s n with h | h
    · rw [List.getElem?_append_left (filter_range_lt p s n h hp), ih h]
    · have : s = n := by omega
      subst this
      rw [List.getElem?_append_right (Nat.le_refl _)]
      simp [hp]

theorem filter_range_mem (p : Nat → Bool) (n r s : Nat)
    (hr : ((List.range n).filter p)[r]? = some s) :
    s < n ∧ p s = true ∧ ((List.range s).filter p).length = r := by
  induction n with
  | zero => simp at hr
  | succ n ih =>
    rw [filter_range_succ] at hr
    rcases Nat.lt_or_ge r ((List.range n).filter p).length with h | h
    · rw [List.getElem?_append_left h] at hr
      have := ih hr
      exact ⟨by omega, this.2⟩
    · rw [List.getElem?_append_right h] at hr
      by_cases hpn : p n = true
      · simp only [hpn, ite_true] at hr
        have hr0 : r - ((List.range n).filter p).length = 0 := by
          by_contra hne
          rw [List.getElem?_eq_none (by simp; omega)] at hr
          simp at hr
        rw [hr0] at hr
        simp at hr
        subst hr
        exact ⟨by omega, hpn, by omega⟩
      · simp [hpn] at hr

theorem filter_range_take (L : _root_.Array Nat) (l n : Nat) (hn : n ≤ L.size) :
    ((List.range n).filter (fun t => decide (L[t]! = l))).length =
      ((L.toList.take n).filter (· = l)).length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [filter_range_succ, List.take_add_one, List.filter_append, List.length_append,
      List.length_append, ih (by omega)]
    have h1 : L.toList[n]? = some L[n]! := by
      rw [getElem!_pos L n (by omega)]; simp
    rw [h1]
    by_cases h : L[n]! = l <;> simp [h]

/-! ## The symbols in code order -/

/-- The symbols of length `l`, in order. -/
def S (L : _root_.Array Nat) (l : Nat) : List Nat := (List.range L.size).filter (fun s => decide (L[s]! = l))

/-- How many symbols have codes shorter than `l`. -/
def idx (L : _root_.Array Nat) (l : Nat) : Nat := ((List.range l).map (blCount L)).sum

theorem idx_succ (L : _root_.Array Nat) (l : Nat) : idx L (l + 1) = idx L l + blCount L l := by
  simp [idx, List.range_succ]

theorem idx_mono (L : _root_.Array Nat) (a b : Nat) (h : a ≤ b) : idx L a ≤ idx L b := by
  induction b with
  | zero => have : a = 0 := by omega
            subst this; exact Nat.le_refl _
  | succ b ih =>
    rcases Nat.lt_or_ge a (b + 1) with h' | h'
    · rw [idx_succ]; have := ih (by omega); omega
    · have : a = b + 1 := by omega
      subst this; exact Nat.le_refl _

theorem S_length (L : _root_.Array Nat) (l : Nat) : (S L l).length = cnt L l := by
  unfold S cnt
  rw [filter_range_take L l L.size (Nat.le_refl _), List.take_of_length_le (by simp)]

/-- The rank of `s` among the symbols of its length. -/
theorem rank_eq (L : _root_.Array Nat) (s : Nat) (hs : s ≤ L.size) :
    ((L.toList.take s).filter (· = L[s]!)).length =
      ((List.range s).filter (fun t => decide (L[t]! = L[s]!))).length :=
  (filter_range_take L _ s hs).symm

theorem symbols_prefix (L : _root_.Array Nat) (n : Nat) :
    let P := List.foldl (fun acc len => acc ++
      (List.filter (fun s => decide (len > 0 ∧ (L[s]! == len) = true)) (List.range L.size)).toArray)
      #[] (List.range n)
    P.size = idx L n ∧ ∀ l r, 0 < l → l < n → r < cnt L l → P[idx L l + r]? = (S L l)[r]? := by
  induction n with
  | zero => simp [idx]
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize List.foldl (fun acc len => acc ++
      (List.filter (fun s => decide (len > 0 ∧ (L[s]! == len) = true)) (List.range L.size)).toArray)
      #[] (List.range n) = P at ih1 ih2 ⊢
    have hchunk : (List.filter (fun s => decide (n > 0 ∧ (L[s]! == n) = true)) (List.range L.size)) =
        if n = 0 then [] else S L n := by
      by_cases h0 : n = 0
      · subst h0; simp
      · simp only [h0, ite_false, S]
        congr 1; funext s
        simp [Nat.pos_iff_ne_zero.mpr h0]
    rw [hchunk]
    constructor
    · rw [_root_.Array.size_append, ih1, idx_succ]
      by_cases h0 : n = 0
      · subst h0; simp [blCount_zero]
      · simp [h0, S_length, blCount_eq L n (by omega)]
    · intro l r hl0 hl hr
      rcases Nat.lt_or_ge l n with h | h
      · have hlt : idx L l + r < P.size := by
          rw [ih1]
          have : idx L (l + 1) ≤ idx L n := idx_mono L _ _ (by omega)
          rw [idx_succ, blCount_eq L l hl0] at this; omega
        rw [_root_.Array.getElem?_append_left hlt, ih2 l r hl0 h hr]
      · have : l = n := by omega
        subst this
        have h0 : l ≠ 0 := by omega
        simp only [h0, ite_false]
        rw [_root_.Array.getElem?_append_right (by omega)]
        simp [ih1]

/-- Position `idx l + r` of the symbols is the symbol of rank `r` among those of length `l`. -/
theorem symbolsOf_get (L : _root_.Array Nat) (l r : Nat) (hl0 : 0 < l) (hl : l ≤ 15)
    (hr : r < cnt L l) : (symbolsOf L)[idx L l + r]? = (S L l)[r]? :=
  (symbols_prefix L 16).2 l r hl0 (by omega) hr

theorem symbolsOf_size (L : _root_.Array Nat) : (symbolsOf L).size = idx L 16 :=
  (symbols_prefix L 16).1

end

section

theorem get!_of_get? {α : Type _} [Inhabited α] (a : _root_.Array α) (i : Nat) (x : α)
    (h : a[i]? = some x) : a[i]! = x := by
  rw [getElem!_def, h]

theorem list_get!_of_get? {α : Type _} [Inhabited α] (a : List α) (i : Nat) (x : α)
    (h : a[i]? = some x) : a[i]! = x := by
  rw [getElem!_def, h]

/-! ## `find` on the code of a list of lengths -/

section Lengths
variable (L : _root_.Array Nat) (h15 : ∀ x ∈ L.toList, x ≤ 15)
include h15

theorem counts_codeOf (n : Nat) : (codeOf L).counts[n]! = cnt L n := countsOf_get' L h15 n

theorem fi_codeOf (n : Nat) : fi (codeOf L) n = nextCode L (n + 1) := by
  induction n with
  | zero => rw [fi, nextCode_succ_K, K_zero]
  | succ n ih =>
    rw [fi, ih, counts_codeOf L h15, ← blCount_eq L (n + 1) (by omega), nextCode_succ L (n + 1)]
    ring

theorem ii_codeOf (n : Nat) : ii (codeOf L) n = idx L (n + 1) := by
  induction n with
  | zero => simp [ii, idx, blCount_zero]
  | succ n ih =>
    rw [ii, ih, counts_codeOf L h15, ← blCount_eq L (n + 1) (by omega), idx_succ L (n + 1)]

theorem hit_codeOf (hold n : Nat) : hit (codeOf L) hold n ↔ msbFirst (n + 1) hold < K L (n + 1) := by
  simp only [hit, fi_codeOf L h15, counts_codeOf L h15, ← blCount_eq L (n + 1) (by omega),
    nextCode_K]

omit h15 in
theorem longest_codeOf : (codeOf L).longest = longestOf L := rfl

/-- Before the first match, the bits read are at least the first code of their length. -/
theorem ge_first (hold m : Nat) (h : ∀ k < m, ¬ hit (codeOf L) hold k) :
    nextCode L (m + 1) ≤ msbFirst (m + 1) hold := by
  induction m with
  | zero => rw [nextCode_succ_K, K_zero]; exact Nat.zero_le _
  | succ m ih =>
    have h1 := ih (fun k hk => h k (by omega))
    have h2 := h m (by omega)
    rw [hit_codeOf L h15] at h2
    rw [nextCode_succ_K, msbFirst_succ (m + 1)]
    omega

/-- The rank of `s` among the symbols of its length. -/
abbrev rk (s : Nat) : Nat := ((List.range s).filter (fun t => decide (L[t]! = L[s]!))).length

omit h15 in
theorem canonical_eq (s : Nat) (hs : s < L.size) : canonical L s = nextCode L L[s]! + rk L s := by
  unfold canonical
  rw [rank_eq L s (by omega)]

omit h15 in
theorem rk_lt (s : Nat) (hs : s < L.size) : rk L s < cnt L L[s]! := by
  rw [← S_length]
  exact filter_range_lt _ s L.size hs (by simp)

theorem le15 (s : Nat) (hs : s < L.size) : L[s]! ≤ 15 :=
  h15 _ (by rw [getElem!_pos L s hs]; simp)

omit h15 in
/-- A symbol's code is below its length's Kraft sum. -/
theorem canonical_lt (s : Nat) (hs : s < L.size) (h0 : 0 < L[s]!) : canonical L s < K L L[s]! := by
  rw [canonical_eq L s hs, ← nextCode_K, blCount_eq L _ h0]
  have := rk_lt L s hs
  omega

/-- Codes are prefix-free: the bits of a code of length `len` match no shorter code. -/
theorem no_hit_below (hold c len m : Nat) (hc : nextCode L len ≤ c) (hm : m + 1 < len)
    (hv : msbFirst (m + 1) hold = c / 2 ^ (len - (m + 1))) : ¬ hit (codeOf L) hold m := by
  rw [hit_codeOf L h15, hv, Nat.not_lt, Nat.le_div_iff_mul_le (Nat.two_pow_pos _)]
  have e1 : nextCode L len = 2 * K L (len - 1) := by
    have := nextCode_succ_K L (len - 1); rwa [show len - 1 + 1 = len by omega] at this
  have e2 := K_mono L (m + 1) (len - 1 - (m + 1))
  rw [show m + 1 + (len - 1 - (m + 1)) = len - 1 by omega] at e2
  have e3 : 2 ^ (len - (m + 1)) = 2 * 2 ^ (len - 1 - (m + 1)) := by
    rw [← Nat.pow_succ']; congr 1; omega
  rw [e3]
  nlinarith

omit h15 in
/-- The symbol at position `idx l + r` is the symbol of rank `r` among those of length `l`. -/
theorem symbols_rank (l r : Nat) (hl0 : 0 < l) (hl : l ≤ 15) (hr : r < cnt L l) :
    ∃ t, (symbolsOf L)[idx L l + r]! = t ∧ t < L.size ∧ L[t]! = l ∧ rk L t = r := by
  have h1 := symbolsOf_get L l r hl0 hl hr
  have hr' : r < (S L l).length := by rw [S_length]; exact hr
  obtain ⟨t, ht⟩ : ∃ t, (S L l)[r]? = some t := ⟨(S L l)[r], List.getElem?_eq_getElem hr'⟩
  have := filter_range_mem _ _ r t ht
  simp only [decide_eq_true_eq] at this
  refine ⟨t, get!_of_get? _ _ _ (h1.trans ht), this.1, this.2.1, ?_⟩
  simp only [rk, this.2.1]; exact this.2.2

omit h15 in
theorem symbols_of_rank (s : Nat) (hs : s < L.size) (h0 : 0 < L[s]!) (hl : L[s]! ≤ 15) :
    (symbolsOf L)[idx L L[s]! + rk L s]! = s := by
  have h1 := symbolsOf_get L L[s]! (rk L s) h0 hl (rk_lt L s hs)
  have h2 := filter_range_get (fun t => decide (L[t]! = L[s]!)) L.size s hs (by simp)
  exact get!_of_get? _ _ _ (h1.trans h2)

/-- RFC 1951 section 3.2.2's codes are what `find` finds. -/
theorem find_canonical_codeOf (hold s len : Nat) (hK : K L 15 ≤ 2 ^ 15) :
    find (codeOf L) hold = some (s, len) ↔
      s < L.size ∧ L[s]! = len ∧ 0 < len ∧ msbFirst len hold = canonical L s := by
  have hlong := longestOf_spec L h15
  rw [find_fm, fm_some, longest_codeOf]
  constructor
  · rintro ⟨m, rfl, hm, hh, hbelow, rfl⟩
    have hm15 : m + 1 ≤ 15 := by omega
    have hge := ge_first L h15 hold m hbelow
    have hh' := (hit_codeOf L h15 hold m).mp hh
    rw [← nextCode_K, blCount_eq L _ (by omega)] at hh'
    obtain ⟨t, ht1, ht2, ht3, ht4⟩ := symbols_rank L (m + 1)
      (msbFirst (m + 1) hold - nextCode L (m + 1)) (by omega) hm15 (by omega)
    have hsym : symAt (codeOf L) hold m = t := by
      rw [symAt, ii_codeOf L h15, fi_codeOf L h15]; exact ht1
    rw [hsym]
    refine ⟨ht2, ht3, by omega, ?_⟩
    rw [canonical_eq L t ht2, ht3, ht4]
    omega
  · rintro ⟨hs, rfl, h0, hv⟩
    have hle := cnt_pos_le_longest L h15 L[s]! h0
      (by have := rk_lt L s hs; omega)
    refine ⟨L[s]! - 1, by omega, by omega, ?_, ?_, ?_⟩
    · rw [hit_codeOf L h15, show L[s]! - 1 + 1 = L[s]! by omega, hv]
      exact canonical_lt L s hs h0
    · intro k hk
      apply no_hit_below L h15 hold (canonical L s) L[s]! k
        (by rw [canonical_eq L s hs]; omega) (by omega)
      rw [← hv, ← msbFirst_div (k + 1) (L[s]! - (k + 1)) hold,
        show k + 1 + (L[s]! - (k + 1)) = L[s]! by omega]
    · rw [symAt, ii_codeOf L h15, fi_codeOf L h15, show L[s]! - 1 + 1 = L[s]! by omega, hv,
        canonical_eq L s hs, Nat.add_sub_cancel_left]
      exact (symbols_of_rank L s hs h0 (le15 L h15 s hs)).symm

theorem K_of_longest_zero (h0 : longestOf L = 0) (n : Nat) : K L n = 0 := by
  induction n with
  | zero => exact K_zero L
  | succ n ih =>
    rw [K_succ, ih, blCount_eq L _ (by omega), (longestOf_spec L h15).2.1 _ (by omega) (by omega)]

theorem longest_zero_iff : longestOf L = 0 ↔ ∀ x ∈ L.toList, x = 0 := by
  have hl := longestOf_spec L h15
  constructor
  · intro h x hx
    by_contra hne
    have hc : 0 < cnt L x := by
      unfold cnt; apply List.length_pos_of_mem (a := x); exact List.mem_filter.mpr ⟨hx, by simp⟩
    have := cnt_pos_le_longest L h15 x (by omega) hc
    omega
  · intro h
    by_contra hne
    have := hl.2.2 (by omega)
    unfold cnt at this
    obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos this
    rw [List.mem_filter] at hx
    have := h x hx.1
    simp only [decide_eq_true_eq] at hx
    omega

/-- What `Code.build` returns, for lengths of at most 15. -/
theorem build_codeOf (ob : Bool) :
    Code.build L ob =
      if longestOf L = 0 ∨ (K L 15 ≤ 2 ^ 15 ∧ (K L 15 = 2 ^ 15 ∨ (ob = true ∧ longestOf L = 1)))
      then some (codeOf L) else none := by
  rw [build_eq, leftFold_K L 15 (by omega)]
  by_cases h0 : longestOf L = 0
  · simp [h0]
  · simp only [h0, ite_false, false_or]
    have hK : (2 : Int) ^ 15 = ((2 ^ 15 : Nat) : Int) := by norm_num
    by_cases h1 : (2 : Int) ^ 15 - (K L 15 : Int) < 0
    · have h1' : 32768 < K L 15 := by omega
      simp [h1', show ¬ K L 15 ≤ 32768 by omega]
    · have h1' : K L 15 ≤ 2 ^ 15 := by omega
      simp only [h1, ite_false, h1', true_and]
      by_cases h2 : K L 15 = 2 ^ 15
      · have : ¬ (2 : Int) ^ 15 - (K L 15 : Int) > 0 := by omega
        simp [h2, this]
      · have : (2 : Int) ^ 15 - (K L 15 : Int) > 0 := by omega
        simp only [this, true_and, h2, false_or]
        by_cases h3 : ob = true ∧ longestOf L = 1 <;> simp [h3]

/-- An accepted code's Kraft sum is at most `2^15`. -/
theorem build_K (ob : Bool) (code : Code) (h : Code.build L ob = some code) :
    code = codeOf L ∧ K L 15 ≤ 2 ^ 15 := by
  rw [build_codeOf L h15] at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq] at h
    refine ⟨h.symm, ?_⟩
    rcases hc with hc | hc
    · rw [K_of_longest_zero L h15 hc]; omega
    · exact hc.1
  · simp at h

/-- A complete code matches every string of bits. -/
theorem find_complete (hK : K L 15 = 2 ^ 15) (hold : Nat) :
    ∃ s len, find (codeOf L) hold = some (s, len) := by
  have hl := longestOf_spec L h15
  have hpos : longestOf L ≠ 0 := by
    intro h; rw [K_of_longest_zero L h15 h] at hK; omega
  cases hf : find (codeOf L) hold with
  | some r => exact ⟨r.1, r.2, rfl⟩
  | none =>
    exfalso
    rw [find_fm, fm_none, longest_codeOf] at hf
    have hn := hf (longestOf L - 1) (by omega)
    rw [hit_codeOf L h15, show longestOf L - 1 + 1 = longestOf L by omega, Nat.not_lt] at hn
    have ht := K_top L h15 (15 - longestOf L)
    rw [show longestOf L + (15 - longestOf L) = 15 by omega, hK] at ht
    have e : 2 ^ 15 = 2 ^ (15 - longestOf L) * 2 ^ longestOf L := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [e] at ht
    have hk : K L (longestOf L) = 2 ^ longestOf L :=
      (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) ht).symm
    have := msbFirst_lt (longestOf L) hold
    omega

end Lengths

end

section

theorem toList_le15 (lengths : _root_.Array Nat) (h : ∀ l ∈ lengths, l ≤ 15) :
    ∀ x ∈ lengths.toList, x ≤ 15 := fun x hx => h x (_root_.Array.mem_def.mpr hx)

theorem all_le_one_iff (L : _root_.Array Nat) (h15 : ∀ x ∈ L.toList, x ≤ 15) :
    (∀ l ∈ L, l ≤ 1) ↔ longestOf L ≤ 1 := by
  have hl := longestOf_spec L h15
  constructor
  · intro h
    by_contra hne
    have := hl.2.2 (by omega)
    unfold cnt at this
    obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos this
    rw [List.mem_filter] at hx
    have := h x (_root_.Array.mem_def.mpr hx.1)
    simp only [decide_eq_true_eq] at hx
    omega
  · intro h x hx
    by_contra hne
    have hc : 0 < cnt L x := by
      unfold cnt; apply List.length_pos_of_mem (a := x)
      exact List.mem_filter.mpr ⟨_root_.Array.mem_def.mp hx, by simp⟩
    have := cnt_pos_le_longest L h15 x (by omega) hc
    omega

/-- RFC 1951 section 3.2.2: `Code.build` accepts lengths of at most 15 exactly when they give no
codes, a complete code, or, where allowed, the single one-bit code. -/
theorem build_accepts (lengths : _root_.Array Nat) (ob : Bool) (h : ∀ l ∈ lengths, l ≤ 15) :
    (Code.build lengths ob).isSome ↔ (∀ l ∈ lengths, l = 0) ∨ kraft lengths = 2 ^ 15 ∨
      (ob = true ∧ kraft lengths = 2 ^ 14 ∧ ∀ l ∈ lengths, l ≤ 1) := by
  have h15 := toList_le15 lengths h
  rw [build_codeOf lengths h15, kraft_K lengths h15, all_le_one_iff lengths h15]
  have hz : (∀ l ∈ lengths, l = 0) ↔ longestOf lengths = 0 := by
    rw [longest_zero_iff lengths h15]
    exact ⟨fun h x hx => h x (_root_.Array.mem_def.mpr hx),
      fun h x hx => h x (_root_.Array.mem_def.mp hx)⟩
  rw [hz]
  have hl := longestOf_spec lengths h15
  by_cases h0 : longestOf lengths = 0
  · simp [h0]
  · simp only [h0, false_or]
    have hK1 : K lengths 1 = cnt lengths 1 := by
      rw [K_succ, K_zero, blCount_eq lengths 1 (by omega)]; ring
    constructor
    · intro hs
      split at hs
      · rename_i hc
        by_cases hc2 : K lengths 15 = 2 ^ 15
        · left; exact hc2
        · obtain ⟨hob, h1⟩ := hc.2.resolve_left hc2
          right
          have ht := K_top lengths h15 14
          rw [h1, show 1 + 14 = 15 from rfl, hK1] at ht
          have hcpos := hl.2.2 (by omega)
          rw [h1] at hcpos
          have : cnt lengths 1 ≤ 2 := by
            have := hc.1; rw [ht] at this; omega
          have : cnt lengths 1 ≠ 2 := by
            intro h2; rw [ht, h2] at hc2; omega
          refine ⟨hob, ?_, by omega⟩
          rw [ht]
          have : cnt lengths 1 = 1 := by omega
          rw [this]; rfl
      · simp at hs
    · intro hs
      rw [if_pos]
      · rfl
      rcases hs with hs | ⟨hob, h14, h1⟩
      · exact ⟨by omega, Or.inl hs⟩
      · exact ⟨by omega, Or.inr ⟨hob, by omega⟩⟩

/-- RFC 1951 section 3.2.2: the code `find` finds in `hold` is a symbol's canonical code,
`next_code` of its length plus its rank among the symbols of that length. -/
theorem find_canonical (lengths : _root_.Array Nat) (ob : Bool) (code : Code)
    (h15 : ∀ l ∈ lengths, l ≤ 15) (h : Code.build lengths ob = some code) (hold s len : Nat) :
    find code hold = some (s, len) ↔
      s < lengths.size ∧ lengths[s]! = len ∧ 0 < len ∧ msbFirst len hold = canonical lengths s := by
  have h15' := toList_le15 lengths h15
  obtain ⟨rfl, hK⟩ := build_K lengths h15' ob code h
  exact find_canonical_codeOf lengths h15' hold s len hK

/-! ## The fast table -/

/-- The fast table's entry for `hold`: the entry of a code of at most ten bits that `hold` starts
with, or the walk's. -/
def fastOf (code : Code) (alphabet : huffman.Alphabet) (hold : Nat) : Std.U32 :=
  match find code hold with
  | some (s, len) => if len ≤ 10 then entryOf alphabet s len else walkEntry
  | none => walkEntry

theorem find_short (code : Code) (hold : Nat) (s len : Nat) (h : find code hold = some (s, len))
    (hl : len ≤ 10) (m : Nat) (hm : 10 ≤ m) : find code (hold % 2 ^ m) = some (s, len) :=
  (find_mod code hold m s len (by omega)).mpr h

theorem fastOf_mod (code : Code) (alphabet : huffman.Alphabet) (hold m : Nat) (hm : 10 ≤ m) :
    fastOf code alphabet (hold % 2 ^ m) = fastOf code alphabet hold := by
  unfold fastOf
  cases h1 : find code hold with
  | some r =>
    obtain ⟨s, len⟩ := r
    by_cases hl : len ≤ 10
    · rw [find_short code hold s len h1 hl m hm]
    · simp only [hl, ite_false]
      cases h2 : find code (hold % 2 ^ m) with
      | some r' =>
        obtain ⟨s', len'⟩ := r'
        by_cases hl' : len' ≤ 10
        · have := (find_mod code hold m s' len' (by omega)).mp h2
          rw [h1] at this; simp at this; omega
        · simp [hl']
      | none => rfl
  | none =>
    cases h2 : find code (hold % 2 ^ m) with
    | some r' =>
      obtain ⟨s', len'⟩ := r'
      by_cases hl' : len' ≤ 10
      · have := (find_mod code hold m s' len' (by omega)).mp h2
        rw [h1] at this; simp at this
      · simp [hl']
    | none => rfl

/-- Symbol `t`'s code covers fast slot `p`: a code of at most ten bits covers the slots whose low
bits are the code reversed; a longer code marks the slot of its first ten bits. -/
def covers (L : _root_.Array Nat) (t p : Nat) : Prop :=
  if L[t]! ≤ 10 then p % 2 ^ L[t]! = msbFirst L[t]! (canonical L t)
  else p % 1024 = msbFirst L[t]! (canonical L t) % 1024

section Lengths
variable (L : _root_.Array Nat) (h15 : ∀ x ∈ L.toList, x ≤ 15) (hK : K L 15 ≤ 2 ^ 15)
include h15 hK

theorem canonical_lt_pow (t : Nat) (ht : t < L.size) (h0 : 0 < L[t]!) :
    canonical L t < 2 ^ L[t]! :=
  Nat.lt_of_lt_of_le (canonical_lt L t ht h0) (K_le L _ 15 (le15 L h15 t ht) hK)

theorem covers_short (alphabet : huffman.Alphabet) (t p : Nat) (ht : t < L.size) (h0 : 0 < L[t]!)
    (h10 : L[t]! ≤ 10) (hc : covers L t p) :
    fastOf (codeOf L) alphabet p = entryOf alphabet t L[t]! := by
  unfold covers at hc
  rw [if_pos h10] at hc
  have hf : find (codeOf L) p = some (t, L[t]!) := by
    rw [find_canonical_codeOf L h15 p t _ hK]
    exact ⟨ht, rfl, h0, (msbFirst_eq_iff _ _ _ (canonical_lt_pow L h15 hK t ht h0)).mpr hc⟩
  simp [fastOf, hf, h10]

theorem covers_long (alphabet : huffman.Alphabet) (t p : Nat) (ht : t < L.size)
    (h10 : 10 < L[t]!) (hc : covers L t p) : fastOf (codeOf L) alphabet p = walkEntry := by
  unfold covers at hc
  rw [if_neg (by omega)] at hc
  have hle := le15 L h15 t ht
  have hC := canonical_lt_pow L h15 hK t ht (by omega)
  have hnc0 : nextCode L L[t]! ≤ canonical L t := by rw [canonical_eq L t ht]; omega
  generalize hlen : L[t]! = len at hc h10 hle hC hnc0
  generalize canonical L t = C at hc hC hnc0
  have hsplit := msbFirst_append (len - 10) 10 C
  rw [show len - 10 + 10 = len by omega] at hsplit
  have hlow : msbFirst len C % 1024 = msbFirst 10 (C >>> (len - 10)) := by
    rw [hsplit, show (1024 : Nat) = 2 ^ 10 from rfl, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (msbFirst_lt 10 _)]
  have hCs : C >>> (len - 10) < 2 ^ 10 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
      show 10 + (len - 10) = len by omega]
    exact hC
  have h10p : msbFirst 10 p = C >>> (len - 10) := by
    rw [← msbFirst_mod 10 10 p (Nat.le_refl _), show (2 : Nat) ^ 10 = 1024 from rfl, hc, hlow,
      msbFirst_inv, Nat.mod_eq_of_lt hCs]
  have hnohit : ∀ m < 10, ¬ hit (codeOf L) p m := by
    intro m hm
    apply no_hit_below L h15 p C len m hnc0 (by omega)
    rw [← msbFirst_div (m + 1) (10 - (m + 1)) p, show m + 1 + (10 - (m + 1)) = 10 by omega, h10p,
      Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add,
      show len - 10 + (10 - (m + 1)) = len - (m + 1) by omega]
  unfold fastOf
  cases hf : find (codeOf L) p with
  | none => rfl
  | some r =>
    obtain ⟨s, l⟩ := r
    rw [find_fm, fm_some] at hf
    obtain ⟨m, rfl, _, hh, _, _⟩ := hf
    by_cases hl : m + 1 ≤ 10
    · exact absurd hh (hnohit m (by omega))
    · simp [hl]

theorem uncovered (alphabet : huffman.Alphabet) (p : Nat)
    (hu : ∀ t < L.size, 0 < L[t]! → ¬ covers L t p) : fastOf (codeOf L) alphabet p = walkEntry := by
  unfold fastOf
  cases hf : find (codeOf L) p with
  | none => rfl
  | some r =>
    obtain ⟨s, l⟩ := r
    by_cases hl : l ≤ 10
    · exfalso
      obtain ⟨hs, hls, h0, hv⟩ := (find_canonical_codeOf L h15 p s l hK).mp hf
      apply hu s hs (by omega)
      have hC := canonical_lt_pow L h15 hK s hs (by omega)
      unfold covers
      rw [hls] at hC ⊢
      rw [if_pos hl]
      exact (msbFirst_eq_iff _ _ _ hC).mp hv
    · simp [hl]

theorem complete_covers (hK2 : K L 15 = 2 ^ 15) (p : Nat) :
    ∃ t < L.size, 0 < L[t]! ∧ covers L t p := by
  obtain ⟨s, l, hf⟩ := find_complete L h15 hK2 p
  obtain ⟨hs, hls, h0, hv⟩ := (find_canonical_codeOf L h15 p s l hK).mp hf
  refine ⟨s, hs, by omega, ?_⟩
  have hC := canonical_lt_pow L h15 hK s hs (by omega)
  unfold covers
  rw [hls] at hC ⊢
  have hrev := (msbFirst_eq_iff _ _ _ hC).mp hv
  split
  · exact hrev
  · rw [← hrev, Nat.mod_mod_of_dvd _ (by
      rw [show (1024 : Nat) = 2 ^ 10 from rfl]; exact Nat.pow_dvd_pow 2 (by omega))]

end Lengths

end

section
open ControlFlow
/-! ## Constants and small helpers -/

theorem reducesTo_eq {R : Type _} [BEq R] [LawfulBEq R] (r : Result R) (e : R)
    (h : r.reducesTo e = true) : r = ok e := by
  unfold Result.reducesTo at h
  cases r with
  | ret x => simp at h; rw [h]
  | vis i k => simp at h
  | div => simp at h

theorem other_bit_eq : huffman.ENTRY_OTHER_BIT = ok 64#u32 :=
  reducesTo_eq _ _ (by unfold huffman.ENTRY_OTHER_BIT; decide +kernel)

theorem special_bit_eq : huffman.ENTRY_SPECIAL_BIT = ok 128#u32 :=
  reducesTo_eq _ _ (by unfold huffman.ENTRY_SPECIAL_BIT; decide +kernel)

theorem walk_entry_eq : huffman.WALK_ENTRY = ok 192#u32 := by
  unfold huffman.WALK_ENTRY
  rw [other_bit_eq, special_bit_eq]
  simp only [bind_ok]
  exact reducesTo_eq _ _ (by decide +kernel)

@[step]
theorem fast_slots_spec : huffman.FAST_SLOTS ⦃ r => r.val = 1024 ⦄ := by
  unfold huffman.FAST_SLOTS
  have : huffman.FAST_BITS.val = 10 := by simp [huffman.FAST_BITS]
  step*
  all_goals cases System.Platform.numBits_eq <;> simp_all [Usize.size, Usize.numBits, Nat.shiftLeft_eq]

@[step]
theorem code_length_slots_spec : huffman.CODE_LENGTH_SLOTS ⦃ r => r.val = 128 ⦄ := by
  unfold huffman.CODE_LENGTH_SLOTS
  have : huffman.CODE_LENGTH_BITS_MAX.val = 7 := by simp [huffman.CODE_LENGTH_BITS_MAX]
  step*
  all_goals cases System.Platform.numBits_eq <;> simp_all [Usize.size, Usize.numBits, Nat.shiftLeft_eq]

@[step]
theorem pair_slots_spec : huffman.PAIR_SLOTS ⦃ r => r.val = 4096 ⦄ := by
  unfold huffman.PAIR_SLOTS
  have : huffman.PAIR_BITS.val = 12 := by simp [huffman.PAIR_BITS]
  step*
  all_goals cases System.Platform.numBits_eq <;> simp_all [Usize.size, Usize.numBits, Nat.shiftLeft_eq]

theorem pair_miss_eq : huffman.PAIR_MISS = ok 64#u32 :=
  reducesTo_eq _ _ (by unfold huffman.PAIR_MISS; decide +kernel)

theorem pair_two_bit_eq : huffman.PAIR_TWO_BIT = ok 128#u32 :=
  reducesTo_eq _ _ (by unfold huffman.PAIR_TWO_BIT; decide +kernel)

@[step]
theorem length_counts_spec : huffman.LENGTH_COUNTS ⦃ r => r.val = 16 ⦄ := by
  unfold huffman.LENGTH_COUNTS
  have : huffman.CODE_BITS_MAX.val = 15 := by simp [huffman.CODE_BITS_MAX]
  step*

@[step]
theorem try_u32_u64 (x : Std.U64) (h : x.val < 2 ^ 32) :
    U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from x ⦃ r =>
      r = .Ok (UScalar.cast .U32 x) ⦄ := by
  simp only [U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from, core.num.tryFromUScalar]
  rw [if_pos (by simp [UScalar.max] at *; scalar_tac)]
  simp

@[step]
theorem try_usize_u32 (x : Std.U32) :
    Usize.Insts.CoreConvertTryFromU32TryFromIntError.try_from x ⦃ r =>
      r = .Ok (UScalar.cast .Usize x) ⦄ := by
  simp only [Usize.Insts.CoreConvertTryFromU32TryFromIntError.try_from, core.num.tryFromUScalar]
  rw [if_pos (by have := x.hBounds; simp [UScalar.max] at *; scalar_tac)]
  simp

@[step]
theorem try_u16_u32 (x : Std.U32) (h : x.val < 2 ^ 16) :
    U16.Insts.CoreConvertTryFromU32TryFromIntError.try_from x ⦃ r =>
      r = .Ok (UScalar.cast .U16 x) ⦄ := by
  simp only [U16.Insts.CoreConvertTryFromU32TryFromIntError.try_from, core.num.tryFromUScalar]
  rw [if_pos (by simp [UScalar.max] at *; scalar_tac)]
  simp

@[step]
theorem index_spec (v : Std.U32) : huffman.index v ⦃ r => r.val = v.val ⦄ := by
  unfold huffman.index
  step*
  simp [core.result.Result.unwrap_or]
  scalar_tac

@[step]
theorem slot_spec (v : Std.U64) : huffman.slot v ⦃ r => r.val = v.val % 1024 ⦄ := by
  unfold huffman.slot
  have hf : huffman.FAST_BITS.val = 10 := by simp [huffman.FAST_BITS]
  step*
  simp_all [core.result.Result.unwrap_or, UScalar.cast_val_eq, U64.size, U64.numBits]
  omega

end

section
open ControlFlow
/-! ## The fields table -/

abbrev FRow := Std.Array Std.U32 288#usize
abbrev FT := Std.Array FRow 3#usize

/-- Entry `s` of table `a`, as a number. -/
def fent (T : FT) (a s : Nat) : Nat :=
  ((T.val.getD a (Std.Array.repeat 288#usize 0#u32)).val.getD s 0#u32).val

theorem fent_upd (T : FT) (t : Std.Usize) (i : Nat) (hit : i < T.val.length) (j : Std.Usize) (x : Std.U32)
    (hi : i = t.val) (hj : j.val < 288) (a s : Nat) :
    fent (T.set t ((T.val[i]'hit).set j x)) a s =
      if a = i ∧ s = j.val then x.val else fent T a s := by
  subst hi
  have hl : T.val.length = 3 := by simp
  have hr : ((T.val[t.val]'hit).val).length = 288 := by simp
  simp only [fent, Std.Array.set_val_eq, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases ha : a = t.val
  · subst ha
    simp only [List.getElem?_eq_getElem hit, ite_true, hit, Option.getD_some]
    by_cases hs : s = j.val
    · subst hs; simp [hr, hj]
    · simp [hs, Ne.symm hs]
  · simp [ha, Ne.symm ha]

theorem cast_u32 {ty : UScalarTy} (x : UScalar ty) (h : x.val < 2 ^ 32) :
    (UScalar.cast .U32 x).val = x.val := by
  simp only [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt; simpa [UScalarTy.numBits] using h

theorem cast_usize {ty : UScalarTy} (x : UScalar ty) (h : x.val < 2 ^ 32) :
    (UScalar.cast .Usize x).val = x.val := by
  simp only [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt
  have : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := by
    cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *]
  omega

theorem u32_size : U32.size = 4294967296 := by simp [U32.size, U32.numBits]

/-- What the first loop writes. -/
def f0 (a s : Nat) : Nat :=
  if a = 0 then s <<< 8
  else if a = 1 then (if s < 256 then s <<< 8 else s <<< 8 ||| 64 ||| 128)
  else s <<< 8 ||| 64 ||| 128

theorem fields_loop0 (T : FT) (k : Std.U32) (hk : k.val ≤ 288)
    (hinv : ∀ a < 3, ∀ s < k.val, fent T a s = f0 a s) :
    huffman.FIELDS_loop0 T k ⦃ r => ∀ a < 3, ∀ s < 288, fent r a s = f0 a s ⦄ := by
  unfold huffman.FIELDS_loop0
  refine loop_run _ (fun x : FT × Std.U32 => 288 - x.2.val)
    (fun x : FT × Std.U32 => x.2.val ≤ 288 ∧ ∀ a < 3, ∀ s < x.2.val, fent x.1 a s = f0 a s)
    (fun _ r => ∀ a < 3, ∀ s < 288, fent r a s = f0 a s) ?_ (T, k) ⟨hk, hinv⟩
  rintro ⟨T, k⟩ ⟨hk, hinv⟩
  dsimp only at hk hinv ⊢
  unfold huffman.FIELDS_loop0.body
  have hS : huffman.ENTRY_SYMBOL_SHIFT.val = 8 := by simp [huffman.ENTRY_SYMBOL_SHIFT]
  have hE : huffman.END_OF_BLOCK.val = 256 := by simp [huffman.END_OF_BLOCK]
  have hM : huffman.SYMBOLS_MAX.val = 288 := by simp [huffman.SYMBOLS_MAX]
  simp only [other_bit_eq, special_bit_eq, bind_ok, lift]
  split
  · rename_i hlt
    step*
    have hk' : k.val < 288 := by scalar_tac
    have hsym : symbol.val = k.val <<< 8 := by
      have : k.val <<< 8 < U32.size := by simp only [Nat.shiftLeft_eq]; scalar_tac
      rw [symbol_post, hS, Nat.mod_eq_of_lt this]
    have hor : (symbol ||| 64#u32 ||| 128#u32).val = k.val <<< 8 ||| 64 ||| 128 := by
      simp only [UScalar.val_or, hsym]; rfl
    have hc : (UScalar.cast UScalarTy.Usize k).val = k.val := by
      simp only [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt
      have : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := by
        cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *]
      omega
    have hcv : (UScalar.cast UScalarTy.U32 huffman.END_OF_BLOCK).val = 256 := by
      simp only [UScalar.cast_val_eq, hE]; rfl
    have hkv : (k < UScalar.cast UScalarTy.U32 huffman.END_OF_BLOCK) ↔ k.val < 256 := by
      rw [← hcv]; exact Iff.rfl
    split
    all_goals rename_i hcmp
    all_goals have hcmp' := hcmp
    all_goals simp only [hkv, Nat.not_lt] at hcmp'
    all_goals step*
    all_goals
      simp only [Steps]
      refine ⟨⟨by omega, fun a ha s hs => ?_⟩, by omega, fun r hr => hr⟩
      rw [index_mut_back2_post, a5_post, a4_post, index_mut_back1_post, a3_post, a2_post,
        index_mut_back_post, a1_post, a_post]
      rw [fent_upd, fent_upd, fent_upd]
      any_goals rfl
      any_goals (rw [hc]; omega)
      simp only [hc, hor, hsym]
      by_cases hsk : s = k.val
      · subst hsk
        rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with h | h | h <;> subst h <;> simp [f0, hcmp'] <;> omega
      · have hs' : s < k.val := by omega
        simp [hsk, hinv a ha s hs']
  all_goals try simp_all
  · rename_i hge
    simp only [WP.spec_ok, Steps]
    intro a ha s hs; exact hinv a ha s (by omega)

set_option maxRecDepth 10000 in
theorem lext : ∀ i < 29, (huffman.LENGTH_EXTRA.val[i]!).val = lengthExtra[i]! := by
  unfold huffman.LENGTH_EXTRA; decide +kernel
set_option maxRecDepth 10000 in
theorem lbase : ∀ i < 29, (huffman.LENGTH_BASE.val[i]!).val = lengthBase[i]! := by
  unfold huffman.LENGTH_BASE; decide +kernel
set_option maxRecDepth 10000 in
theorem dext : ∀ i < 30, (huffman.DISTANCE_EXTRA.val[i]!).val = distanceExtra[i]! := by
  unfold huffman.DISTANCE_EXTRA; decide +kernel
set_option maxRecDepth 10000 in
theorem dbase : ∀ i < 30, (huffman.DISTANCE_BASE.val[i]!).val = distanceBase[i]! := by
  unfold huffman.DISTANCE_BASE; decide +kernel
theorem lbase_lt : ∀ i < 29, lengthBase[i]! < 2 ^ 15 := by decide +kernel
theorem dbase_lt : ∀ i < 30, distanceBase[i]! < 2 ^ 15 := by decide +kernel
theorem lext_lt : ∀ i < 29, lengthExtra[i]! < 16 := by decide +kernel
theorem dext_lt : ∀ i < 30, distanceExtra[i]! < 16 := by decide +kernel

def F1 (k s : Nat) : Nat := if 257 ≤ s ∧ s < 257 + k then fieldsOf .Literals s else f0 1 s

theorem fields_loop1 (T : FT) (k : Std.U32) (hk : k.val ≤ 29)
    (h0 : ∀ s < 288, fent T 0 s = f0 0 s) (h2 : ∀ s < 288, fent T 2 s = f0 2 s)
    (h1 : ∀ s < 288, fent T 1 s = F1 k.val s) :
    huffman.FIELDS_loop1 T k ⦃ r => (∀ s < 288, fent r 0 s = f0 0 s) ∧
      (∀ s < 288, fent r 2 s = f0 2 s) ∧ ∀ s < 288, fent r 1 s = F1 29 s ⦄ := by
  unfold huffman.FIELDS_loop1
  refine loop_run _ (fun x : FT × Std.U32 => 29 - x.2.val)
    (fun x : FT × Std.U32 => x.2.val ≤ 29 ∧ (∀ s < 288, fent x.1 0 s = f0 0 s) ∧
      (∀ s < 288, fent x.1 2 s = f0 2 s) ∧ ∀ s < 288, fent x.1 1 s = F1 x.2.val s)
    (fun _ r => (∀ s < 288, fent r 0 s = f0 0 s) ∧
      (∀ s < 288, fent r 2 s = f0 2 s) ∧ ∀ s < 288, fent r 1 s = F1 29 s) ?_ (T, k) ⟨hk, h0, h2, h1⟩
  rintro ⟨T, k⟩ ⟨hk, h0, h2, h1⟩
  dsimp only at hk h0 h2 h1 ⊢
  unfold huffman.FIELDS_loop1.body
  have hS : huffman.ENTRY_EXTRA_SHIFT.val = 8 := by simp [huffman.ENTRY_EXTRA_SHIFT]
  have hB : huffman.ENTRY_BASE_SHIFT.val = 12 := by simp [huffman.ENTRY_BASE_SHIFT]
  have hI : huffman.ENTRY_INDEX_SHIFT.val = 27 := by simp [huffman.ENTRY_INDEX_SHIFT]
  have hN : huffman.LENGTH_SYMBOLS.val = 29 := by simp [huffman.LENGTH_SYMBOLS]
  have hF : huffman.LENGTH_SYMBOL_FIRST.val = 257 := by simp [huffman.LENGTH_SYMBOL_FIRST]
  have h32 : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := by
    cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *]
  have hc : (UScalar.cast UScalarTy.Usize k).val = k.val := by
    simp only [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt; omega
  simp only [other_bit_eq, bind_ok, lift]
  split
  · rename_i hlt
    have hk' : k.val < 29 := by
      have : (UScalar.cast UScalarTy.Usize k).val < huffman.LENGTH_SYMBOLS.val := hlt
      omega
    step*
    have e2 : i2.val = lengthExtra[k.val]! := by
      rw [← lext k.val hk', i2_post]; simp only [hc]; rw [getElem!_pos]
    have e8 : i8.val = lengthBase[k.val]! := by
      rw [← lbase k.val hk', i8_post]; simp only [hc]; rw [getElem!_pos]
    have x1 := lext_lt k.val hk'
    have x2 := lbase_lt k.val hk'
    have e3 : (UScalar.cast UScalarTy.U32 i2).val = lengthExtra[k.val]! := by
      rw [cast_u32 _ (by omega), e2]
    have e9 : (UScalar.cast UScalarTy.U32 i8).val = lengthBase[k.val]! := by
      rw [cast_u32 _ (by omega), e8]
    have e4 : i4.val = lengthExtra[k.val]! <<< 8 := by
      rw [i4_post, e3, hS, Nat.mod_eq_of_lt]; rw [Nat.shiftLeft_eq, u32_size]; omega
    have e10 : i10.val = lengthBase[k.val]! <<< 12 := by
      rw [i10_post, e9, hB, Nat.mod_eq_of_lt]; rw [Nat.shiftLeft_eq, u32_size]; omega
    have e12 : i12.val = k.val <<< 27 := by
      rw [i12_post, hI, Nat.mod_eq_of_lt]; rw [Nat.shiftLeft_eq, u32_size]; omega
    have hv : (64#u32 ||| i4 ||| i10 ||| i12).val = fieldsOf .Literals (257 + k.val) := by
      simp only [UScalar.val_or, e4, e10, e12, fieldsOf]
      rw [if_neg (by omega), if_pos (by omega), show 257 + k.val - 257 = k.val by omega]; rfl
    have h14 : (UScalar.cast UScalarTy.Usize i14).val = 257 + k.val := by
      have : (UScalar.cast UScalarTy.U32 huffman.LENGTH_SYMBOL_FIRST).val = 257 := by
        rw [cast_u32 _ (by omega), hF]
      rw [cast_usize _ (by omega), i14_post, this]
    simp only [Steps]
    refine ⟨⟨by omega, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩, by omega, fun r hr => hr⟩
    all_goals
      rw [index_mut_back_post, a1_post, a_post, fent_upd]
      any_goals rfl
      any_goals (rw [h14]; omega)
    · simp [h0 s hs]
    · simp [h2 s hs]
    · rw [h14, hv, F1, h1 s hs, F1]
      by_cases hsk : s = 257 + k.val
      · subst hsk; simp; omega
      · simp only [hsk, and_false, ite_false]
        by_cases hr : 257 ≤ s ∧ s < 257 + k.val
        · rw [if_pos hr, if_pos (by omega)]
        · rw [if_neg hr, if_neg (by omega)]
  · rename_i hge
    simp only [WP.spec_ok, Steps]
    have : ¬ (UScalar.cast UScalarTy.Usize k).val < huffman.LENGTH_SYMBOLS.val := hge
    have hk29 : k.val = 29 := by omega
    rw [hk29] at h1
    exact ⟨h0, h2, h1⟩

def F2 (k s : Nat) : Nat := if s < k then fieldsOf .Distances s else f0 2 s

theorem fields_loop2 (T : FT) (k : Std.U32) (hk : k.val ≤ 30)
    (h0 : ∀ s < 288, fent T 0 s = f0 0 s) (h1 : ∀ s < 288, fent T 1 s = F1 29 s)
    (h2 : ∀ s < 288, fent T 2 s = F2 k.val s) :
    huffman.FIELDS_loop2 T k ⦃ r => (∀ s < 288, fent r 0 s = f0 0 s) ∧
      (∀ s < 288, fent r 1 s = F1 29 s) ∧ ∀ s < 288, fent r 2 s = F2 30 s ⦄ := by
  unfold huffman.FIELDS_loop2
  refine loop_run _ (fun x : FT × Std.U32 => 30 - x.2.val)
    (fun x : FT × Std.U32 => x.2.val ≤ 30 ∧ (∀ s < 288, fent x.1 0 s = f0 0 s) ∧
      (∀ s < 288, fent x.1 1 s = F1 29 s) ∧ ∀ s < 288, fent x.1 2 s = F2 x.2.val s)
    (fun _ r => (∀ s < 288, fent r 0 s = f0 0 s) ∧
      (∀ s < 288, fent r 1 s = F1 29 s) ∧ ∀ s < 288, fent r 2 s = F2 30 s) ?_ (T, k) ⟨hk, h0, h1, h2⟩
  rintro ⟨T, k⟩ ⟨hk, h0, h1, h2⟩
  dsimp only at hk h0 h2 h1 ⊢
  unfold huffman.FIELDS_loop2.body
  have hS : huffman.ENTRY_EXTRA_SHIFT.val = 8 := by simp [huffman.ENTRY_EXTRA_SHIFT]
  have hB : huffman.ENTRY_BASE_SHIFT.val = 12 := by simp [huffman.ENTRY_BASE_SHIFT]
  have hI : huffman.ENTRY_INDEX_SHIFT.val = 27 := by simp [huffman.ENTRY_INDEX_SHIFT]
  have hN : huffman.DISTANCE_SYMBOLS.val = 30 := by simp [huffman.DISTANCE_SYMBOLS]
  have hc : (UScalar.cast UScalarTy.Usize k).val = k.val := cast_usize _ (by omega)
  simp only [other_bit_eq, bind_ok, lift]
  split
  · rename_i hlt
    have hk' : k.val < 30 := by
      have : (UScalar.cast UScalarTy.Usize k).val < huffman.DISTANCE_SYMBOLS.val := hlt
      omega
    step*
    have e2 : i2.val = distanceExtra[k.val]! := by
      rw [← dext k.val hk', i2_post]; simp only [hc]; rw [getElem!_pos]
    have e8 : i8.val = distanceBase[k.val]! := by
      rw [← dbase k.val hk', i8_post]; simp only [hc]; rw [getElem!_pos]
    have x1 := dext_lt k.val hk'
    have x2 := dbase_lt k.val hk'
    have e3 : (UScalar.cast UScalarTy.U32 i2).val = distanceExtra[k.val]! := by
      rw [cast_u32 _ (by omega), e2]
    have e9 : (UScalar.cast UScalarTy.U32 i8).val = distanceBase[k.val]! := by
      rw [cast_u32 _ (by omega), e8]
    have e4 : i4.val = distanceExtra[k.val]! <<< 8 := by
      rw [i4_post, e3, hS, Nat.mod_eq_of_lt]; rw [Nat.shiftLeft_eq, u32_size]; omega
    have e10 : i10.val = distanceBase[k.val]! <<< 12 := by
      rw [i10_post, e9, hB, Nat.mod_eq_of_lt]; rw [Nat.shiftLeft_eq, u32_size]; omega
    have e12 : i12.val = k.val <<< 27 := by
      rw [i12_post, hI, Nat.mod_eq_of_lt]; rw [Nat.shiftLeft_eq, u32_size]; omega
    have hv : (64#u32 ||| i4 ||| i10 ||| i12).val = fieldsOf .Distances k.val := by
      simp only [UScalar.val_or, e4, e10, e12, fieldsOf]
      rw [if_pos (by omega)]; rfl
    simp only [Steps]
    refine ⟨⟨by omega, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩, by omega, fun r hr => hr⟩
    all_goals
      rw [index_mut_back_post, a1_post, a_post, fent_upd]
      any_goals rfl
      any_goals (rw [hc]; omega)
    · simp [h0 s hs]
    · simp [h1 s hs]
    · rw [hc, hv, F2, h2 s hs, F2]
      by_cases hsk : s = k.val
      · subst hsk; simp [at1_post]
      · simp only [hsk, and_false, ite_false]
        by_cases hr : s < k.val
        · rw [if_pos hr, if_pos (by omega)]
        · rw [if_neg hr, if_neg (by omega)]
  · rename_i hge
    simp only [WP.spec_ok, Steps]
    have : ¬ (UScalar.cast UScalarTy.Usize k).val < huffman.DISTANCE_SYMBOLS.val := hge
    have hk30 : k.val = 30 := by omega
    rw [hk30] at h2
    exact ⟨h0, h1, h2⟩

/-- The value of the fields table: the fields of each alphabet's symbols. -/
theorem fields_ok : ∃ T, huffman.FIELDS = ok T ∧ ∀ s < 288,
    fent T 0 s = fieldsOf .CodeLengths s ∧ fent T 1 s = fieldsOf .Literals s ∧
      fent T 2 s = fieldsOf .Distances s := by
  have h : huffman.FIELDS ⦃ T => ∀ s < 288,
      fent T 0 s = fieldsOf .CodeLengths s ∧ fent T 1 s = fieldsOf .Literals s ∧
        fent T 2 s = fieldsOf .Distances s ⦄ := by
    unfold huffman.FIELDS
    have hz : ∀ a < 3, ∀ s < (0#u32).val, fent (Std.Array.repeat 3#usize (Std.Array.repeat 288#usize 0#u32)) a s = f0 a s := by
      intro a _ s hs; simp at hs
    dsimp only
    obtain ⟨T0, e0, hT0⟩ := ok_of_spec (fields_loop0 _ 0#u32 (by simp) hz)
    rw [e0, bind_ok]
    obtain ⟨T1, e1, a0, a2, a1⟩ := ok_of_spec (fields_loop1 T0 0#u32 (by simp) (hT0 0 (by omega))
      (hT0 2 (by omega)) (fun s hs => by rw [hT0 1 (by omega) s hs, F1]; simp))
    rw [e1, bind_ok]
    apply WP.spec_mono (fields_loop2 T1 0#u32 (by simp) a0 a1 (fun s hs => by rw [a2 s hs, F2]; simp))
    rintro T2 ⟨b0, b1, b2⟩ s hs
    refine ⟨?_, ?_, ?_⟩
    · rw [b0 s hs, f0, fieldsOf]; simp
    · rw [b1 s hs]
      by_cases h1 : s < 256
      · simp [F1, f0, fieldsOf, h1]
      · by_cases h2 : 257 ≤ s ∧ s < 286
        · simp [F1, fieldsOf, h1, h2]
        · have h3 : ¬ (257 ≤ s ∧ s < 257 + 29) := h2
          simp only [F1, f0, fieldsOf, h1, h2, h3, ite_false, ite_true]
          simp only [Nat.or_assoc]; rfl
    · rw [b2 s hs, F2, f0, fieldsOf]
      by_cases h1 : s < 30
      · rw [if_pos h1, if_pos h1]
      · rw [if_neg h1, if_neg h1, if_neg (by omega), if_neg (by omega)]
        simp only [Nat.or_assoc]; rfl
  obtain ⟨T, hT, hP⟩ := ok_of_spec h
  exact ⟨T, hT, hP⟩

def alphIdx : huffman.Alphabet → Nat
  | .CodeLengths => 0
  | .Literals => 1
  | .Distances => 2

theorem disc_val (a : huffman.Alphabet) :
    (IScalar.hcast UScalarTy.Usize (read_discriminant a)).val = alphIdx a := by
  cases a <;>
  simp [read_discriminant, IScalar.hcast_val_eq, huffman.Alphabet.read_discriminant, alphIdx] <;>
  cases System.Platform.numBits_eq <;> simp [*]

theorem fieldsOf_alph (T : FT) (hP : ∀ s < 288,
    fent T 0 s = fieldsOf .CodeLengths s ∧ fent T 1 s = fieldsOf .Literals s ∧
      fent T 2 s = fieldsOf .Distances s) (a : huffman.Alphabet) (s : Nat) (hs : s < 288) :
    fent T (alphIdx a) s = fieldsOf a s := by
  cases a <;> simp [alphIdx, hP s hs]

@[step]
theorem fields_spec (a : huffman.Alphabet) (sym : Std.U16) (hs : sym.val < 288) :
    huffman.fields a sym ⦃ r => r.val = fieldsOf a sym.val ⦄ := by
  obtain ⟨T, hT, hP⟩ := fields_ok
  unfold huffman.fields
  rw [hT]
  simp only [bind_ok, lift]
  have ha := alphIdx a
  have hlt : alphIdx a < 3 := by cases a <;> simp [alphIdx]
  simp only [core.slice.Slice.get, core.slice.index.Usize.get, bind_ok]
  rw [← fieldsOf_alph T hP a _ hs]
  simp [Slice.getElem?_Usize_eq, Array.to_slice, disc_val, hlt, fent, core.convert.num.FromUsizeU16.from_val_eq]
  have hl : sym.val < ((↑T : List FRow)[alphIdx a]'(by simp; omega)).val.length := by simp; omega
  rw [List.getElem?_eq_getElem hl]
  simp only [WP.spec_ok]
  rfl

end

section
open ControlFlow
/-! ## Entry accessors, as functions of the entry's value -/

theorem le_bytes_1 (e : Std.U32) :
    ((core.num.U32.to_le_bytes e).val[1]!).val = (e.val >>> 8) % 256 := by
  simp only [core.num.U32.to_le_bytes, Array.from_val]
  rw [BitVec.toLEBytes, if_pos (by decide), BitVec.toLEBytes, if_pos (by decide)]
  simp only [List.map_cons, List.getElem!_cons_succ, List.getElem!_cons_zero]
  show (BitVec.setWidth 8 (BitVec.setWidth (32 - 8) (e.bv >>> 8))).toNat = _
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, U32.bv_toNat, Nat.shiftRight_eq_div_pow]
  omega

theorem le_bytes_2 (e : Std.U32) :
    ((core.num.U32.to_le_bytes e).val[2]!).val = (e.val >>> 16) % 256 := by
  simp only [core.num.U32.to_le_bytes, Array.from_val]
  rw [BitVec.toLEBytes, if_pos (by decide), BitVec.toLEBytes, if_pos (by decide),
    BitVec.toLEBytes, if_pos (by decide)]
  simp only [List.map_cons, List.getElem!_cons_succ, List.getElem!_cons_zero]
  show (BitVec.setWidth 8 (BitVec.setWidth (32 - 8 - 8) (BitVec.setWidth (32 - 8) (e.bv >>> 8) >>> 8))).toNat = _
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, U32.bv_toNat, Nat.shiftRight_eq_div_pow]
  omega

theorem eq_of_spec {α : Type _} {m : Result α} {x : α} (h : m ⦃ r => r = x ⦄) : m = ok x := by
  obtain ⟨v, hv, rfl⟩ := ok_of_spec h; exact hv

theorem u32_ext (x y : Std.U32) (h : x.val = y.val) : x = y := by
  cases x; cases y; simp only [UScalar.val] at h; congr; exact BitVec.eq_of_toNat_eq h

theorem ofNat_val32 (n : Nat) (h : n < 2 ^ 32) : (⟨BitVec.ofNat _ n⟩ : Std.U32).val = n := by
  simp only [UScalar.val, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by simpa [UScalarTy.numBits] using h)

theorem and15 (n : Nat) : n &&& 15 = n % 16 := Nat.and_two_pow_sub_one_eq_mod n 4

@[step]
theorem used_spec (e : Std.U32) : huffman.entry_used e ⦃ r => r.val = e.val % 16 ⦄ := by
  unfold huffman.entry_used
  simp only [WP.spec_ok, UScalar.val_and]
  have : huffman.ENTRY_LENGTH_MASK.val = 15 := by simp [huffman.ENTRY_LENGTH_MASK]
  rw [this, and15]

@[step]
theorem lit_spec (e : Std.U32) : huffman.entry_is_literal e ⦃ r => r = decide (e.val &&& 64 = 0) ⦄ := by
  unfold huffman.entry_is_literal
  simp only [other_bit_eq, bind_ok, lift, WP.spec_ok]
  simp only [decide_eq_decide, UScalar.eq_equiv, UScalar.val_and]; rfl

@[step]
theorem special_spec (e : Std.U32) :
    huffman.entry_is_special e ⦃ r => r = decide (e.val &&& 128 ≠ 0) ⦄ := by
  unfold huffman.entry_is_special
  simp only [special_bit_eq, bind_ok, lift, WP.spec_ok]
  simp [UScalar.eq_equiv, UScalar.val_and]; rfl

@[step]
theorem miss_spec (e : Std.U32) :
    huffman.pair_is_miss e ⦃ r => r = decide (e.val &&& 64 ≠ 0) ⦄ := by
  unfold huffman.pair_is_miss
  simp only [pair_miss_eq, bind_ok, lift, WP.spec_ok]
  simp [UScalar.eq_equiv, UScalar.val_and]; rfl

@[step]
theorem count_spec (e : Std.U32) :
    huffman.pair_count e ⦃ r => r.val = if e.val &&& 128 = 0 then 1 else 2 ⦄ := by
  unfold huffman.pair_count
  simp only [pair_two_bit_eq, bind_ok, lift]
  split <;> rename_i h <;> simp only [WP.spec_ok] <;>
    simp [UScalar.eq_equiv, UScalar.val_and] at h <;> simp [h]

@[step]
theorem ends_spec (e : Std.U32) :
    huffman.entry_ends_block e ⦃ r => r = decide ((e.val >>> 8) &&& 511 = 256) ⦄ := by
  unfold huffman.entry_ends_block
  have h1 : huffman.ENTRY_SYMBOL_SHIFT.val = 8 := by simp [huffman.ENTRY_SYMBOL_SHIFT]
  have h2 : huffman.ENTRY_SYMBOL_MASK.val = 511 := by simp [huffman.ENTRY_SYMBOL_MASK]
  have h3 : huffman.END_OF_BLOCK.val = 256 := by simp [huffman.END_OF_BLOCK]
  step*

@[step]
theorem extra_spec (e : Std.U32) :
    huffman.entry_extra e ⦃ r => r.val = (e.val >>> 8) &&& 15 ⦄ := by
  unfold huffman.entry_extra
  have h1 : huffman.ENTRY_EXTRA_SHIFT.val = 8 := by simp [huffman.ENTRY_EXTRA_SHIFT]
  have h2 : huffman.ENTRY_LENGTH_MASK.val = 15 := by simp [huffman.ENTRY_LENGTH_MASK]
  step*

@[step]
theorem base_spec (e : Std.U32) :
    huffman.entry_base e ⦃ r => r.val = (e.val >>> 12) &&& 32767 ⦄ := by
  unfold huffman.entry_base
  have h1 : huffman.ENTRY_BASE_SHIFT.val = 12 := by simp [huffman.ENTRY_BASE_SHIFT]
  have h2 : huffman.ENTRY_BASE_MASK.val = 32767 := by simp [huffman.ENTRY_BASE_MASK]
  step*

@[step]
theorem byte_spec (e : Std.U32) :
    huffman.entry_byte e ⦃ r => r.val = (e.val >>> 8) % 256 ⦄ := by
  unfold huffman.entry_byte
  step*
  have ha : a.val = (core.num.U32.to_le_bytes e).val :=
    a_post.trans (by simp only [core.num.U32.to_le_bytes, Array.from_val])
  rw [← le_bytes_1 e, r_post, ← ha, getElem!_pos]

theorem bytes_spec (e : Std.U32) :
    huffman.pair_bytes e ⦃ r => r.val.map (·.val) = [(e.val >>> 8) % 256, (e.val >>> 16) % 256] ⦄ := by
  unfold huffman.pair_bytes
  step*
  have ha : a.val = (core.num.U32.to_le_bytes e).val :=
    a_post.trans (by simp only [core.num.U32.to_le_bytes, Array.from_val])
  rw [← le_bytes_1 e, ← le_bytes_2 e, first_post, second_post, ← ha, getElem!_pos, getElem!_pos]
  · simp [Array.make]
  all_goals simp

def firstOf : huffman.Alphabet → Nat
  | .Literals => 257
  | _ => 0

/-- The symbol `Huffman::symbol` reads from an entry's value. -/
def symN (a : huffman.Alphabet) (e : Nat) : Nat :=
  if e &&& 64 = 0 ∨ e &&& 128 ≠ 0 then (e >>> 8) &&& 511 else firstOf a + (e >>> 27)

theorem cast_u16 {ty : UScalarTy} (x : UScalar ty) (h : x.val < 2 ^ 16) :
    (UScalar.cast .U16 x).val = x.val := by
  simp only [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt; simpa [UScalarTy.numBits] using h

@[step]
theorem symbol_spec (h : huffman.Huffman) (e : Std.U32) :
    huffman.Huffman.symbol h e ⦃ r => r.val = symN h.alphabet e.val ⦄ := by
  unfold huffman.Huffman.symbol
  have h1 : huffman.ENTRY_SYMBOL_SHIFT.val = 8 := by simp [huffman.ENTRY_SYMBOL_SHIFT]
  have h2 : huffman.ENTRY_SYMBOL_MASK.val = 511 := by simp [huffman.ENTRY_SYMBOL_MASK]
  have h3 : huffman.ENTRY_INDEX_SHIFT.val = 27 := by simp [huffman.ENTRY_INDEX_SHIFT]
  have h4 : huffman.LENGTH_SYMBOL_FIRST.val = 257 := by simp [huffman.LENGTH_SYMBOL_FIRST]
  have hb := e.hBounds
  simp only [other_bit_eq, special_bit_eq, bind_ok, lift]
  have hm : ∀ x : Std.U32, (x &&& huffman.ENTRY_SYMBOL_MASK).val < 2 ^ 16 := fun x => by
    rw [UScalar.val_and, h2]; have := Nat.and_le_right (n := x.val) (m := 511); omega
  split
  · rename_i hz
    have hz' : e.val &&& 64 = 0 := by simpa [UScalar.eq_equiv, UScalar.val_and] using hz
    step*
    subst r_post
    simp only [core.result.Result.unwrap_or]
    rw [cast_u16 _ (hm _), UScalar.val_and, i2_post, h1, h2]
    unfold symN; rw [if_pos (Or.inl hz')]
  · rename_i hz
    have hz' : ¬ e.val &&& 64 = 0 := by simpa [UScalar.eq_equiv, UScalar.val_and] using hz
    split
    · rename_i hs
      have hs' : e.val &&& 128 ≠ 0 := by simpa [UScalar.eq_equiv, UScalar.val_and] using hs
      step*
      subst r_post
      simp only [core.result.Result.unwrap_or]
      rw [cast_u16 _ (hm _), UScalar.val_and, i2_post, h1, h2]
      unfold symN; rw [if_pos (Or.inr hs')]
    · rename_i hs
      have hs' : e.val &&& 128 = 0 := by simpa [UScalar.eq_equiv, UScalar.val_and] using hs
      have h27 : e.val >>> 27 < 32 := by rw [Nat.shiftRight_eq_div_pow]; scalar_tac
      have hsym : symN h.alphabet e.val = firstOf h.alphabet + (e.val >>> 27) := by
        unfold symN; rw [if_neg (by omega)]
      rw [hsym]
      cases ha : h.alphabet <;> simp only [] <;> step* <;>
        (have e4 : i4.val = e.val >>> 27 := by rw [i4_post, h3]) <;>
        (have c4 := cast_u16 i4 (by omega)) <;>
        simp_all [core.result.Result.unwrap_or, firstOf, U16.max, U16.numBits] <;> omega

/-- An entry's value. -/
def entN (a : huffman.Alphabet) (s len : Nat) : Nat := len ||| fieldsOf a s

set_option maxRecDepth 100000 in
theorem lit_facts : ∀ s < 288, ∀ len < 16,
    entN .Literals s len < 2 ^ 32 ∧ entN .Literals s len % 64 = len ∧
    symN .Literals (entN .Literals s len) = s ∧
    (entN .Literals s len &&& 64 = 0 ↔ s < 256) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem lit_facts2 : ∀ s < 288, ∀ len < 16,
    (entN .Literals s len &&& 128 ≠ 0 ↔ (s = 256 ∨ 286 ≤ s)) ∧
    ((entN .Literals s len >>> 8) &&& 511 = 256 ↔ s = 256) ∧
    (s < 256 → (entN .Literals s len >>> 8) % 256 = s) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem lit_facts3 : ∀ s < 288, ∀ len < 16, (257 ≤ s ∧ s < 286) →
    (entN .Literals s len >>> 8) &&& 15 = lengthExtra[s - 257]! ∧
      (entN .Literals s len >>> 12) &&& 32767 = lengthBase[s - 257]! := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem dist_facts : ∀ s < 288, ∀ len < 16,
    entN .Distances s len < 2 ^ 32 ∧ entN .Distances s len % 64 = len ∧
    symN .Distances (entN .Distances s len) = s ∧
    entN .Distances s len &&& 64 ≠ 0 ∧
    (entN .Distances s len &&& 128 ≠ 0 ↔ 30 ≤ s) ∧
    ((entN .Distances s len >>> 8) &&& 511 = 256 ↔ s = 256) ∧
    (s < 30 → (entN .Distances s len >>> 8) &&& 15 = distanceExtra[s]! ∧
      (entN .Distances s len >>> 12) &&& 32767 = distanceBase[s]!) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cl_facts : ∀ s < 288, ∀ len < 16,
    entN .CodeLengths s len < 2 ^ 32 ∧ entN .CodeLengths s len % 64 = len ∧
    symN .CodeLengths (entN .CodeLengths s len) = s := by
  decide +kernel

theorem entN_lt (a : huffman.Alphabet) (s len : Nat) (hs : s < 288) (hl : len < 16) :
    entN a s len < 2 ^ 32 := by
  cases a
  · exact (cl_facts s hs len hl).1
  · exact (lit_facts s hs len hl).1
  · exact (dist_facts s hs len hl).1

theorem entN_mod (a : huffman.Alphabet) (s len : Nat) (hs : s < 288) (hl : len < 16) :
    entN a s len % 64 = len := by
  cases a
  · exact (cl_facts s hs len hl).2.1
  · exact (lit_facts s hs len hl).2.1
  · exact (dist_facts s hs len hl).2.1

theorem entN_sym (a : huffman.Alphabet) (s len : Nat) (hs : s < 288) (hl : len < 16) :
    symN a (entN a s len) = s := by
  cases a
  · exact (cl_facts s hs len hl).2.2
  · exact (lit_facts s hs len hl).2.2.1
  · exact (dist_facts s hs len hl).2.2.1

theorem entryOf_val (a : huffman.Alphabet) (s len : Nat) (hs : s < 288) (hl : len < 16) :
    (entryOf a s len).val = entN a s len :=
  ofNat_val32 _ (entN_lt a s len hs hl)

theorem walkEntry_val : walkEntry.val = 192 := ofNat_val32 _ (by decide)

theorem eq_u32_of_spec {m : Result Std.U32} {n : Nat} (h : m ⦃ r => r.val = n ⦄) (hn : n < 2 ^ 32) :
    m = ok ⟨BitVec.ofNat _ n⟩ := by
  obtain ⟨v, hv, hp⟩ := ok_of_spec h
  rw [hv]; congr 1; apply u32_ext; rw [hp, ofNat_val32 _ hn]

theorem eq_u8_of_spec {m : Result Std.U8} {n : Nat} (h : m ⦃ r => r.val = n ⦄) (hn : n < 2 ^ 8) :
    m = ok ⟨BitVec.ofNat _ n⟩ := by
  obtain ⟨v, hv, hp⟩ := ok_of_spec h
  rw [hv]; congr 1; cases v; simp only [UScalar.val] at hp; congr
  apply BitVec.eq_of_toNat_eq; rw [hp, BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (by simpa [UScalarTy.numBits] using hn)).symm

/-! ### Item 5: what the accessors return on the table's entries -/

theorem entry_used_entryOf (a : huffman.Alphabet) (s len : Nat) (hs : s < 288) (hl : len ≤ 15) :
    huffman.entry_used (entryOf a s len) = ok ⟨BitVec.ofNat _ len⟩ := by
  apply eq_u32_of_spec _ (by omega)
  apply WP.spec_mono (used_spec _); intro r hr
  rw [hr, entryOf_val a s len hs (by omega)]
  have := entN_mod a s len hs (by omega); omega

theorem entry_is_literal_literals (s len : Nat) (hs : s < 288) (hl : len ≤ 15) :
    huffman.entry_is_literal (entryOf .Literals s len) = ok (decide (s < 256)) := by
  apply eq_of_spec; apply WP.spec_mono (lit_spec _); intro r hr
  rw [hr, entryOf_val _ s len hs (by omega)]
  exact decide_eq_decide.mpr (lit_facts s hs len (by omega)).2.2.2

theorem entry_is_literal_distances (s len : Nat) (hs : s < 32) (hl : len ≤ 15) :
    huffman.entry_is_literal (entryOf .Distances s len) = ok false := by
  apply eq_of_spec; apply WP.spec_mono (lit_spec _); intro r hr
  rw [hr, entryOf_val _ s len (by omega) (by omega)]
  simpa using (dist_facts s (by omega) len (by omega)).2.2.2.1

theorem entry_byte_literals (s len : Nat) (hs : s < 256) (hl : len ≤ 15) :
    huffman.entry_byte (entryOf .Literals s len) = ok ⟨BitVec.ofNat _ s⟩ := by
  apply eq_u8_of_spec _ (by omega)
  apply WP.spec_mono (byte_spec _); intro r hr
  rw [hr, entryOf_val _ s len (by omega) (by omega)]
  exact (lit_facts2 s (by omega) len (by omega)).2.2 hs

theorem entry_is_special_literals (s len : Nat) (hs : s < 288) (hl : len ≤ 15) :
    huffman.entry_is_special (entryOf .Literals s len) = ok (decide (s = 256 ∨ 286 ≤ s)) := by
  apply eq_of_spec; apply WP.spec_mono (special_spec _); intro r hr
  rw [hr, entryOf_val _ s len hs (by omega)]
  exact decide_eq_decide.mpr (lit_facts2 s hs len (by omega)).1

theorem entry_is_special_distances (s len : Nat) (hs : s < 32) (hl : len ≤ 15) :
    huffman.entry_is_special (entryOf .Distances s len) = ok (decide (30 ≤ s)) := by
  apply eq_of_spec; apply WP.spec_mono (special_spec _); intro r hr
  rw [hr, entryOf_val _ s len (by omega) (by omega)]
  exact decide_eq_decide.mpr (dist_facts s (by omega) len (by omega)).2.2.2.2.1

theorem entry_ends_block_literals (s len : Nat) (hs : s < 288) (hl : len ≤ 15) :
    huffman.entry_ends_block (entryOf .Literals s len) = ok (decide (s = 256)) := by
  apply eq_of_spec; apply WP.spec_mono (ends_spec _); intro r hr
  rw [hr, entryOf_val _ s len hs (by omega)]
  exact decide_eq_decide.mpr (lit_facts2 s hs len (by omega)).2.1

theorem entry_ends_block_distances (s len : Nat) (hs : s < 32) (hl : len ≤ 15) :
    huffman.entry_ends_block (entryOf .Distances s len) = ok false := by
  apply eq_of_spec; apply WP.spec_mono (ends_spec _); intro r hr
  rw [hr, entryOf_val _ s len (by omega) (by omega)]
  have := (dist_facts s (by omega) len (by omega)).2.2.2.2.2.1
  simp only [decide_eq_false_iff_not]; omega

theorem entry_extra_literals (s len : Nat) (hs : 257 ≤ s ∧ s < 286) (hl : len ≤ 15) :
    huffman.entry_extra (entryOf .Literals s len) = ok ⟨BitVec.ofNat _ lengthExtra[s - 257]!⟩ := by
  have hx := (lit_facts3 s (by omega) len (by omega) hs).1
  apply eq_u32_of_spec _ (by have := lext_lt (s - 257) (by omega); omega)
  apply WP.spec_mono (extra_spec _); intro r hr
  rw [hr, entryOf_val _ s len (by omega) (by omega), hx]

theorem entry_base_literals (s len : Nat) (hs : 257 ≤ s ∧ s < 286) (hl : len ≤ 15) :
    huffman.entry_base (entryOf .Literals s len) = ok ⟨BitVec.ofNat _ lengthBase[s - 257]!⟩ := by
  have hx := (lit_facts3 s (by omega) len (by omega) hs).2
  apply eq_u32_of_spec _ (by have := lbase_lt (s - 257) (by omega); omega)
  apply WP.spec_mono (base_spec _); intro r hr
  rw [hr, entryOf_val _ s len (by omega) (by omega), hx]

theorem entry_extra_distances (s len : Nat) (hs : s < 30) (hl : len ≤ 15) :
    huffman.entry_extra (entryOf .Distances s len) = ok ⟨BitVec.ofNat _ distanceExtra[s]!⟩ := by
  have hx := ((dist_facts s (by omega) len (by omega)).2.2.2.2.2.2 hs).1
  apply eq_u32_of_spec _ (by have := dext_lt s hs; omega)
  apply WP.spec_mono (extra_spec _); intro r hr
  rw [hr, entryOf_val _ s len (by omega) (by omega), hx]

theorem entry_base_distances (s len : Nat) (hs : s < 30) (hl : len ≤ 15) :
    huffman.entry_base (entryOf .Distances s len) = ok ⟨BitVec.ofNat _ distanceBase[s]!⟩ := by
  have hx := ((dist_facts s (by omega) len (by omega)).2.2.2.2.2.2 hs).2
  apply eq_u32_of_spec _ (by have := dbase_lt s hs; omega)
  apply WP.spec_mono (base_spec _); intro r hr
  rw [hr, entryOf_val _ s len (by omega) (by omega), hx]

theorem entry_used_walk : huffman.entry_used walkEntry = ok ⟨BitVec.ofNat _ 0⟩ := by
  apply eq_u32_of_spec _ (by omega)
  apply WP.spec_mono (used_spec _); intro r hr
  rw [hr, walkEntry_val]

theorem entry_is_literal_walk : huffman.entry_is_literal walkEntry = ok false := by
  apply eq_of_spec; apply WP.spec_mono (lit_spec _); intro r hr
  rw [hr, walkEntry_val]; decide

theorem wrapping_shr_val (hold : Std.U64) (e : Std.U32) :
    (core.num.U64.wrapping_shr hold e).val = hold.val >>> (e.val % 64) := by
  simp only [core.num.U64.wrapping_shr, UScalar.wrapping_shr, UScalar.val, BitVec.toNat_ushiftRight]
  rfl

theorem wrapping_shr_entryOf (hold : Std.U64) (a : huffman.Alphabet) (s len : Nat) (hs : s < 288)
    (hl : len ≤ 15) : (core.num.U64.wrapping_shr hold (entryOf a s len)).val = hold.val >>> len := by
  rw [wrapping_shr_val, entryOf_val a s len hs (by omega), entN_mod a s len hs (by omega)]

theorem wrapping_shr_walk (hold : Std.U64) :
    (core.num.U64.wrapping_shr hold walkEntry).val = hold.val := by
  rw [wrapping_shr_val, walkEntry_val]; rfl

end

section
open ControlFlow
/-! ## Decoding from tables that hold a code -/

theorem filter_split (l : List Nat) (n : Nat) :
    (l.filter (fun x => decide (0 < x ∧ x < n + 1))).length =
      (l.filter (fun x => decide (0 < x ∧ x < n))).length +
        (if n = 0 then 0 else (l.filter (· = n)).length) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [← List.countP_eq_length_filter, List.countP_cons] at ih ⊢
    rw [ih]; clear ih
    by_cases h4 : n = 0
    · subst h4; simp; omega
    · by_cases h3 : x = n <;> by_cases h2 : 0 < x ∧ x < n <;> simp_all <;> split_ifs <;> omega

theorem idx_filter (L : _root_.Array Nat) (n : Nat) :
    idx L n = (L.toList.filter (fun x => decide (0 < x ∧ x < n))).length := by
  induction n with
  | zero => simp [idx]
  | succ n ih =>
    rw [idx_succ, ih, filter_split]
    by_cases h : n = 0
    · subst h; simp [blCount]
    · rw [if_neg h, blCount, if_neg h]

theorem idx_le_size (L : _root_.Array Nat) (n : Nat) : idx L n ≤ L.size := by
  rw [idx_filter]; exact (List.length_filter_le _ _).trans (by simp)

theorem idx_cnt_le (L : _root_.Array Nat) (l : Nat) (hl : 0 < l) : idx L l + cnt L l ≤ L.size := by
  have := idx_succ L l; rw [blCount_eq L l hl] at this
  have := idx_le_size L (l + 1); omega

/-- The tables `h` hold the canonical code of the lengths `L`, apart from the fast table. -/
def Tab (h : huffman.Huffman) (L : _root_.Array Nat) : Prop :=
  h.longest.val = longestOf L ∧ (0 < longestOf L →
  (∀ l, 1 ≤ l → l ≤ 15 → (h.counts.val[l]!).val = cnt L l ∧ (h.firsts.val[l]!).val = nextCode L l ∧
    (h.offsets.val[l]!).val = idx L l) ∧
  (∀ l r, 1 ≤ l → l ≤ 15 → r < cnt L l →
    (h.symbols.val[idx L l + r]!).val = (symbolsOf L)[idx L l + r]!))

/-- How many lengths an inclusive range of lengths has handed out. -/
def itN (r : core.ops.range.RangeInclusive Std.U32) : Nat :=
  if r.exhausted then r.«end».val else r.start.val - 1

theorem or_lt2 (x b : Nat) (hb : b < 2) : 2 * x ||| b = 2 * x + b := by
  have := or_bit x b; rwa [Nat.and_one_is_mod, Nat.mod_eq_of_lt hb] at this

theorem u64_ext' (x y : Std.U64) (h : x.val = y.val) : x = y := by
  cases x; cases y; simp only [UScalar.val] at h; congr; exact BitVec.eq_of_toNat_eq h

theorem bit_val (hold : Std.U64) (n : Std.U32) (i2 : Std.U64) (hi : i2.val = hold.val >>> n.val) :
    (core.convert.num.FromU32Bool.from ((i2 &&& 1#u64) != 0#u64)).val = (hold.val >>> n.val) % 2 := by
  have h2 : (i2 &&& 1#u64).val = (hold.val >>> n.val) % 2 := by
    rw [UScalar.val_and, hi]; simp
  by_cases h : (hold.val >>> n.val) % 2 = 0
  · have : (i2 &&& 1#u64) = 0#u64 := u64_ext' _ _ (by rw [h2, h]; rfl)
    simp [this, core.convert.num.FromU32Bool.from, h]
  · have : (i2 &&& 1#u64) ≠ 0#u64 := fun e => h (by rw [← h2, e]; rfl)
    simp [this, core.convert.num.FromU32Bool.from]; omega

@[step]
theorem lift_bool_u32 (b : Bool) :
    lift (core.convert.num.FromU32Bool.from b) ⦃ r => r.val = if b then 1 else 0 ⦄ := by
  simp only [lift, WP.spec_ok, core.convert.num.FromU32Bool.from]; split <;> rfl

@[step]
theorem lift_u32_u16 (x : Std.U16) :
    lift (core.convert.num.FromU32U16.from x) ⦃ r => r.val = x.val ⦄ := by
  simp only [lift, WP.spec_ok, core.convert.num.FromU32U16.from_val_eq]

theorem it_step (it it' : core.ops.range.RangeInclusive Std.U32) (o : Option Std.U32)
    (hs : it.exhausted = false → 1 ≤ it.start.val)
    (hp : if it.exhausted = true ∨ it.«end».val < it.start.val then o = none ∧ it' = it
      else if it.start.val < it.«end».val then
        o = some it.start ∧ it'.start.val = it.start.val + 1 ∧ it'.«end» = it.«end» ∧ it'.exhausted = false
      else o = some it.start ∧ it'.start = it.start ∧ it'.«end» = it.«end» ∧ it'.exhausted = true) :
    (o = none ∧ it.«end».val ≤ itN it) ∨
    (∃ l : Std.U32, o = some l ∧ l.val = itN it + 1 ∧ l.val ≤ it.«end».val ∧ it'.«end» = it.«end» ∧
      itN it' = l.val ∧ (it'.exhausted = false → 1 ≤ it'.start.val ∧ it'.start.val ≤ it'.«end».val)) := by
  unfold itN
  split at hp
  · rename_i hc
    left; refine ⟨hp.1, ?_⟩
    rcases hc with hc | hc
    · simp [hc]
    · cases he : it.exhausted
      · have := hs he; simp; omega
      · simp
  · rename_i hc
    have he : it.exhausted = false := by simp at hc; exact hc.1
    have h1 := hs he
    right
    split at hp
    · obtain ⟨ho, h2, h3, h4⟩ := hp
      refine ⟨it.start, ho, by simp [he]; omega, by omega, h3, by simp [h4, h2], fun _ => ⟨by omega, by rw [h3]; omega⟩⟩
    · obtain ⟨ho, h2, h3, h4⟩ := hp
      refine ⟨it.start, ho, by simp [he]; omega, by simp at hc; omega, h3, by simp [h4, h3]; simp at hc; omega,
        fun h => by simp [h4] at h⟩

theorem dec_none (c : Code) (hold bits n : Nat) (hn : max c.longest 1 ≤ n)
    (hno : ∀ k < n, ¬ hit c hold k) (hb : n ≤ bits) :
    decodedOf c hold bits = .Invalid ⟨BitVec.ofNat _ (max c.longest 1)⟩ := by
  have hf : find c hold = none := by
    rw [find_fm, fm_none]; intro m hm; exact hno m (by omega)
  simp only [decodedOf, hf]; rw [if_pos (by omega)]

theorem dec_more (c : Code) (hold bits n : Nat) (hn : n + 1 ≤ max c.longest 1)
    (hno : ∀ k < n, ¬ hit c hold k) (hb : bits ≤ n) : decodedOf c hold bits = .More := by
  unfold decodedOf
  cases hf : find c hold with
  | none => simp only []; rw [if_neg (by omega)]
  | some p =>
    obtain ⟨s, len⟩ := p
    rw [find_fm, fm_some] at hf
    obtain ⟨m, rfl, _, hh, _, _⟩ := hf
    have : n ≤ m := by
      by_contra hc; exact hno m (by omega) hh
    simp only []; rw [if_neg (by omega)]

theorem dec_hit (c : Code) (hold bits n : Nat) (hn : n < max c.longest 1)
    (hno : ∀ k < n, ¬ hit c hold k) (hh : hit c hold n) (hb : n + 1 ≤ bits) :
    decodedOf c hold bits = .Symbol ⟨BitVec.ofNat _ (symAt c hold n)⟩ ⟨BitVec.ofNat _ (n + 1)⟩ := by
  have hf : find c hold = some (symAt c hold n, n + 1) := by
    rw [find_fm, fm_some]; exact ⟨n, rfl, hn, hh, hno, rfl⟩
  simp only [decodedOf, hf]; rw [if_pos hb]

theorem u16_ext (x y : Std.U16) (h : x.val = y.val) : x = y := by
  cases x; cases y; simp only [UScalar.val] at h; congr; exact BitVec.eq_of_toNat_eq h

theorem ofNat_val16 (n : Nat) (h : n < 2 ^ 16) : (⟨BitVec.ofNat _ n⟩ : Std.U16).val = n := by
  simp only [UScalar.val, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by simpa [UScalarTy.numBits] using h)

theorem cnt_le (L : _root_.Array Nat) (l : Nat) : cnt L l ≤ L.size := by
  unfold cnt; exact (List.length_filter_le _ _).trans (by simp)

theorem gE {α : Type _} [Inhabited α] (l : List α) (i : Nat) (h : i < l.length) : l[i] = l[i]! :=
  (getElem!_pos l i h).symm

theorem u32_max : U32.max = 4294967295 := by simp [U32.max, U32.numBits]

theorem bit_u64 (i3 : Std.U64) (b : Nat) (h3 : i3.val = b % 2) :
    (if (i3 != 0#u64) = true then 1 else 0) = b % 2 := by
  by_cases hz : b % 2 = 0
  · have : i3 = 0#u64 := u64_ext' _ _ (by rw [h3, hz]; rfl)
    simp [this, hz]
  · have : i3 ≠ 0#u64 := fun e => hz (by rw [← h3, e]; rfl)
    simp [this]; omega

section Walk
variable (L : _root_.Array Nat) (h15 : ∀ x ∈ L.toList, x ≤ 15) (hK : K L 15 ≤ 2 ^ 15)
  (hsz : L.size ≤ 288)

/-- The walk's state after `n` lengths without a match. -/
def WInv (h : huffman.Huffman) (hold : Std.U64) (bits : Std.U32)
    (x : core.ops.range.RangeInclusive Std.U32 × Std.U32 × Std.U32 × Std.U32) : Prop :=
  let n := itN x.1
  x.1.«end» = h.longest ∧ (x.1.exhausted = false → 1 ≤ x.1.start.val ∧ x.1.start.val ≤ x.1.«end».val) ∧
  n ≤ longestOf L ∧ n ≤ bits.val ∧ (∀ k < n, ¬ hit (codeOf L) hold.val k) ∧
  x.2.1.val = 2 * msbFirst n hold.val ∧ x.2.2.1.val = fi (codeOf L) n ∧ x.2.2.2.val = ii (codeOf L) n

include h15 hK hsz in
theorem walk_loop_spec (h : huffman.Huffman) (ht : Tab h L) (hpos : 0 < longestOf L)
    (hold : Std.U64) (bits : Std.U32)
    (iter : core.ops.range.RangeInclusive Std.U32) (code first pos : Std.U32)
    (hinv : WInv L h hold bits (iter, code, first, pos)) :
    huffman.Huffman.walk_loop iter h.counts h.symbols h.longest hold bits code first pos ⦃ r =>
      r = decodedOf (codeOf L) hold.val bits.val ⦄ := by
  unfold huffman.Huffman.walk_loop
  refine loop_run _ (fun x : core.ops.range.RangeInclusive Std.U32 × Std.U32 × Std.U32 × Std.U32 =>
      longestOf L + 1 - itN x.1)
    (WInv L h hold bits) (fun _ r => r = decodedOf (codeOf L) hold.val bits.val) ?_
    (iter, code, first, pos) hinv
  rintro ⟨it, code, first, pos⟩ ⟨hend, hst, hnl, hnb, hno, hcode, hfirst, hat⟩
  dsimp only at hend hst hnl hnb hno hcode hfirst hat ⊢
  obtain ⟨hlong, htab'⟩ := ht
  obtain ⟨htab, hsym⟩ := htab' hpos
  unfold huffman.Huffman.walk_loop.body
  step as ⟨o, it', hp⟩
  rcases it_step it it' o (fun h => (hst h).1) hp with ⟨rfl, hle⟩ | ⟨l, rfl, hl, hle, hend', hn', hst'⟩
  · simp only [WP.spec_ok, Steps]
    have hn : longestOf L ≤ itN it := by rw [hend, hlong] at hle; exact hle
    rw [dec_none (codeOf L) _ _ (itN it) (by rw [longest_codeOf]; omega) hno hnb]
    congr 1; apply u32_ext; rw [longest_codeOf, ofNat_val32 _ (by have := (longestOf_spec L h15).1; omega),
      hlong]; omega
  · have hl15 := (longestOf_spec L h15).1
    have hn15 : itN it + 1 ≤ 15 := by
      have : l.val ≤ h.longest.val := by rw [← hend]; exact hle
      omega
    obtain ⟨hc, hf, ho⟩ := htab (itN it + 1) (by omega) hn15
    have hfi : fi (codeOf L) (itN it) = nextCode L (itN it + 1) := fi_codeOf L h15 _
    have hii : ii (codeOf L) (itN it) = idx L (itN it + 1) := ii_codeOf L h15 _
    have hcnt : (codeOf L).counts[itN it + 1]! = cnt L (itN it + 1) := counts_codeOf L h15 _
    have hKn : K L (itN it) ≤ 2 ^ (itN it) := K_le L _ 15 (by omega) hK
    have hnc := nextCode_succ_K L (itN it)
    have hpow : 2 ^ (itN it) ≤ 2 ^ 14 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hmsb := msbFirst_lt (itN it + 1) hold.val
    have hpow2 : 2 ^ (itN it + 1) = 2 * 2 ^ (itN it) := by rw [Nat.pow_succ]; ring
    have hcl := idx_cnt_le L (itN it + 1) (by omega)
    have hmax : max (codeOf L).longest 1 = longestOf L := by rw [longest_codeOf]; omega
    have hlv : l.val ≤ longestOf L := by
      have : l.val ≤ h.longest.val := by rw [← hend]; exact hle
      omega
    simp only []
    split
    · rename_i hgt
      have hgt' : bits.val < l.val := hgt
      simp only [WP.spec_ok, Steps]
      exact (dec_more (codeOf L) _ _ (itN it) (by rw [hmax]; omega) hno (by omega)).symm
    · rename_i hgt
      have hgt' : ¬ bits.val < l.val := hgt
      have hbits : itN it + 1 ≤ bits.val := by omega
      step*
      all_goals
        have e4 : i4.val = (hold.val >>> itN it) % 2 := by
          rw [i4_post]; apply bit_u64
          rw [i3_post, UScalar.val_and, i2_post, i1_post, hl]; simp
        have ec : code1.val = msbFirst (itN it + 1) hold.val := by
          rw [code1_post, UScalar.val_or, hcode, e4, or_lt2 _ _ (Nat.mod_lt _ (by omega)), msbFirst_succ]
        have e6 : count.val = cnt L (itN it + 1) := by
          rw [count_post, i6_post, gE]; simp only [i5_post, hl]; exact hc
        have hge := ge_first L h15 hold.val (itN it) hno
        rw [← hfi] at hge
        have hp := idx_le_size L (itN it + 1)
      · rw [u32_max, hfirst, e6]; rw [hfi]; omega
      · rw [u32_max, hat, ec, hii]; omega
      · rw [i8_post, ec, hfirst]; omega
      · have hlt : code1.val < i7.val := by assumption
        rw [i10_post, i9_post, i8_post, hat, ec, hfirst, hii]
        rw [i7_post, ec, hfirst, e6, hfi] at hlt
        simp; omega
      · have hlt : code1.val < i7.val := by assumption
        rw [i7_post, ec, hfirst, e6, hfi] at hlt
        simp only [WP.spec_ok, Steps]
        have hhit : hit (codeOf L) hold.val (itN it) := by
          show _ < _; rw [hfi, hcnt]; omega
        rw [dec_hit (codeOf L) _ _ (itN it) (by rw [hmax]; omega) hno hhit hbits]
        have hr : msbFirst (itN it + 1) hold.val - nextCode L (itN it + 1) < cnt L (itN it + 1) := by omega
        have hs := hsym (itN it + 1) _ (by omega) hn15 hr
        have h11 : i11.val = symAt (codeOf L) hold.val (itN it) := by
          rw [i11_post, gE]
          have : i10.val = idx L (itN it + 1) +
              (msbFirst (itN it + 1) hold.val - nextCode L (itN it + 1)) := by
            rw [i10_post, i9_post, i8_post, hat, ec, hfirst, hii, hfi]; omega
          rw [this, hs, symAt, hii, hfi]; rfl
        congr 1
        · apply u16_ext; rw [h11, ofNat_val16 _ (by rw [← h11]; exact i11.hBounds)]
        · apply u32_ext; rw [ofNat_val32 _ (by omega), hl]
      · rw [u32_max, hat, e6, hii]; omega
      · have hlt : ¬ code1.val < i7.val := by assumption
        rw [i7_post, ec, hfirst, e6, hfi] at hlt
        simp only [Steps]
        refine ⟨⟨by rw [hend', hend], hst', by rw [hn']; omega, by rw [hn']; omega, ?_, ?_, ?_, ?_⟩,
          by rw [hn']; omega, fun r hr => hr⟩
        · rw [hn', hl]; intro k hk
          by_cases hkn : k = itN it
          · subst hkn; show ¬ _ < _; rw [hfi, hcnt]; omega
          · exact hno k (by omega)
        · rw [hn', hl, code2_post, ec, Nat.shiftLeft_eq, u32_size]; omega
        · rw [hn', hl, first1_post, i7_post, hfirst, e6, Nat.shiftLeft_eq, u32_size]
          show _ = (fi (codeOf L) (itN it) + (codeOf L).counts[itN it + 1]!) * 2
          rw [hcnt, hfi]; omega
        · rw [hn', hl, at1_post, hat, e6]
          show _ = ii (codeOf L) (itN it) + (codeOf L).counts[itN it + 1]!
          rw [hcnt]

include h15 hK hsz in
theorem walk_spec (h : huffman.Huffman) (ht : Tab h L) (hold : Std.U64) (bits : Std.U32) :
    huffman.Huffman.walk h hold bits ⦃ r => r = decodedOf (codeOf L) hold.val bits.val ⦄ := by
  unfold huffman.Huffman.walk
  have hlong := ht.1
  split
  · rename_i h0
    have h0' : longestOf L = 0 := by rw [← hlong, h0]; rfl
    have hno : ∀ k < 1, ¬ hit (codeOf L) hold.val k := by
      intro k hk; rw [hit_codeOf L h15, K_of_longest_zero L h15 h0']; omega
    have hm : max (codeOf L).longest 1 = 1 := by rw [longest_codeOf, h0']; rfl
    split
    · rename_i hb
      have hb' : 1 ≤ bits.val := hb
      simp only [WP.spec_ok]
      rw [dec_none (codeOf L) _ _ 1 (by omega) hno hb', hm]; rfl
    · rename_i hb
      have hb' : ¬ 1 ≤ bits.val := hb
      simp only [WP.spec_ok]
      exact (dec_more (codeOf L) _ _ 0 (by omega) (by intro k hk; omega) (by omega)).symm
  · rename_i h0
    have h0' : h.longest.val ≠ 0 := fun e => h0 (u32_ext _ _ (by rw [e]; rfl))
    step*
    apply walk_loop_spec L h15 hK hsz h ht (by omega)
    have h1 : iter.start.val = 1 := by rw [iter_post]; rfl
    refine ⟨iter_post1, fun _ => ⟨by rw [h1], by rw [h1, iter_post1]; omega⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [itN, «Bool.false_post», h1] <;> simp [msbFirst_zero, fi, ii]

/-- The walk past the fast table's ten bits. -/
def WLInv (h : huffman.Huffman) (hold : Std.U64)
    (x : core.ops.range.RangeInclusive Std.U32 × Std.U32) : Prop :=
  x.1.«end» = h.longest ∧ (x.1.exhausted = false → 1 ≤ x.1.start.val) ∧ 10 ≤ itN x.1 ∧
  (∀ k < itN x.1, ¬ hit (codeOf L) hold.val k) ∧ x.2.val = msbFirst (itN x.1) hold.val

/-- What `walk_long` finds. -/
def longOf (code : Code) (hold : Nat) : Option (Std.U16 × Std.U32) :=
  (find code hold).map fun p => (⟨BitVec.ofNat _ p.1⟩, ⟨BitVec.ofNat _ p.2⟩)

include h15 hK hsz in
theorem walk_long_loop_spec (h : huffman.Huffman) (ht : Tab h L) (hold : Std.U64)
    (iter : core.ops.range.RangeInclusive Std.U32) (code : Std.U32)
    (hinv : WLInv L h hold (iter, code)) :
    huffman.Huffman.walk_long_loop iter h.counts h.firsts h.offsets h.symbols hold code ⦃ r =>
      r = longOf (codeOf L) hold.val ⦄ := by
  unfold huffman.Huffman.walk_long_loop
  refine loop_run _ (fun x : core.ops.range.RangeInclusive Std.U32 × Std.U32 => 16 - itN x.1)
    (WLInv L h hold) (fun _ r => r = longOf (codeOf L) hold.val) ?_ (iter, code) hinv
  rintro ⟨it, code⟩ ⟨hend, hst, h10, hno, hcode⟩
  dsimp only at hend hst h10 hno hcode ⊢
  obtain ⟨hlong, htab'⟩ := ht
  have hl15 := (longestOf_spec L h15).1
  unfold huffman.Huffman.walk_long_loop.body
  step as ⟨o, it', hp⟩
  rcases it_step it it' o hst hp with ⟨rfl, hle⟩ | ⟨l, rfl, hl, hle, hend', hn', hst'⟩
  · simp only [WP.spec_ok, Steps]
    have hn : longestOf L ≤ itN it := by rw [hend, hlong] at hle; exact hle
    have hf : find (codeOf L) hold.val = none := by
      rw [find_fm, fm_none]; intro m hm; rw [longest_codeOf] at hm; exact hno m (by omega)
    simp [longOf, hf]
  · have hn15 : itN it + 1 ≤ 15 := by
      have : l.val ≤ h.longest.val := by rw [← hend]; exact hle
      omega
    have hlv : l.val ≤ longestOf L := by
      have : l.val ≤ h.longest.val := by rw [← hend]; exact hle
      omega
    obtain ⟨htab, hsym⟩ := htab' (by omega)
    obtain ⟨hc, hf, ho⟩ := htab (itN it + 1) (by omega) hn15
    have hfi : fi (codeOf L) (itN it) = nextCode L (itN it + 1) := fi_codeOf L h15 _
    have hii : ii (codeOf L) (itN it) = idx L (itN it + 1) := ii_codeOf L h15 _
    have hcnt : (codeOf L).counts[itN it + 1]! = cnt L (itN it + 1) := counts_codeOf L h15 _
    have hmsb := msbFirst_lt (itN it + 1) hold.val
    have hmsb0 := msbFirst_lt (itN it) hold.val
    have hpw : 2 ^ (itN it + 1) ≤ 2 ^ 15 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpow2 : 2 ^ (itN it + 1) = 2 * 2 ^ (itN it) := by rw [Nat.pow_succ]; ring
    have hcl := idx_cnt_le L (itN it + 1) (by omega)
    have hmax : max (codeOf L).longest 1 = longestOf L := by rw [longest_codeOf]; omega
    have hge := ge_first L h15 hold.val (itN it) hno
    simp only []
    step*
    all_goals
      have e4 : i4.val = (hold.val >>> itN it) % 2 := by
        rw [i4_post]; apply bit_u64
        rw [i3_post, UScalar.val_and, i2_post, i1_post, hl]; simp
      have ec : code1.val = msbFirst (itN it + 1) hold.val := by
        have : i.val = 2 * msbFirst (itN it) hold.val := by
          rw [i_post, hcode, Nat.shiftLeft_eq, u32_size]; omega
        rw [code1_post, UScalar.val_or, this, e4, or_lt2 _ _ (Nat.mod_lt _ (by omega)), msbFirst_succ]
      have e6 : i6.val = nextCode L (itN it + 1) := by
        rw [i6_post, gE]; simp only [i5_post, hl]; exact hf
      have ed : delta.val = msbFirst (itN it + 1) hold.val - nextCode L (itN it + 1) := by
        rw [delta_post, core.num.U32.wrapping_sub_val_eq, ec, e6]
        have : UScalar.size .U32 = 4294967296 := by
          first | rfl | simp [UScalar.size_def, UScalarTy.numBits] | (simp; exact u32_size)
        rw [this]; omega
      have e8 : i8.val = cnt L (itN it + 1) := by
        rw [i8_post, i7_post, gE]; simp only [i5_post, hl]; exact hc
      have hp := idx_le_size L (itN it + 1)
    · have e10 : i10.val = idx L (itN it + 1) := by
        rw [i10_post, i9_post, gE]; simp only [i5_post, hl]; exact ho
      rw [u32_max, e10, ed]; omega
    · have e10 : i10.val = idx L (itN it + 1) := by
        rw [i10_post, i9_post, gE]; simp only [i5_post, hl]; exact ho
      have hlt : delta.val < i8.val := by assumption
      rw [ed, e8] at hlt
      rw [i11_post, at_post, e10, ed]; simp; omega
    · have e10 : i10.val = idx L (itN it + 1) := by
        rw [i10_post, i9_post, gE]; simp only [i5_post, hl]; exact ho
      have hlt : delta.val < i8.val := by assumption
      rw [ed, e8] at hlt
      simp only [WP.spec_ok, Steps]
      have hhit : hit (codeOf L) hold.val (itN it) := by
        show _ < _; rw [hfi, hcnt]; omega
      have hfd : find (codeOf L) hold.val = some (symAt (codeOf L) hold.val (itN it), itN it + 1) := by
        rw [find_fm, fm_some]; exact ⟨itN it, rfl, by rw [hmax]; omega, hhit, hno, rfl⟩
      have hr : msbFirst (itN it + 1) hold.val - nextCode L (itN it + 1) < cnt L (itN it + 1) := by omega
      have hs := hsym (itN it + 1) _ (by omega) hn15 hr
      have h12 : i12.val = symAt (codeOf L) hold.val (itN it) := by
        rw [i12_post, gE]
        have : i11.val = idx L (itN it + 1) +
            (msbFirst (itN it + 1) hold.val - nextCode L (itN it + 1)) := by
          rw [i11_post, at_post, e10, ed]
        rw [this, hs, symAt, hii, hfi]; rfl
      simp only [longOf, hfd, Option.map_some]
      congr 2
      · apply u16_ext; rw [h12, ofNat_val16 _ (by rw [← h12]; exact i12.hBounds)]
      · apply u32_ext; rw [ofNat_val32 _ (by omega), hl]
    · have hlt : ¬ delta.val < i8.val := by assumption
      rw [ed, e8] at hlt
      simp only [Steps]
      refine ⟨⟨by rw [hend', hend], fun he => (hst' he).1, by rw [hn']; omega, ?_, ?_⟩,
        by rw [hn']; omega, fun r hr => hr⟩
      · rw [hn', hl]; intro k hk
        by_cases hkn : k = itN it
        · subst hkn; show ¬ _ < _; rw [hfi, hcnt]; omega
        · exact hno k (by omega)
      · rw [hn', hl, ec]

end Walk

end

section
open ControlFlow
/-! ## `decode`, `entry` and `fast_entry` on tables that hold a code -/

theorem alph_eq_dist (a : huffman.Alphabet) :
    huffman.Alphabet.Insts.CoreCmpPartialEqAlphabet.eq a .Distances =
      ok (match a with | .Distances => true | _ => false) := by
  cases a <;> simp [huffman.Alphabet.Insts.CoreCmpPartialEqAlphabet.eq, read_discriminant,
    huffman.Alphabet.read_discriminant] <;> decide

@[step]
theorem reverse_spec (x : Std.U32) : core.num.U32.reverse_bits x ⦃ r => r.val = msbFirst 32 x.val ⦄ := by
  simp only [core.num.U32.reverse_bits, WP.spec_ok]
  rw [ofNat_val32 _ (by rw [reverseBits_eq]; exact msbFirst_lt _ _), reverseBits_eq]

theorem entN_mod' (a : huffman.Alphabet) (s len : Nat) (hs : s < 288) (hl : len < 16) :
    entN a s len % 16 = len := by
  have := entN_mod a s len hs hl
  omega

theorem fastOf_cases (c : Code) (a : huffman.Alphabet) (p : Nat) :
    fastOf c a p = walkEntry ∨
      ∃ s len, find c p = some (s, len) ∧ len ≤ 10 ∧ fastOf c a p = entryOf a s len := by
  unfold fastOf
  cases hf : find c p with
  | none => left; rfl
  | some q =>
    obtain ⟨s, len⟩ := q
    by_cases hl : len ≤ 10
    · right; exact ⟨s, len, rfl, hl, by simp [hl]⟩
    · left; simp [hl]

section Lengths
variable (L : _root_.Array Nat) (h15 : ∀ x ∈ L.toList, x ≤ 15) (hK : K L 15 ≤ 2 ^ 15)
  (hsz : L.size ≤ 288)

include h15 in
theorem no_hit_beyond (hold : Nat) (h : ∀ k < max (longestOf L) 1, ¬ hit (codeOf L) hold k) :
    ∀ k, ¬ hit (codeOf L) hold k := by
  have hsp := longestOf_spec L h15
  intro k
  induction k with
  | zero => exact h 0 (by omega)
  | succ j ih =>
    by_cases hj : j + 1 < max (longestOf L) 1
    · exact h _ hj
    · have h1 : ¬ msbFirst (j + 1) hold < fi (codeOf L) j + (codeOf L).counts[j + 1]! := ih
      have h0 : (codeOf L).counts[j + 2]! = 0 := by
        rw [counts_codeOf L h15]; exact hsp.2.1 _ (by omega) (by omega)
      show ¬ msbFirst (j + 2) hold < fi (codeOf L) (j + 1) + (codeOf L).counts[j + 1 + 1]!
      rw [h0, msbFirst_succ]; show ¬ _ < (fi (codeOf L) j + (codeOf L).counts[j + 1]!) * 2 + 0
      omega

include h15 hK hsz in
theorem walk_long_spec (h : huffman.Huffman) (ht : Tab h L) (hold : Std.U64)
    (hno : ∀ k < 10, ¬ hit (codeOf L) hold.val k) :
    huffman.Huffman.walk_long h hold ⦃ r => r = longOf (codeOf L) hold.val ⦄ := by
  unfold huffman.Huffman.walk_long
  have hf : huffman.FAST_BITS.val = 10 := by simp [huffman.FAST_BITS]
  step*
  apply walk_long_loop_spec L h15 hK hsz h ht
  have h4 : i4.val = huffman.FAST_BITS.val + 1 := by assumption
  have hs : iter.start.val = 11 := by rw [i4_post, h4, hf]
  have hn : itN iter = 10 := by simp only [itN, «Bool.false_post», hs]; rfl
  have hi : i.val = 1024 := by
    rw [i_post, hf]; simp [U64.size, U64.numBits]
  have hp : «prefix».val = hold.val % 1024 := by
    rw [prefix_post, r_post]; simp only [core.result.Result.unwrap_or]
    rw [cast_u32 _ (by rw [i1_post, hi]; omega), i1_post, hi]
  unfold WLInv; dsimp only
  refine ⟨iter_post, fun _ => by omega, by omega, by rw [hn]; exact hno, ?_⟩
  rw [hn, code_post, i2_post, i3_post, hf, hp]
  rw [show UScalarTy.U32.numBits - 10 = 32 - 10 from rfl, reverse_shift _ 10 (by omega)]
  exact msbFirst_mod 10 10 hold.val (le_refl _)

include h15 hK hsz in
theorem decode_spec (h : huffman.Huffman) (a : huffman.Alphabet) (slots : Nat)
    (ha : h.alphabet = a) (ht : Tab h L)
    (hfast : ∀ p < slots, h.fast.val[p]! = fastOf (codeOf L) a p)
    (hold : Std.U64) (bits : Std.U32) (hh : hold.val % 1024 < slots) :
    h.decode hold bits ⦃ r => r = decodedOf (codeOf L) hold.val bits.val ⦄ := by
  unfold huffman.Huffman.decode
  have hm : huffman.ENTRY_LENGTH_MASK.val = 15 := by simp [huffman.ENTRY_LENGTH_MASK]
  step as ⟨i, hi⟩
  step as ⟨e, he⟩
  step as ⟨len, hlen⟩
  step as ⟨sym, hsym⟩
  have he' : e = fastOf (codeOf L) a (hold.val % 1024) := by
    rw [he, gE]; simp only [hi]; exact hfast _ hh
  rcases fastOf_cases (codeOf L) a (hold.val % 1024) with hw | ⟨s, l, hfd, hl10, hent⟩
  · have h0 : len = 0#u32 := u32_ext _ _ (by rw [hlen, UScalar.val_and, hm, he', hw, walkEntry_val]; rfl)
    rw [h0]
    exact walk_spec L h15 hK hsz h ht hold bits
  · obtain ⟨hs, hls, hl0, _⟩ := (find_canonical_codeOf L h15 _ s l hK).mp hfd
    have hev : e.val = entN a s l := by rw [he', hent, entryOf_val a s l (by omega) (by omega)]
    have hlv : len.val = l := by
      rw [hlen, UScalar.val_and, hm, hev, and15]; have := entN_mod a s l (by omega) (by omega); omega
    have hsv : sym.val = s := by rw [hsym, hev, ha, entN_sym a s l (by omega) (by omega)]
    have hfd' : find (codeOf L) hold.val = some (s, l) := (find_mod _ _ 10 s l hl10).mp hfd
    split
    · exact walk_spec L h15 hK hsz h ht hold bits
    · split
      · rename_i hb
        have hb' : l ≤ bits.val := by rw [← hlv]; exact hb
        simp only [WP.spec_ok, decodedOf, hfd', if_pos hb']
        congr 1
        · apply u16_ext; rw [hsv, ofNat_val16 _ (by omega)]
        · apply u32_ext; rw [hlv, ofNat_val32 _ (by omega)]
      · rename_i hb
        have hb' : ¬ l ≤ bits.val := by rw [← hlv]; exact hb
        simp only [WP.spec_ok, decodedOf, hfd', if_neg hb']

theorem fm_mono (c : Code) (p n n' : Nat) (r : Nat × Nat) (h : fm c p n = some r) (hn : n ≤ n') :
    fm c p n' = some r := by
  induction n' with
  | zero => have : n = 0 := by omega
            subst this; simp [fm] at h
  | succ j ih =>
    by_cases hj : n = j + 1
    · subst hj; exact h
    · simp only [fm, ih (by omega)]

include h15 in
theorem fm10_find (p : Nat) (r : Nat × Nat) (h : fm (codeOf L) p 10 = some r) :
    find (codeOf L) p = some r := by
  rw [find_fm]
  by_cases hN : 10 ≤ max (codeOf L).longest 1
  · exact fm_mono _ _ _ _ _ h hN
  · cases hf : fm (codeOf L) p (max (codeOf L).longest 1) with
    | some q =>
      have := fm_mono _ _ _ _ _ hf (by omega : max (codeOf L).longest 1 ≤ 10)
      rw [h] at this; exact this.symm
    | none =>
      rw [fm_none] at hf
      rw [longest_codeOf] at hf
      have hall := no_hit_beyond L h15 p hf
      have : fm (codeOf L) p 10 = none := (fm_none _ _ _).mpr (fun m _ => hall m)
      rw [h] at this; cases this

include h15 hK hsz in
theorem walk_needed (a : huffman.Alphabet) (p : Nat) (hw : fastOf (codeOf L) a p = walkEntry) :
    ∀ k < 10, ¬ hit (codeOf L) p k := by
  by_contra hc
  push Not at hc
  have hnn : fm (codeOf L) p 10 ≠ none := by
    rw [ne_eq, fm_none]; push Not; exact hc
  obtain ⟨⟨s, len⟩, hs⟩ := Option.ne_none_iff_exists'.mp hnn
  have hfd := fm10_find L h15 p _ hs
  obtain ⟨m, hl, hm, -⟩ := (fm_some _ _ _ _ _).mp hs
  obtain ⟨hsl, -, hl0, -⟩ := (find_canonical_codeOf L h15 _ s len hK).mp hfd
  have hle : len ≤ 10 := by omega
  have h1 : fastOf (codeOf L) a p = entryOf a s len := by simp [fastOf, hfd, hle]
  have h2 := congrArg UScalar.val (h1.symm.trans hw)
  rw [entryOf_val a s len (by omega) (by omega), walkEntry_val] at h2
  have := entN_mod a s len (by omega) (by omega)
  omega

theorem fast_entry_spec (h : huffman.Huffman) (a : huffman.Alphabet)
    (hfast : ∀ p < 1024, h.fast.val[p]! = fastOf (codeOf L) a p) (hold : Std.U64) :
    h.fast_entry hold = ok (fastOf (codeOf L) a hold.val) := by
  apply eq_of_spec
  unfold huffman.Huffman.fast_entry
  step*
  rw [r_post, gE]; simp only [i_post]
  rw [hfast _ (Nat.mod_lt _ (by omega))]
  exact fastOf_mod (codeOf L) a hold.val 10 (le_refl _)

include h15 hK hsz in
theorem entry_spec (h : huffman.Huffman) (a : huffman.Alphabet) (ha : h.alphabet = a) (ht : Tab h L)
    (hfast : ∀ p < 1024, h.fast.val[p]! = fastOf (codeOf L) a p) (hold : Std.U64) :
    h.entry hold = ok (match find (codeOf L) hold.val with
      | some (s, len) => .Ok (entryOf a s len)
      | none => .Err (match a with
        | .Distances => .DistanceCode
        | _ => .LiteralLengthCode)) := by
  apply eq_of_spec
  unfold huffman.Huffman.entry
  rw [fast_entry_spec L h a hfast hold]
  simp only [bind_ok]
  have hm : huffman.ENTRY_LENGTH_MASK.val = 15 := by simp [huffman.ENTRY_LENGTH_MASK]
  step as ⟨i, hi⟩
  rcases fastOf_cases (codeOf L) a hold.val with hw | ⟨s, l, hfd, hl10, hent⟩
  · have h0 : i = 0#u32 := u32_ext _ _ (by rw [hi, UScalar.val_and, hm, hw, walkEntry_val]; rfl)
    rw [h0]; simp only [bne_self_eq_false, Bool.false_eq_true, if_false]
    have hno := walk_needed L h15 hK hsz a _ (by rw [fastOf_mod _ _ _ 10 (le_refl _)]; exact hw)
    have hno' : ∀ k < 10, ¬ hit (codeOf L) hold.val k := fun k hk hh =>
      hno k hk ((hit_mod _ _ 10 k hk).mpr hh)
    step with walk_long_spec L h15 hK hsz h ht hold hno' as ⟨o, ho⟩
    subst ho
    cases hf : find (codeOf L) hold.val with
    | none =>
      simp only [longOf, hf, Option.map_none]
      rw [ha]; cases a <;> simp [alph_eq_dist]
    | some q =>
      obtain ⟨s, len⟩ := q
      obtain ⟨hs, hls, hl0, _⟩ := (find_canonical_codeOf L h15 _ s len hK).mp hf
      have hl15 : len ≤ 15 := by
        have hm : L[s]! ∈ L.toList := by rw [getElem!_pos L s hs]; simp
        have := h15 _ hm
        omega
      simp only [longOf, hf, Option.map_some]
      have hsv : (⟨BitVec.ofNat _ s⟩ : Std.U16).val = s := ofNat_val16 _ (by omega)
      step with fields_spec h.alphabet ⟨BitVec.ofNat _ s⟩ (by rw [hsv]; omega) as ⟨fv, hfv⟩
      simp only [lift, bind_ok, WP.spec_ok]
      congr 1
      apply u32_ext
      rw [entryOf_val a s len (by omega) (by omega), UScalar.val_or, hfv, hsv, ha,
        ofNat_val32 _ (by omega)]
      rfl
  · obtain ⟨hs, hls, hl0, _⟩ := (find_canonical_codeOf L h15 _ s l hK).mp hfd
    have hnz : i ≠ 0#u32 := by
      intro e; have := congrArg UScalar.val e
      rw [hi, UScalar.val_and, hm, hent, entryOf_val a s l (by omega) (by omega), and15,
        entN_mod' a s l (by omega) (by omega)] at this
      simp at this; omega
    simp only [bne_iff_ne, ne_eq, hnz, not_false_eq_true, if_true, decide_true, WP.spec_ok]
    rw [hfd, hent]

def slotsOf (a : huffman.Alphabet) : Nat := match a with | .CodeLengths => 128 | _ => 1024

include h15 hK hsz in
theorem built_of_tab (h : huffman.Huffman) (a : huffman.Alphabet) (ha : h.alphabet = a) (ht : Tab h L)
    (hfast : ∀ p < slotsOf a, h.fast.val[p]! = fastOf (codeOf L) a p) : Built h (codeOf L) a := by
  have hf' : a ≠ .CodeLengths → ∀ p < 1024, h.fast.val[p]! = fastOf (codeOf L) a p := by
    intro hn; cases a
    · exact absurd rfl hn
    all_goals exact hfast
  refine ⟨ha, ?_, ?_, ?_⟩
  · intro hold bits hcl
    apply eq_of_spec
    apply decode_spec L h15 hK hsz h a (slotsOf a) ha ht hfast
    cases a
    · have := hcl rfl; simp only [slotsOf]; omega
    all_goals (simp only [slotsOf]; omega)
  · intro hn hold; exact entry_spec L h15 hK hsz h a ha ht (hf' hn) hold
  · intro hn hold; exact fast_entry_spec L h a (hf' hn) hold

end Lengths

end

section
open ControlFlow
set_option linter.deprecated false
/-! ## Placing the codes -/

theorem arr_set_get {α : Type} [Inhabited α] {n : Std.Usize} (a : Std.Array α n) (i : Std.Usize) (v : α)
    (p : Nat) (hi : i.val < a.val.length) :
    (a.set i v).val[p]! = if p = i.val then v else a.val[p]! := by
  simp only [Std.Array.set_val_eq, getElem!_def, List.getElem?_set]
  by_cases hp : p = i.val
  · subst hp; have : i.val < n.val := by simpa using hi
    simp [this]
  · simp [hp, Ne.symm hp]

def PCInv (a : Std.Array Std.U32 1024#usize) (slots at' pattern : Std.Usize) (entry : Std.U32) (rev : Nat)
    (x : Std.Array Std.U32 1024#usize × Std.Usize) : Prop :=
  x.2.val % 2 ^ at'.val = rev ∧ pattern.val ≤ x.2.val ∧ x.2.val ≤ 2048 ∧
    ∀ q < 1024, x.1.val[q]! = if q < slots.val ∧ q % 2 ^ at'.val = rev ∧ pattern.val ≤ q ∧ q < x.2.val
      then entry else a.val[q]!

def PCPost (a : Std.Array Std.U32 1024#usize) (slots at' pattern : Std.Usize) (entry : Std.U32) (rev : Nat)
    (r : Std.Array Std.U32 1024#usize) : Prop :=
  ∀ q < 1024, r.val[q]! = if q < slots.val ∧ q % 2 ^ at'.val = rev ∧ pattern.val ≤ q then entry
    else a.val[q]!

theorem place_code_loop_spec (a : Std.Array Std.U32 1024#usize) (slots at' : Std.Usize) (entry : Std.U32)
    (pattern : Std.Usize) (hs : slots.val ≤ 1024) (hat : at'.val ≤ 10) (rev : Nat) (hrev : rev < 2 ^ at'.val)
    (hp : pattern.val % 2 ^ at'.val = rev) (hpr : pattern.val = rev) :
    huffman.Huffman.place_code_loop a slots at' entry pattern ⦃ r => PCPost a slots at' pattern entry rev r ⦄ := by
  unfold huffman.Huffman.place_code_loop
  have h0 : PCInv a slots at' pattern entry rev (a, pattern) := by
    refine ⟨hp, le_refl _, ?_, ?_⟩
    · have : 2 ^ at'.val ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) hat
      have e : (2 : Nat) ^ 10 = 1024 := by norm_num
      dsimp only; omega
    · intro q _; dsimp only; rw [if_neg (fun h => absurd h.2.2.2 (by omega))]
  refine loop_run _ (fun x : Std.Array Std.U32 1024#usize × Std.Usize => 2048 - x.2.val)
    (PCInv a slots at' pattern entry rev) (fun _ r => PCPost a slots at' pattern entry rev r) ?_ (a, pattern) h0
  rintro ⟨b, pt⟩ ⟨hpt, hge, hle, hb⟩
  · 
    dsimp only at hpt hge hle hb ⊢
    unfold huffman.Huffman.place_code_loop.body
    have hpw : 2 ^ at'.val ≤ 1024 := by
      calc 2 ^ at'.val ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) hat
        _ = 1024 := by norm_num
    have hpw0 : 0 < 2 ^ at'.val := Nat.two_pow_pos _
    split
    · rename_i hlt
      have hlt' : pt.val < slots.val := hlt
      have hpow : (1 <<< at'.val) % Usize.size = 2 ^ at'.val := by
        rw [Nat.shiftLeft_eq, one_mul]; apply Nat.mod_eq_of_lt
        have : (1024 : Nat) < Usize.size := by
          cases System.Platform.numBits_eq <;> simp_all [Usize.size, Usize.numBits]
        omega
      step*
      all_goals try (have : 32 ≤ System.Platform.numBits := by cases System.Platform.numBits_eq <;> simp_all
                     omega)
      · simp only [Steps]
        have hiv : i.val = 2 ^ at'.val := by rw [i_post, hpow]
        unfold PCInv; dsimp only
        refine ⟨⟨?_, by omega, by omega, ?_⟩, by omega, fun r hr => hr⟩
        · rw [pattern1_post, hiv, Nat.add_mod_right]; exact hpt
        · intro q hq
          rw [a1_post, arr_set_get _ _ _ _ (by simp; omega), hb q hq]
          by_cases hqp : q = pt.val
          · subst hqp; rw [if_pos rfl, if_pos ⟨hlt', hpt, hge, by rw [pattern1_post, hiv]; omega⟩]
          · rw [if_neg hqp]
            have : ¬ (pt.val < q ∧ q < pt.val + 2 ^ at'.val ∧ q % 2 ^ at'.val = rev) := by
              rintro ⟨h1, h2, h3⟩
              have : q % 2 ^ at'.val = pt.val % 2 ^ at'.val := by rw [h3, hpt]
              have hd : 2 ^ at'.val ∣ q - pt.val := (Nat.modEq_iff_dvd' (by omega)).mp this.symm
              have := Nat.le_of_dvd (by omega) hd
              omega
            rw [pattern1_post, hiv]
            by_cases hc : q < slots.val ∧ q % 2 ^ at'.val = rev ∧ pattern.val ≤ q ∧ q < pt.val
            · rw [if_pos hc, if_pos ⟨hc.1, hc.2.1, hc.2.2.1, by omega⟩]
            · rw [if_neg hc]
              rw [if_neg]
              rintro ⟨h1, h2, h3, h4⟩
              rcases Nat.lt_or_ge q pt.val with h5 | h5
              · exact hc ⟨h1, h2, h3, h5⟩
              · exact this ⟨by omega, h4, h2⟩
    · rename_i hlt
      have hlt' : ¬ pt.val < slots.val := hlt
      simp only [WP.spec_ok, Steps]
      intro q hq
      rw [hb q hq]
      by_cases hc : q < slots.val ∧ q % 2 ^ at'.val = rev ∧ pattern.val ≤ q
      · rw [if_pos hc, if_pos ⟨hc.1, hc.2.1, hc.2.2, by omega⟩]
      · rw [if_neg hc, if_neg (by tauto)]

@[step]
theorem place_code_loop_spec' (a : Std.Array Std.U32 1024#usize) (slots at' : Std.Usize) (entry : Std.U32)
    (pattern : Std.Usize) (hs : slots.val ≤ 1024) (hat : at'.val ≤ 10) (hrev : pattern.val < 2 ^ at'.val) :
    huffman.Huffman.place_code_loop a slots at' entry pattern ⦃ r =>
      PCPost a slots at' pattern entry pattern.val r ⦄ :=
  place_code_loop_spec a slots at' entry pattern hs hat _ hrev (Nat.mod_eq_of_lt hrev) rfl

@[step]
theorem walk_entry_spec : huffman.WALK_ENTRY ⦃ r => r = walkEntry ⦄ := by
  rw [walk_entry_eq]; simp only [WP.spec_ok]; apply u32_ext; rw [walkEntry_val]; rfl

@[step]
theorem lift_usize_u8 (x : Std.U8) :
    lift (core.convert.num.FromUsizeU8.from x) ⦃ r => r.val = x.val ⦄ := by
  simp only [lift, WP.spec_ok, core.convert.num.FromUsizeU8.from_val_eq]

@[step]
theorem lift_u32_u8 (x : Std.U8) :
    lift (core.convert.num.FromU32U8.from x) ⦃ r => r.val = x.val ⦄ := by
  simp only [lift, WP.spec_ok, core.convert.num.FromU32U8.from_val_eq]

@[step]
theorem lift_usize_u16 (x : Std.U16) :
    lift (core.convert.num.FromUsizeU16.from x) ⦃ r => r.val = x.val ⦄ := by
  simp only [lift, WP.spec_ok, core.convert.num.FromUsizeU16.from_val_eq]

@[step]
theorem lift_u64_u32 (x : Std.U32) :
    lift (core.convert.num.FromU64U32.from x) ⦃ r => r.val = x.val ⦄ := by
  simp only [lift, WP.spec_ok, core.convert.num.FromU64U32.from_val_eq]

/-- What `place_code` leaves in the fast table. -/
def pcFast (a : huffman.Alphabet) (slots : Nat) (old : Std.Array Std.U32 1024#usize) (sym l rev q : Nat) : Std.U32 :=
  if l ≤ 10 then (if q < slots ∧ q % 2 ^ l = rev then entryOf a sym l else old.val[q]!)
  else if q = rev % 1024 then walkEntry else old.val[q]!

def PCOut (self : huffman.Huffman) (offsets : Std.Array Std.U16 16#usize) (next : Std.Array Std.U32 16#usize)
    (slots : Nat) (sym l : Nat) (r : huffman.Huffman × Std.Array Std.U16 16#usize × Std.Array Std.U32 16#usize) : Prop :=
  r.1.counts = self.counts ∧ r.1.firsts = self.firsts ∧ r.1.offsets = self.offsets ∧
  r.1.longest = self.longest ∧ r.1.alphabet = self.alphabet ∧
  (∀ p, (r.1.symbols.val[p]!).val = if p = (offsets.val[l]!).val then sym else (self.symbols.val[p]!).val) ∧
  (∀ j, (r.2.1.val[j]!).val = if j = l then (offsets.val[l]!).val + 1 else (offsets.val[j]!).val) ∧
  (∀ j, (r.2.2.val[j]!).val = if j = l then (next.val[l]!).val + 1 else (next.val[j]!).val) ∧
  (∀ q < 1024, r.1.fast.val[q]! = pcFast self.alphabet slots self.fast sym l (msbFirst l (next.val[l]!).val) q)

theorem place_code_spec (self : huffman.Huffman) (offsets : Std.Array Std.U16 16#usize)
    (next : Std.Array Std.U32 16#usize) (slots : Std.Usize) (symbol : Std.U16) (length : Std.U8)
    (hs : slots.val ≤ 1024) (hl0 : 0 < length.val) (hl : length.val ≤ 15) (hsym : symbol.val < 288)
    (ho : (offsets.val[length.val]!).val < 288) (hn : (next.val[length.val]!).val < 2 ^ 16) :
    self.place_code offsets next slots symbol length ⦃ r =>
      PCOut self offsets next slots.val symbol.val length.val r ⦄ := by
  unfold huffman.Huffman.place_code
  have u16m : U16.max = 65535 := by simp [U16.max, U16.numBits]
  have hsl : self.symbols.length = 288 := by simp
  have hf : huffman.FAST_BITS.val = 10 := by simp [huffman.FAST_BITS]
  step*
  all_goals
    try (have ei : i.val = (offsets.val[length.val]!).val := (by rw [i_post, gE]; simp only [at_post]))
    try (have e3 : i3.val = (next.val[length.val]!).val := (by rw [i3_post, gE]; simp only [at_post]))
  all_goals try (simp only [u16m, u32_max, Std.Array.length]; omega)
  all_goals try (simp; omega)
  all_goals try (rw [u32_max]; have : (1#u32).val = 1 := rfl; omega)
  all_goals
    try (have er : reversed.val = msbFirst length.val (next.val[length.val]!).val := (by
      rw [reversed_post, i4_post, i5_post, bits_post, e3, reverse_shift _ _ (by omega)]))
  all_goals try (have hb : ¬ (bits > huffman.FAST_BITS) := (by assumption); simp only [at_post]
                 have : ¬ (bits.val > 10) := by rw [← hf]; exact hb
                 omega)
  all_goals try (rw [pattern_post, er]; have hb : ¬ (bits > huffman.FAST_BITS) := (by assumption)
                 have : ¬ (bits.val > 10) := by rw [← hf]; exact hb
                 simp only [at_post]; exact msbFirst_lt _ _)
  all_goals (refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;> dsimp only)
  · intro p; rw [index_mut_back_post, arr_set_get _ _ _ _ (by simp; omega), i1_post, ei]; split <;> rfl
  · intro j; rw [index_mut_back1_post, arr_set_get _ _ _ _ (by simp; omega), at_post]; split <;> simp_all
  · intro j; rw [index_mut_back2_post, arr_set_get _ _ _ _ (by simp; omega), at_post]; split <;> simp_all
  · intro q hq
    have hb : bits > huffman.FAST_BITS := by assumption
    have hb' : bits.val > 10 := by rw [← hf]; exact hb
    rw [a_post, arr_set_get _ _ _ _ (by simp; omega)]
    unfold pcFast; rw [if_neg (show ¬ length.val ≤ 10 by omega), i9_post, i8_post, i7_post, er]
  · intro p; rw [index_mut_back_post, arr_set_get _ _ _ _ (by simp; omega), i1_post, ei]; split <;> rfl
  · intro j; rw [index_mut_back1_post, arr_set_get _ _ _ _ (by simp; omega), at_post]; split <;> simp_all
  · intro j; rw [index_mut_back2_post, arr_set_get _ _ _ _ (by simp; omega), at_post]; split <;> simp_all
  · intro q hq
    have hb : ¬ (bits > huffman.FAST_BITS) := by assumption
    have hb' : ¬ (bits.val > 10) := by rw [← hf]; exact hb
    rw [a_post q hq]
    unfold pcFast; rw [if_pos (show length.val ≤ 10 by omega)]
    have hent : entry = entryOf self.alphabet symbol.val length.val := by
      apply u32_ext
      rw [entryOf_val _ _ _ hsym (by omega), entry_post, UScalar.val_or, bits_post, i7_post]; rfl
    rw [hent, pattern_post, er, at_post]
    by_cases hc : q < slots.val ∧ q % 2 ^ length.val = msbFirst length.val (next.val[length.val]!).val
    · rw [if_pos ⟨hc.1, hc.2, by rw [← hc.2]; exact Nat.mod_le _ _⟩, if_pos hc]
    · rw [if_neg (fun h => hc ⟨h.1, h.2.1⟩), if_neg hc]

end

section
open ControlFlow
set_option linter.deprecated false
/-! ## The place loop over the symbols -/

/-- How many symbols before `k` have length `l`. -/
def rU (L : _root_.Array Nat) (k l : Nat) : Nat := ((List.range k).filter (fun t => decide (L[t]! = l))).length

theorem rU_zero (L : _root_.Array Nat) (l : Nat) : rU L 0 l = 0 := rfl

theorem rU_succ (L : _root_.Array Nat) (k l : Nat) :
    rU L (k + 1) l = rU L k l + if L[k]! = l then 1 else 0 := by
  unfold rU; rw [filter_range_succ]; by_cases h : L[k]! = l <;> simp [h]

theorem rU_mono (L : _root_.Array Nat) (k k' l : Nat) (h : k ≤ k') : rU L k l ≤ rU L k' l :=
  filter_range_mono _ _ _ h

theorem rU_size (L : _root_.Array Nat) (l : Nat) : rU L L.size l = cnt L l := S_length L l

theorem rU_le (L : _root_.Array Nat) (k l : Nat) (hk : k ≤ L.size) : rU L k l ≤ cnt L l := by
  rw [← rU_size]; exact rU_mono L _ _ _ hk

theorem rU_lt (L : _root_.Array Nat) (k : Nat) (hk : k < L.size) : rU L k L[k]! < cnt L L[k]! := by
  have := rU_le L (k + 1) L[k]! hk
  rw [rU_succ, if_pos rfl] at this; omega

theorem rk_rU (L : _root_.Array Nat) (t : Nat) : rk L t = rU L t L[t]! := rfl

theorem lengthsOf_get (l : List Std.U8) (t : Nat) : (lengthsOf l)[t]! = (l[t]!).val := by
  unfold lengthsOf nats
  rcases Nat.lt_or_ge t l.length with h | h
  · rw [getElem!_pos _ t (by simpa using h), getElem!_pos l t h]; simp
  · rw [getElem!_neg _ t (by simp; omega), getElem!_neg l t (by omega)]; rfl

theorem lengthsOf_size (l : List Std.U8) : (lengthsOf l).size = l.length := by
  simp [lengthsOf, nats]

/-- Two placed symbols take different slots of the symbols. -/
theorem pos_ne (L : _root_.Array Nat) (t k : Nat) (htk : t < k) (hk : k < L.size)
    (h0 : 0 < L[t]!) (h0' : 0 < L[k]!) :
    idx L L[t]! + rk L t ≠ idx L L[k]! + rU L k L[k]! := by
  have ht : t < L.size := by omega
  have h1 := rk_lt L t ht
  have h2 := rU_lt L k hk
  by_cases he : L[t]! = L[k]!
  · have : rk L t < rU L k L[k]! := by
      rw [rk_rU, ← he]
      have h3 := rU_mono L (t + 1) k L[t]! htk
      rw [rU_succ, if_pos rfl] at h3; omega
    rw [he]; omega
  · rcases Nat.lt_or_gt_of_ne he with hl | hl
    · have := idx_mono L (L[t]! + 1) L[k]! hl
      rw [idx_succ, blCount_eq L _ h0] at this; omega
    · have := idx_mono L (L[k]! + 1) L[t]! hl
      rw [idx_succ, blCount_eq L _ h0'] at this; omega

open Classical in
def PInv (L : _root_.Array Nat) (h0 : huffman.Huffman) (slots : Nat)
    (x : huffman.Huffman × Std.Array Std.U16 16#usize × Std.Array Std.U32 16#usize × Std.U16) : Prop :=
  x.2.2.2.val ≤ L.size ∧
  x.1.counts = h0.counts ∧ x.1.firsts = h0.firsts ∧ x.1.offsets = h0.offsets ∧
  x.1.longest = h0.longest ∧ x.1.alphabet = h0.alphabet ∧
  (∀ l, 1 ≤ l → l ≤ 15 → (x.2.1.val[l]!).val = idx L l + rU L x.2.2.2.val l ∧
    (x.2.2.1.val[l]!).val = nextCode L l + rU L x.2.2.2.val l) ∧
  (∀ t < x.2.2.2.val, 0 < L[t]! → (x.1.symbols.val[idx L L[t]! + rk L t]!).val = t) ∧
  (∀ q < slots, x.1.fast.val[q]! =
    if ∃ t < x.2.2.2.val, 0 < L[t]! ∧ covers L t q then fastOf (codeOf L) h0.alphabet q else h0.fast.val[q]!)

open Classical in
def PPost (L : _root_.Array Nat) (h0 : huffman.Huffman) (slots : Nat) (r : huffman.Huffman) : Prop :=
  r.counts = h0.counts ∧ r.firsts = h0.firsts ∧ r.offsets = h0.offsets ∧
  r.longest = h0.longest ∧ r.alphabet = h0.alphabet ∧
  (∀ t < L.size, 0 < L[t]! → (r.symbols.val[idx L L[t]! + rk L t]!).val = t) ∧
  (∀ q < slots, r.fast.val[q]! =
    if ∃ t < L.size, 0 < L[t]! ∧ covers L t q then fastOf (codeOf L) h0.alphabet q else h0.fast.val[q]!)

section Lengths
variable (L : _root_.Array Nat) (h15 : ∀ x ∈ L.toList, x ≤ 15) (hK : K L 15 ≤ 2 ^ 15)

theorem ex_succ (P : Nat → Prop) (k : Nat) : (∃ t < k + 1, P t) ↔ (∃ t < k, P t) ∨ P k := by
  constructor
  · rintro ⟨t, ht, hp⟩
    rcases Nat.lt_or_ge t k with h | h
    · exact Or.inl ⟨t, h, hp⟩
    · have : t = k := by omega
      subst this; exact Or.inr hp
  · rintro (⟨t, ht, hp⟩ | hp)
    · exact ⟨t, by omega, hp⟩
    · exact ⟨k, by omega, hp⟩

open Classical in
include h15 hK in
theorem fast_step (a : huffman.Alphabet) (slots : Nat) (hs : slots ≤ 1024)
    (old new F0 : Std.Array Std.U32 1024#usize) (k : Nat) (hk : k < L.size) (h0 : 0 < L[k]!)
    (hsl : L[k]! ≤ 10 ∨ slots = 1024)
    (hold : ∀ q < slots, old.val[q]! =
      if ∃ t < k, 0 < L[t]! ∧ covers L t q then fastOf (codeOf L) a q else F0.val[q]!)
    (hnew : ∀ q < 1024, new.val[q]! = pcFast a slots old k L[k]! (msbFirst L[k]! (canonical L k)) q) :
    ∀ q < slots, new.val[q]! =
      if ∃ t < k + 1, 0 < L[t]! ∧ covers L t q then fastOf (codeOf L) a q else F0.val[q]! := by
  intro q hq
  rw [hnew q (by omega)]
  have hcv : covers L k q ↔ (if L[k]! ≤ 10 then q % 2 ^ L[k]! = msbFirst L[k]! (canonical L k)
      else q = msbFirst L[k]! (canonical L k) % 1024) := by
    unfold covers
    split
    · exact Iff.rfl
    · rw [Nat.mod_eq_of_lt (show q < 1024 by omega)]
  unfold pcFast
  by_cases hck : covers L k q
  · have hex : ∃ t < k + 1, 0 < L[t]! ∧ covers L t q := ⟨k, by omega, h0, hck⟩
    rw [if_pos hex]
    split
    · rename_i h10
      rw [if_pos h10] at hcv
      rw [if_pos ⟨hq, hcv.mp hck⟩, covers_short L h15 hK a k q hk h0 h10 hck]
    · rename_i h10
      rw [if_neg h10] at hcv
      rw [if_pos (hcv.mp hck), covers_long L h15 hK a k q hk (by omega) hck]
  · have hex : (∃ t < k + 1, 0 < L[t]! ∧ covers L t q) ↔ ∃ t < k, 0 < L[t]! ∧ covers L t q := by
      rw [ex_succ]; constructor
      · rintro (h | h)
        · exact h
        · exact absurd h.2 hck
      · exact Or.inl
    rw [if_congr hex rfl rfl, ← hold q hq]
    split
    · rename_i h10
      rw [if_pos h10] at hcv
      rw [if_neg (fun h => hck (hcv.mpr h.2))]
    · rename_i h10
      rw [if_neg h10] at hcv
      rw [if_neg (fun h => hck (hcv.mpr h))]

open Classical in
theorem fast_skip (a : huffman.Alphabet) (slots : Nat) (old F0 : Std.Array Std.U32 1024#usize) (k : Nat)
    (h0 : L[k]! = 0)
    (hold : ∀ q < slots, old.val[q]! =
      if ∃ t < k, 0 < L[t]! ∧ covers L t q then fastOf (codeOf L) a q else F0.val[q]!) :
    ∀ q < slots, old.val[q]! =
      if ∃ t < k + 1, 0 < L[t]! ∧ covers L t q then fastOf (codeOf L) a q else F0.val[q]! := by
  intro q hq
  rw [hold q hq]
  have hex : (∃ t < k + 1, 0 < L[t]! ∧ covers L t q) ↔ ∃ t < k, 0 < L[t]! ∧ covers L t q := by
    rw [ex_succ]; constructor
    · rintro (h | h)
      · exact h
      · omega
    · exact Or.inl
  rw [if_congr hex rfl rfl]

include h15 hK in
theorem place_loop2_spec (lengths : Slice Std.U8) (hL : L = lengthsOf lengths.val) (hsz : L.size ≤ 288)
    (h0 : huffman.Huffman) (slots : Std.Usize) (hs : slots.val ≤ 1024)
    (hsl : slots.val = 1024 ∨ ∀ t < L.size, L[t]! ≤ 10)
    (x : huffman.Huffman × Std.Array Std.U16 16#usize × Std.Array Std.U32 16#usize × Std.U16)
    (hx : PInv L h0 slots.val x) :
    huffman.Huffman.place_loop2 x.1 lengths x.2.1 x.2.2.1 slots x.2.2.2 ⦃ r => PPost L h0 slots.val r ⦄ := by
  unfold huffman.Huffman.place_loop2
  refine loop_run _ (fun y : huffman.Huffman × Std.Array Std.U16 16#usize × Std.Array Std.U32 16#usize × Std.U16 =>
      L.size - y.2.2.2.val) (PInv L h0 slots.val) (fun _ r => PPost L h0 slots.val r) ?_ x hx
  rintro ⟨self, offs, nxt, sym⟩ ⟨hk, hc, hf, ho, hl, ha, hon, hsy, hfa⟩
  dsimp only at hk hc hf ho hl ha hon hsy hfa ⊢
  unfold huffman.Huffman.place_loop2.body
  have hlen : lengths.length = L.size := by rw [hL, lengthsOf_size]
  have hlen' : lengths.val.length = L.size := hlen
  have u16m : U16.max = 65535 := by simp [U16.max, U16.numBits]
  step*
  · have hkL : sym.val < L.size := by
      have : i.val < lengths.len.val := by assumption
      rw [i_post] at this; simp at this; omega
    have eL : length.val = L[sym.val]! := by
      rw [length_post, gE, hL, lengthsOf_get]; simp only [i2_post]
    have hle := h15 L[sym.val]! (by rw [getElem!_pos L _ hkL]; simp)
    split
    · rename_i hnz
      have hnz' : 0 < L[sym.val]! := by
        rw [← eL]; have : length ≠ 0#u8 := by simpa using hnz
        have : length.val ≠ 0 := fun e => this (by
          cases length; simp only [UScalar.val] at e; congr; exact BitVec.eq_of_toNat_eq e)
        omega
      obtain ⟨hon1, hnx1⟩ := hon L[sym.val]! (by omega) hle
      have hrl := rU_lt L sym.val hkL
      have hic := idx_cnt_le L L[sym.val]! hnz'
      have hKl : K L L[sym.val]! ≤ 2 ^ L[sym.val]! := K_le L _ 15 hle hK
      have hnk := nextCode_K L L[sym.val]!
      rw [blCount_eq L _ hnz'] at hnk
      have hpw : 2 ^ L[sym.val]! ≤ 2 ^ 15 := Nat.pow_le_pow_right (by norm_num) hle
      have hpw' : (2 : Nat) ^ 15 = 32768 := by norm_num
      step with place_code_spec self offs nxt slots sym length hs (by omega) (by omega) (by omega)
        (by rw [eL, hon1]; omega) (by rw [eL, hnx1]; omega) as ⟨self1, offs1, nxt1, hr⟩
      obtain ⟨hc1, hf1, ho1, hl1, ha1, hsy1, hof1, hnx1', hfa1⟩ := hr
      dsimp only at hc1 hf1 ho1 hl1 ha1 hsy1 hof1 hnx1' hfa1
      step*
      simp only [Steps]
      refine ⟨⟨by rw [symbol1_post]; omega, hc1.trans hc, hf1.trans hf, ho1.trans ho, hl1.trans hl,
        ha1.trans ha, ?_, ?_, ?_⟩, by rw [symbol1_post]; omega, fun r hr => hr⟩ <;> dsimp only
      · intro l hl1 hl15
        simp only [hof1, hnx1', symbol1_post, rU_succ, eL]
        obtain ⟨e1, e2⟩ := hon l hl1 hl15
        by_cases hlk : l = L[sym.val]!
        · rw [if_pos hlk, if_pos hlk, if_pos hlk.symm, ← hlk]; omega
        · rw [if_neg hlk, if_neg hlk, if_neg (Ne.symm hlk)]; omega
      · intro t ht htl
        rw [symbol1_post] at ht
        rw [hsy1, eL, hon1]
        rcases Nat.lt_or_ge t sym.val with h | h
        · rw [if_neg (pos_ne L t sym.val h hkL htl hnz'), hsy t h htl]
        · have : t = sym.val := by omega
          subst this; rw [if_pos (by rw [rk_rU])]
      · rw [symbol1_post]
        have hcan : (nxt.val[L[sym.val]!]!).val = canonical L sym.val := by
          rw [hnx1, canonical_eq L sym.val hkL, rk_rU]
        apply fast_step L h15 hK h0.alphabet slots.val hs self.fast self1.fast h0.fast sym.val hkL hnz'
          (by rcases hsl with h | h
              · exact Or.inr h
              · exact Or.inl (h _ hkL)) hfa
        intro q hq; rw [hfa1 q hq, ha, eL, hcan]
    · rename_i hz
      have hz' : L[sym.val]! = 0 := by
        rw [← eL]; simpa using hz
      step*
      simp only [Steps]
      refine ⟨⟨by rw [symbol1_post]; omega, hc, hf, ho, hl, ha, ?_, ?_, ?_⟩,
        by rw [symbol1_post]; omega, fun r hr => hr⟩ <;> dsimp only
      · intro l hl1 hl15
        rw [symbol1_post, rU_succ, hz', if_neg (by omega)]
        simpa using hon l hl1 hl15
      · intro t ht htl
        rw [symbol1_post] at ht
        rcases Nat.lt_or_ge t sym.val with h | h
        · exact hsy t h htl
        · have : t = sym.val := by omega
          subst this; omega
      · rw [symbol1_post]; exact fast_skip L h0.alphabet slots.val self.fast h0.fast sym.val hz' hfa
  · have hkL : ¬ sym.val < L.size := by
      have : ¬ i.val < lengths.len.val := by assumption
      rw [i_post] at this; simp at this; omega
    have hk' : sym.val = L.size := by omega
    simp only [Steps]
    rw [hk'] at hsy hfa
    exact ⟨hc, hf, ho, hl, ha, hsy, hfa⟩

def P0Inv (L : _root_.Array Nat) (x : core.ops.range.Range Std.Usize × Std.Array Std.U16 16#usize) : Prop :=
  x.1.«end».val = 15 ∧ 1 ≤ x.1.start.val ∧ x.1.start.val ≤ 15 ∧
    ∀ l, 1 ≤ l → l ≤ x.1.start.val → (x.2.val[l]!).val = idx L l

theorem place_loop0_spec (hsz : L.size ≤ 288) (self : huffman.Huffman)
    (hc : ∀ l, 1 ≤ l → l ≤ 15 → (self.counts.val[l]!).val = cnt L l)
    (x : core.ops.range.Range Std.Usize × Std.Array Std.U16 16#usize) (hx : P0Inv L x) :
    huffman.Huffman.place_loop0 x.1 self x.2 ⦃ r => r.1 = self ∧
      ∀ l, 1 ≤ l → l ≤ 15 → (r.2.val[l]!).val = idx L l ⦄ := by
  unfold huffman.Huffman.place_loop0
  refine loop_run _ (fun y : core.ops.range.Range Std.Usize × Std.Array Std.U16 16#usize => 15 - y.1.start.val)
    (P0Inv L) (fun _ (r : huffman.Huffman × Std.Array Std.U16 16#usize) =>
      r.1 = self ∧ ∀ l, 1 ≤ l → l ≤ 15 → (r.2.val[l]!).val = idx L l) ?_ x hx
  rintro ⟨it, offs⟩ ⟨he, h1, h15', ho⟩
  dsimp only at he h1 h15' ho ⊢
  unfold huffman.Huffman.place_loop0.body
  have u16m : U16.max = 65535 := by simp [U16.max, U16.numBits]
  step as ⟨o, it', hp⟩
  by_cases hlt : it.start.val < it.«end».val
  · rw [if_pos hlt] at hp
    obtain ⟨⟨rfl, hs'⟩, he'⟩ := hp
    have hl := idx_cnt_le L (it.start.val) (by omega)
    obtain hcs := hc it.start.val h1 (by omega)
    have hos := ho it.start.val h1 (le_refl _)
    have hsucc := idx_succ L it.start.val
    rw [blCount_eq L _ (by omega)] at hsucc
    step*
    · rw [i_post, i1_post, gE, gE]; rw [u16m, hos, hcs]; omega
    · simp only [Steps]
      unfold P0Inv; dsimp only
      have hend : it'.«end» = it.«end» := by assumption
      refine ⟨⟨by rw [hend, he], by omega, by omega, ?_⟩, by omega, fun r hr => hr⟩
      intro l hl1 hl2
      rw [a_post, arr_set_get _ _ _ _ (by simp; omega), i3_post]
      split
      · rename_i hle
        rw [i2_post, i_post, i1_post, gE, gE, hos, hcs, hle, hsucc]
      · rw [ho l hl1 (by omega)]
  · rw [if_neg hlt] at hp
    obtain ⟨⟨rfl, hs'⟩, he'⟩ := hp
    simp only [WP.spec_ok, Steps]
    exact ⟨trivial, fun l hl1 hl2 => ho l hl1 (by omega)⟩

def P1Inv (L : _root_.Array Nat) (x : Std.Array Std.U32 16#usize × Std.U32 × Std.Usize) : Prop :=
  1 ≤ x.2.2.val ∧ x.2.2.val ≤ 16 ∧ x.2.1.val = nextCode L (x.2.2.val - 1) ∧
    ∀ j, 1 ≤ j → j < x.2.2.val → (x.1.val[j]!).val = nextCode L j

include hK in
theorem place_loop1_spec (self : huffman.Huffman) (i : Std.Usize) (hi : i.val = 16)
    (hc0 : (self.counts.val[0]!).val = 0)
    (hc : ∀ l, 1 ≤ l → l ≤ 15 → (self.counts.val[l]!).val = cnt L l)
    (x : Std.Array Std.U32 16#usize × Std.U32 × Std.Usize) (hx : P1Inv L x) :
    huffman.Huffman.place_loop1 i self x.1 x.2.1 x.2.2 ⦃ r => r.1 = self ∧
      ∀ l, 1 ≤ l → l ≤ 15 → (r.2.val[l]!).val = nextCode L l ⦄ := by
  unfold huffman.Huffman.place_loop1
  refine loop_run _ (fun y : Std.Array Std.U32 16#usize × Std.U32 × Std.Usize => 16 - y.2.2.val)
    (P1Inv L) (fun _ (r : huffman.Huffman × Std.Array Std.U32 16#usize) =>
      r.1 = self ∧ ∀ l, 1 ≤ l → l ≤ 15 → (r.2.val[l]!).val = nextCode L l) ?_ x hx
  rintro ⟨nx, code, len⟩ ⟨h1, h16, hcode, hn⟩
  dsimp only at h1 h16 hcode hn ⊢
  unfold huffman.Huffman.place_loop1.body
  split
  · rename_i hlt
    have hlt' : len.val < 16 := by rw [← hi]; exact hlt
    have hb : (self.counts.val[len.val - 1]!).val = blCount L (len.val - 1) := by
      by_cases h0 : len.val - 1 = 0
      · rw [h0, hc0, blCount_zero]
      · rw [hc _ (by omega) (by omega), blCount_eq L _ (by omega)]
    have hk := nextCode_K L (len.val - 1)
    have hKl : K L (len.val - 1) ≤ 2 ^ (len.val - 1) := K_le L _ 15 (by omega) hK
    have hpw : 2 ^ (len.val - 1) ≤ 2 ^ 15 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpw' : (2 : Nat) ^ 15 = 32768 := by norm_num
    have hns := nextCode_succ L (len.val - 1)
    rw [show len.val - 1 + 1 = len.val by omega] at hns
    step*
    · simp only [Steps]
      unfold P1Inv; dsimp only
      have hc1 : code1.val = nextCode L len.val := by
        rw [code1_post, i4_post, hcode, i3_post, i2_post, gE, i1_post, hb, Nat.shiftLeft_eq, u32_size]
        omega
      refine ⟨⟨by omega, by omega, by rw [length1_post, hc1]; rfl, ?_⟩, by omega, fun r hr => hr⟩
      intro j hj1 hj2
      rw [a_post, arr_set_get _ _ _ _ (by simp; omega)]
      split
      · rename_i he; rw [he, hc1]
      · exact hn j hj1 (by omega)
  · rename_i hlt
    have hlt' : ¬ len.val < 16 := by rw [← hi]; exact hlt
    simp only [WP.spec_ok, Steps]
    exact ⟨trivial, fun l hl1 hl2 => hn l hl1 (by omega)⟩

open Classical in
/-- What `place` leaves. -/
def PlOut (L : _root_.Array Nat) (self r : huffman.Huffman) : Prop :=
  r.counts = self.counts ∧ r.longest = self.longest ∧ r.alphabet = self.alphabet ∧
  (∀ l, 1 ≤ l → l ≤ 15 → (r.firsts.val[l]!).val = nextCode L l ∧ (r.offsets.val[l]!).val = idx L l) ∧
  (∀ t < L.size, 0 < L[t]! → (r.symbols.val[idx L L[t]! + rk L t]!).val = t) ∧
  (∀ q < slotsOf self.alphabet, r.fast.val[q]! =
    if ∃ t < L.size, 0 < L[t]! ∧ covers L t q then fastOf (codeOf L) self.alphabet q else self.fast.val[q]!)

include h15 hK in
theorem place_spec (lengths : Slice Std.U8) (hL : L = lengthsOf lengths.val) (hsz : L.size ≤ 288)
    (self : huffman.Huffman)
    (hc0 : (self.counts.val[0]!).val = 0)
    (hc : ∀ l, 1 ≤ l → l ≤ 15 → (self.counts.val[l]!).val = cnt L l)
    (hsl : slotsOf self.alphabet = 1024 ∨ ∀ t < L.size, L[t]! ≤ 10) :
    self.place lengths ⦃ r => PlOut L self r ⦄ := by
  unfold huffman.Huffman.place
  step*
  have hp0 : P0Inv L (({ start := 1#usize, «end» := i1 } : core.ops.range.Range Std.Usize),
      Array.repeat 16#usize 0#u16) := by
    refine ⟨by rw [i1_post, i_post], by simp, by simp, ?_⟩
    intro l hl1 hl2
    have : l = 1 := by simp at hl2; omega
    subst this; simp [idx, blCount]
  step with place_loop0_spec L hsz self hc _ hp0 as ⟨self1, offs1, e1, ho1⟩
  subst e1
  have hp1 : P1Inv L ((Array.repeat 16#usize 0#u32), 0#u32, 1#usize) := by
    refine ⟨by simp, by simp, by simp [nextCode_zero], ?_⟩
    intro j hj1 hj2; simp at hj2; omega
  step with place_loop1_spec L hK self1 i i_post hc0 hc _ hp1 as ⟨self2, nx1, e2, hn1⟩
  subst e2
  have key : ∀ (sl : Std.Usize), sl.val = slotsOf self2.alphabet →
      huffman.Huffman.place_loop2 { self2 with firsts := nx1, offsets := offs1, alphabet := self2.alphabet }
        lengths offs1 nx1 sl 0#u16 ⦃ r => PlOut L self2 r ⦄ := by
    intro sl hsl'
    have hs : sl.val ≤ 1024 := by rw [hsl']; cases self2.alphabet <;> simp [slotsOf]
    have hx : PInv L { self2 with firsts := nx1, offsets := offs1, alphabet := self2.alphabet } sl.val
        ({ self2 with firsts := nx1, offsets := offs1, alphabet := self2.alphabet }, offs1, nx1, 0#u16) := by
      refine ⟨by simp, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩ <;> dsimp only
      · intro l hl1 hl2; simp only [UScalar.val, BitVec.toNat_ofNat] at *
        refine ⟨by rw [ho1 l hl1 hl2]; rfl, by rw [hn1 l hl1 hl2]; rfl⟩
      · intro t ht; simp at ht
      · intro q hq; rw [if_neg (by rintro ⟨t, ht, -⟩; simp at ht)]
    apply WP.spec_mono (place_loop2_spec L h15 hK lengths hL hsz _ sl hs (by rw [hsl']; exact hsl) _ hx)
    rintro r ⟨hc', hf', ho', hl', ha', hsy', hfa'⟩
    dsimp only at hc' hf' ho' hl' ha' hsy' hfa'
    refine ⟨hc', hl', ha', ?_, hsy', ?_⟩
    · intro l hl1 hl2; rw [hf', ho']; exact ⟨hn1 l hl1 hl2, ho1 l hl1 hl2⟩
    · rw [← hsl']; exact hfa'
  cases ha : self2.alphabet <;> step* <;> rw [ha] at key <;> apply key <;> simp_all [slotsOf]

end Lengths

end

section
open ControlFlow
set_option linter.deprecated false
/-! ## `build`'s loops -/

def B0Inv (L : _root_.Array Nat) (x : Std.Array Std.U16 16#usize × Std.Usize) : Prop :=
  x.2.val ≤ L.size ∧ ∀ l < 16, (x.1.val[l]!).val = rU L x.2.val l

theorem build_loop0_spec (lengths : Slice Std.U8) (L : _root_.Array Nat) (hL : L = lengthsOf lengths.val)
    (hsz : L.size ≤ 288) (hle : ∀ x ∈ lengths.val, x.val ≤ 15)
    (x : Std.Array Std.U16 16#usize × Std.Usize) (hx : B0Inv L x) :
    huffman.Huffman.build_loop0 x.1 lengths x.2 ⦃ r => ∀ l < 16, (r.val[l]!).val = cnt L l ⦄ := by
  unfold huffman.Huffman.build_loop0
  refine loop_run _ (fun y : Std.Array Std.U16 16#usize × Std.Usize => L.size - y.2.val)
    (B0Inv L) (fun _ (r : Std.Array Std.U16 16#usize) => ∀ l < 16, (r.val[l]!).val = cnt L l) ?_ x hx
  rintro ⟨a, at'⟩ ⟨hk, ha⟩
  dsimp only at hk ha ⊢
  unfold huffman.Huffman.build_loop0.body
  have hlen : lengths.val.length = L.size := by rw [hL, lengthsOf_size]
  have hcm : huffman.CODE_BITS_MAX.val = 15 := by simp [huffman.CODE_BITS_MAX]
  have u16m : U16.max = 65535 := by simp [U16.max, U16.numBits]
  simp only [Slice.len]
  split
  · rename_i hlt
    have hlt' : at'.val < L.size := by simp at hlt; omega
    have eL : (lengths.val[at'.val]!).val = L[at'.val]! := by rw [hL, lengthsOf_get]
    have hl15 : L[at'.val]! ≤ 15 := by
      rw [← eL]; apply hle; rw [getElem!_pos _ _ (by omega)]; simp
    step*
    · show i1.val ≤ huffman.CODE_BITS_MAX.val
      rw [i1_post, length_post, gE, eL, hcm]; exact hl15
    · rw [i3_post, gE, i2_post, length_post, gE, eL, u16m, ha _ (by omega)]
      have := rU_le L at'.val L[at'.val]! (by omega)
      have := cnt_le L L[at'.val]!
      simp; omega
    · simp only [Steps]
      unfold B0Inv; dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega, fun r hr => hr⟩
      intro l hl
      have e2 : i2.val = L[at'.val]! := by rw [i2_post, length_post, gE, eL]
      rw [a1_post, arr_set_get _ _ _ _ (by simp; omega), at1_post, rU_succ]
      split
      · rename_i he
        rw [i4_post, i3_post, gE, ← he, ha _ hl, if_pos (by rw [he, e2])]
      · rename_i he
        rw [ha _ hl, if_neg (by rw [← e2]; exact Ne.symm he)]; rfl
  · rename_i hlt
    have hlt' : ¬ at'.val < L.size := by simp at hlt; omega
    simp only [WP.spec_ok, Steps]
    intro l hl
    rw [ha l hl, show at'.val = L.size by omega, rU_size]

theorem longest_eq (L : _root_.Array Nat) (h15 : ∀ x ∈ L.toList, x ≤ 15) (m : Nat) (hm : m ≤ 15)
    (habove : ∀ l, m < l → l ≤ 15 → cnt L l = 0) (hstop : m = 0 ∨ cnt L m ≠ 0) : m = longestOf L := by
  obtain ⟨hl15, hz, hp⟩ := longestOf_spec L h15
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := hp (by omega)
    have := habove _ h hl15
    omega
  · rcases hstop with h0 | h0
    · omega
    · exact h0 (hz m h (by omega))

def B1Inv (L : _root_.Array Nat) (x : Std.Usize) : Prop :=
  x.val ≤ 15 ∧ ∀ l, x.val < l → l ≤ 15 → cnt L l = 0

theorem build_loop1_spec (L : _root_.Array Nat) (h15 : ∀ x ∈ L.toList, x ≤ 15) (a : Std.Array Std.U16 16#usize)
    (ha : ∀ l, 1 ≤ l → l ≤ 15 → (a.val[l]!).val = cnt L l) (x : Std.Usize) (hx : B1Inv L x) :
    huffman.Huffman.build_loop1 a x ⦃ r => r.val = longestOf L ⦄ := by
  unfold huffman.Huffman.build_loop1
  refine loop_run _ (fun y : Std.Usize => y.val) (B1Inv L) (fun _ (r : Std.Usize) => r.val = longestOf L) ?_ x hx
  intro m ⟨hm, hab⟩
  unfold huffman.Huffman.build_loop1.body
  split
  · rename_i hpos
    have hpos' : 0 < m.val := hpos
    step*
    · rename_i hz
      have hz' : cnt L m.val = 0 := by
        rw [← ha m.val (by omega) hm, ← gE _ _ (by simp; omega)]; rw [← i_post, hz]; rfl
      simp only [Steps]
      refine ⟨⟨by omega, fun l h1 h2 => ?_⟩, by omega, fun r hr => hr⟩
      rcases Nat.lt_or_ge m.val l with h | h
      · exact hab l h h2
      · have : l = m.val := by omega
        rw [this]; exact hz'
    · rename_i hz
      simp only [WP.spec_ok, Steps]
      apply longest_eq L h15 m.val hm hab
      right; intro hc
      apply hz
      apply u16_ext
      rw [i_post, gE, ha m.val (by omega) hm, hc]; rfl
  · rename_i hpos
    have hpos' : m.val = 0 := by
      have : ¬ (0 < m.val) := hpos
      omega
    simp only [WP.spec_ok, Steps]
    exact longest_eq L h15 m.val hm hab (Or.inl hpos')

theorem K_le_size (L : _root_.Array Nat) (n : Nat) : K L n ≤ L.size * 2 ^ n := by
  unfold K
  rw [← _root_.Array.length_toList]
  generalize L.toList = xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have : (if x = 0 ∨ n < x then 0 else 2 ^ (n - x)) ≤ 2 ^ n := by
      split
      · exact Nat.zero_le _
      · exact Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.add_mul, one_mul]; linarith

@[step]
theorem i32_from_u16 (x : Std.U16) : I32.Insts.CoreConvertFromU16.from x ⦃ r => r.val = x.val ⦄ := by
  simp only [I32.Insts.CoreConvertFromU16.from, WP.spec_ok, UScalar.hcast_val_eq]
  have hx : x.val < 65536 := by have := x.hBounds; simpa [UScalarTy.numBits] using this
  have : Int.bmod (x.val : Int) (2 ^ IScalarTy.I32.numBits) = Int.bmod x.val 4294967296 := by
    congr 1
  rw [this]
  unfold Int.bmod
  dsimp only; push_cast; split <;> omega

def B2Inv (L : _root_.Array Nat) (x : Std.I32 × Std.Usize) : Prop :=
  1 ≤ x.2.val ∧ x.2.val ≤ 16 ∧ x.1.val = 2 ^ (x.2.val - 1) - (K L (x.2.val - 1) : Int)

theorem build_loop2_spec (L : _root_.Array Nat) (hsz : L.size ≤ 288) (i : Std.Usize) (hi : i.val = 16)
    (a : Std.Array Std.U16 16#usize) (ha : ∀ l, 1 ≤ l → l ≤ 15 → (a.val[l]!).val = cnt L l)
    (x : Std.I32 × Std.Usize) (hx : B2Inv L x) :
    huffman.Huffman.build_loop2 i a x.1 x.2 ⦃ r => r.val = 2 ^ 15 - (K L 15 : Int) ⦄ := by
  unfold huffman.Huffman.build_loop2
  refine loop_run _ (fun y : Std.I32 × Std.Usize => 16 - y.2.val) (B2Inv L)
    (fun _ (r : Std.I32) => r.val = 2 ^ 15 - (K L 15 : Int)) ?_ x hx
  rintro ⟨left, len⟩ ⟨h1, h16, hl⟩
  dsimp only at h1 h16 hl ⊢
  unfold huffman.Huffman.build_loop2.body
  split
  · rename_i hlt
    have hlt' : len.val < 16 := by rw [← hi]; exact hlt
    have hKb := K_le_size L (len.val - 1)
    have hKb' := K_le_size L len.val
    have hpw : 2 ^ (len.val - 1) ≤ 2 ^ 15 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpw2 : 2 ^ len.val ≤ 2 ^ 15 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpw' : (2 : Nat) ^ 15 = 32768 := by norm_num
    have hm1 : L.size * 2 ^ (len.val - 1) ≤ 288 * 32768 := Nat.mul_le_mul hsz (by omega)
    have hm2 : L.size * 2 ^ len.val ≤ 288 * 32768 := Nat.mul_le_mul hsz (by omega)
    have hKs := K_succ L (len.val - 1)
    rw [show len.val - 1 + 1 = len.val by omega, blCount_eq L _ (by omega)] at hKs
    have hps : (2 : Nat) ^ len.val = 2 * 2 ^ (len.val - 1) := by
      rw [← Nat.pow_succ']; congr 1; omega
    have hcl := ha len.val (by omega) (by omega)
    have hcl' := cnt_le L len.val
    step*
    all_goals
      try (have e2 : (i2.val : Int) = cnt L len.val := (by rw [i2_post, gE]; exact_mod_cast hcl))
    simp only [Steps]
    unfold B2Inv; dsimp only
    refine ⟨⟨by omega, by omega, ?_⟩, by omega, fun r hr => hr⟩
    have hps' : (2 : Int) ^ len.val = 2 * 2 ^ (len.val - 1) := by exact_mod_cast hps
    rw [left1_post, i1_post, i3_post, e2, hl, show length1.val - 1 = len.val by omega, hKs, hps']
    push_cast; ring
  · rename_i hlt
    have hlt' : ¬ len.val < 16 := by rw [← hi]; exact hlt
    simp only [WP.spec_ok, Steps]
    rw [hl, show len.val - 1 = 15 by omega]

end

section
open ControlFlow
set_option linter.deprecated false
/-! ## `build` -/

@[step]
theorem fill_u32 (s : Slice Std.U32) (v : Std.U32) :
    core.slice.Slice.fill core.clone.CloneU32 s v ⦃ s' => s'.val = List.replicate s.length v ⦄ :=
  WP.spec_mono (core.slice.Slice.fill.spec _ s v (by simp)) (fun _ h => h.2)

theorem from_fill (F : Std.Array Std.U32 1024#usize) (s : Slice Std.U32) (hs : s.val = F.val)
    (s1 : Slice Std.U32) (h1 : s1.val = List.replicate s.length walkEntry) (q : Nat) (hq : q < 1024) :
    (Std.Array.from_slice F s1).val[q]! = walkEntry := by
  have hl : s.length = 1024 := by
    show s.val.length = 1024; rw [hs]; exact F.property
  rw [Std.Array.from_slice_val _ _ (by rw [h1, hl, List.length_replicate]; rfl), h1, hl]
  rw [getElem!_pos _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate]

@[step]
theorem zero_unused_spec (a : Std.Array Std.U16 16#usize) :
    huffman.zero_unused a ⦃ r => ∀ l, r.val[l]! = if l = 0 then 0#u16 else a.val[l]! ⦄ := by
  unfold huffman.zero_unused
  step*
  rw [r_post, arr_set_get _ _ _ _ (by simp)]; rfl

theorem fill_block (F : Std.Array Std.U32 1024#usize) :
    (do
      let (s, back) ← lift (Std.Array.to_slice_mut F)
      let i3 ← huffman.WALK_ENTRY
      let s1 ← core.slice.Slice.fill core.clone.CloneU32 s i3
      ok (back s1)) ⦃ r => ∀ q < 1024, r.val[q]! = walkEntry ⦄ := by
  step*
  intro q hq
  rw [back_post]
  exact from_fill F s s_post s1 (by rw [s1_post, i3_post]) q hq

theorem toL15 (lengths : Slice Std.U8) (hle : ∀ x ∈ lengths.val, x.val ≤ 15) :
    ∀ x ∈ (lengthsOf lengths.val).toList, x ≤ 15 := by
  intro x hx
  simp [lengthsOf, nats] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact hle y hy

theorem K_of_zero (L : _root_.Array Nat) (h : ∀ x ∈ L.toList, x = 0) (n : Nat) : K L n = 0 := by
  unfold K
  rw [List.sum_eq_zero]
  intro y hy
  simp only [List.mem_map] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  rw [h x hx]; simp

theorem usize_ext (x y : Std.Usize) (h : x.val = y.val) : x = y := by
  cases x; cases y; simp only [UScalar.val] at h; congr; exact BitVec.eq_of_toNat_eq h

theorem u_ext' {x : Std.Usize} (h : x.val = 0) : x = 0#usize := usize_ext _ _ h

theorem alph_eq_cl (a : huffman.Alphabet) :
    huffman.Alphabet.Insts.CoreCmpPartialEqAlphabet.eq a .CodeLengths =
      ok (decide (alphIdx a = 0)) := by
  cases a <;> simp [huffman.Alphabet.Insts.CoreCmpPartialEqAlphabet.eq, read_discriminant,
    huffman.Alphabet.read_discriminant] <;> decide

open Classical in
theorem built_after_place (L : _root_.Array Nat) (h15 : ∀ x ∈ L.toList, x ≤ 15) (hK : K L 15 ≤ 2 ^ 15)
    (hsz : L.size ≤ 288) (alphabet : huffman.Alphabet) (self' r : huffman.Huffman)
    (hc : ∀ l, 1 ≤ l → l ≤ 15 → (self'.counts.val[l]!).val = cnt L l)
    (hlong : self'.longest.val = longestOf L) (ha : self'.alphabet = alphabet)
    (hr : PlOut L self' r)
    (hfill : ∀ p < slotsOf alphabet, (¬ ∃ t < L.size, 0 < L[t]! ∧ covers L t p) →
      self'.fast.val[p]! = fastOf (codeOf L) alphabet p) :
    Built r (codeOf L) alphabet := by
  obtain ⟨hrc, hrl, hra, hfo, hsy, hfa⟩ := hr
  apply built_of_tab L h15 hK hsz r alphabet (hra.trans ha)
  · refine ⟨by rw [hrl, hlong], fun _ => ⟨?_, ?_⟩⟩
    · intro l h1 h2
      exact ⟨by rw [hrc]; exact hc l h1 h2, (hfo l h1 h2).1, (hfo l h1 h2).2⟩
    · intro l q h1 h2 hq
      obtain ⟨t, ht, hts, htl, hrk⟩ := symbols_rank L l q h1 h2 hq
      rw [ht, ← htl, ← hrk]
      exact hsy t hts (by omega)
  · intro p hp
    rw [ha] at hfa
    rw [hfa p hp]
    split
    · rfl
    · rename_i hn; exact hfill p hp hn

theorem build_spec (self : huffman.Huffman) (lengths : Slice Std.U8)
    (alphabet : huffman.Alphabet) (hlen : lengths.length ≤ 288)
    (hle : ∀ x ∈ lengths.val, x.val ≤ 15)
    (hcl : alphabet = .CodeLengths → ∀ x ∈ lengths.val, x.val ≤ 7) :
    self.build lengths alphabet ⦃ r =>
      match Code.build (lengthsOf lengths.val) (oneBitAllowed alphabet) with
      | some code => r.1 = true ∧ Built r.2 code alphabet
      | none => r.1 = false ⦄ := by
  generalize hL : lengthsOf lengths.val = L
  have h15 : ∀ x ∈ L.toList, x ≤ 15 := hL ▸ toL15 lengths hle
  have hsz : L.size ≤ 288 := by rw [← hL, lengthsOf_size]; exact hlen
  have hlenL : lengths.val.length = L.size := by rw [← hL, lengthsOf_size]
  rw [build_codeOf L h15]
  unfold huffman.Huffman.build
  have hsm : huffman.SYMBOLS_MAX.val = 288 := by simp [huffman.SYMBOLS_MAX]
  have hB0 : B0Inv L (Array.repeat 16#usize 0#u16, 0#usize) := by
    refine ⟨by simp, fun l hl => ?_⟩
    have : (Array.repeat 16#usize 0#u16).val = List.replicate 16 0#u16 := rfl
    rw [this, getElem!_pos _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate]; rfl
  step*
  step with build_loop0_spec lengths L hL.symm hsz hle _ hB0 as ⟨a1, ha1⟩
  step*
  have hc2 : ∀ l, 1 ≤ l → l ≤ 15 → (a2.val[l]!).val = cnt L l := by
    intro l h1 h2; rw [a2_post, if_neg (by omega), ha1 l (by omega)]
  have hc20 : (a2.val[0]!).val = 0 := by rw [a2_post, if_pos rfl]; rfl
  have hB1 : B1Inv L longest := by
    refine ⟨by omega, fun l h1 h2 => by omega⟩
  step with build_loop1_spec L h15 a2 hc2 longest hB1 as ⟨longest1, hlg⟩
  have hl15 := (longestOf_spec L h15).1
  step*
  all_goals
    have hi2 : i2.val = longestOf L := by
      obtain ⟨x, hx, hxv⟩ := r_post (by rw [hlg, u32_max]; omega)
      rw [i2_post, hx]; simp only [core.result.Result.unwrap_or]; rw [hxv, hlg]
  · have h0 : longestOf L = 0 := by
      rw [← hlg]; have : longest1 = 0#usize := by assumption
      rw [this]; rfl
    have hz := (longest_zero_iff L h15).mp h0
    have hK : K L 15 ≤ 2 ^ 15 := by rw [K_of_zero L hz]; omega
    rw [if_pos (Or.inl h0)]
    refine (built_of_tab L h15 hK hsz
      { fast := to_slice_mut_back s1, counts := a2, firsts := self.firsts, offsets := self.offsets,
        symbols := self.symbols, longest := i2, alphabet := alphabet } alphabet rfl ?_ ?_)
    · refine ⟨by rw [hi2], fun hp => by omega⟩
    · intro p hp
      have hp' : p < 1024 := by cases alphabet <;> simp [slotsOf] at hp <;> omega
      dsimp only
      rw [to_slice_mut_back_post, from_fill self.fast s s_post s1 (by rw [s1_post, i3_post]) p hp']
      symm; apply uncovered L h15 hK
      intro t ht h0'
      have := hz L[t]! (by rw [getElem!_pos L t ht]; simp)
      omega
  · have h0 : longestOf L ≠ 0 := by
      rw [← hlg]; intro e; apply (show ¬ longest1 = 0#usize by assumption)
      exact u_ext' e
    have hB2 : B2Inv L (1#i32, 1#usize) := by
      refine ⟨by simp, by simp, ?_⟩
      simp [K_zero]
    step with build_loop2_spec L hsz i1 i1_post a2 hc2 _ hB2 as ⟨left, hleft⟩
    have hpw : (2 : Int) ^ 15 = 32768 := by norm_num
    have hpw' : (2 : Nat) ^ 15 = 32768 := by norm_num
    split
    · rename_i hneg
      have hneg' : left.val < 0 := hneg
      simp only [WP.spec_ok]
      rw [if_neg (by omega)]
      simp
    · rename_i hneg
      have hneg' : ¬ left.val < 0 := hneg
      split
      · rename_i hpos
        have hpos' : 0 < left.val := hpos
        rw [alph_eq_cl]; simp only [bind_ok]
        by_cases hcla : alphabet = .CodeLengths
        · subst hcla
          rw [if_pos (by rfl)]
          simp only [WP.spec_ok]
          rw [if_neg (by simp [oneBitAllowed]; omega)]
          simp
        · have hob : oneBitAllowed alphabet = true := by cases alphabet <;> simp_all [oneBitAllowed]
          rw [if_neg (by cases alphabet <;> simp_all [alphIdx])]
          split
          · rename_i h1
            have hne : longest1 ≠ 1#usize := by simpa using h1
            have h1' : longestOf L ≠ 1 := by
              rw [← hlg]; intro e; exact hne (usize_ext _ _ e)
            simp only [WP.spec_ok]
            rw [if_neg (by omega)]
            simp
          · rename_i h1
            have h1' : longestOf L = 1 := by
              rw [← hlg]; simpa using h1
            apply WP.spec_bind (fill_block self.fast)
            intro a3 ha3
            have hK : K L 15 ≤ 2 ^ 15 := by omega
            have hsl : slotsOf alphabet = 1024 ∨ ∀ t < L.size, L[t]! ≤ 10 := by
              left; cases alphabet <;> simp_all [slotsOf]
            step with place_spec L h15 hK lengths hL.symm hsz
              { fast := a3, counts := a2, firsts := self.firsts, offsets := self.offsets, symbols := self.symbols,
                longest := i2, alphabet := alphabet } hc20 hc2 hsl as ⟨r', hr'⟩
            rw [if_pos (Or.inr ⟨by omega, Or.inr ⟨hob, h1'⟩⟩)]
            refine built_after_place L h15 hK hsz alphabet _ r' hc2 hi2 rfl hr' ?_
            intro p hp hn
            dsimp only
            rw [ha3 p (by cases alphabet <;> simp [slotsOf] at hp <;> omega)]
            symm; apply uncovered L h15 hK
            intro t ht h0 hcv; exact hn ⟨t, ht, h0, hcv⟩
      · rename_i hpos
        have hpos' : ¬ 0 < left.val := hpos
        step*
        have hK2 : K L 15 = 2 ^ 15 := by omega
        have hK : K L 15 ≤ 2 ^ 15 := by omega
        have hsl : slotsOf alphabet = 1024 ∨ ∀ t < L.size, L[t]! ≤ 10 := by
          cases alphabet
          · right; intro t ht
            have := hcl rfl (lengths.val[t]!) (by rw [getElem!_pos _ _ (by omega)]; simp)
            rw [← hL, lengthsOf_get]; omega
          all_goals (left; simp [slotsOf])
        step with place_spec L h15 hK lengths hL.symm hsz
          { fast := self.fast, counts := a2, firsts := self.firsts, offsets := self.offsets, symbols := self.symbols,
            longest := i2, alphabet := alphabet } hc20 hc2 hsl as ⟨r', hr'⟩
        rw [if_pos (Or.inr ⟨hK, Or.inl hK2⟩)]
        refine built_after_place L h15 hK hsz alphabet _ r' hc2 hi2 rfl hr' ?_
        intro p hp hn
        exact absurd (complete_covers L h15 hK hK2 p) hn

end

section
open ControlFlow
set_option linter.deprecated false
/-! ## `complete`, the constant tables' builder -/

def CCInv (a : Std.Array Std.U32 1024#usize) (b pattern : Nat) (entry : Std.U32)
    (x : Std.Array Std.U32 1024#usize × Std.Usize) : Prop :=
  x.2.val % 2 ^ b = pattern ∧ pattern ≤ x.2.val ∧ x.2.val ≤ 2048 ∧
    ∀ q < 1024, x.1.val[q]! = if q % 2 ^ b = pattern ∧ q < x.2.val then entry else a.val[q]!

def CCPost (a : Std.Array Std.U32 1024#usize) (b pattern : Nat) (entry : Std.U32)
    (r : Std.Array Std.U32 1024#usize) : Prop :=
  ∀ q < 1024, r.val[q]! = if q % 2 ^ b = pattern then entry else a.val[q]!

@[step]
theorem complete_pattern_spec (a : Std.Array Std.U32 1024#usize) (bits : Std.U32) (entry : Std.U32)
    (pattern : Std.Usize) (hb : bits.val ≤ 10) (hrev : pattern.val < 2 ^ bits.val) :
    huffman.Huffman.complete_loop2_loop0 a bits entry pattern ⦃ r =>
      CCPost a bits.val pattern.val entry r ⦄ := by
  unfold huffman.Huffman.complete_loop2_loop0
  have hpw : 2 ^ bits.val ≤ 1024 := by
    calc 2 ^ bits.val ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) hb
      _ = 1024 := by norm_num
  have hpw0 : 0 < 2 ^ bits.val := Nat.two_pow_pos _
  have h0 : CCInv a bits.val pattern.val entry (a, pattern) := by
    refine ⟨Nat.mod_eq_of_lt hrev, le_refl _, by dsimp only; omega, ?_⟩
    intro q hq; dsimp only
    rw [if_neg]
    rintro ⟨h1, h2⟩
    have := Nat.mod_le q (2 ^ bits.val)
    omega
  refine loop_run _ (fun x : Std.Array Std.U32 1024#usize × Std.Usize => 2048 - x.2.val)
    (CCInv a bits.val pattern.val entry) (fun _ r => CCPost a bits.val pattern.val entry r) ?_ (a, pattern) h0
  rintro ⟨c, pt⟩ ⟨hpt, hge, hle, hc⟩
  dsimp only at hpt hge hle hc ⊢
  unfold huffman.Huffman.complete_loop2_loop0.body
  have hpow : (1 <<< bits.val) % Usize.size = 2 ^ bits.val := by
    rw [Nat.shiftLeft_eq, one_mul]; apply Nat.mod_eq_of_lt
    have : (1024 : Nat) < Usize.size := by
      cases System.Platform.numBits_eq <;> simp_all [Usize.size, Usize.numBits]
    omega
  step*
  all_goals try (have : 32 ≤ System.Platform.numBits := by cases System.Platform.numBits_eq <;> simp_all
                 omega)
  · have hlt : pt < i := by assumption
    have hlt' : pt.val < 1024 := by rw [← i_post]; exact hlt
    · simp only [Steps]
      have hiv : i1.val = 2 ^ bits.val := by rw [i1_post, hpow]
      unfold CCInv; dsimp only
      refine ⟨⟨?_, by omega, by omega, ?_⟩, by omega, fun r hr => hr⟩
      · rw [pattern1_post, hiv, Nat.add_mod_right]; exact hpt
      · intro q hq
        rw [a1_post, arr_set_get _ _ _ _ (by simp; omega), hc q hq]
        by_cases hqp : q = pt.val
        · subst hqp; rw [if_pos rfl, if_pos ⟨hpt, by rw [pattern1_post, hiv]; omega⟩]
        · rw [if_neg hqp]
          have : ¬ (pt.val < q ∧ q < pt.val + 2 ^ bits.val ∧ q % 2 ^ bits.val = pattern.val) := by
            rintro ⟨h1, h2, h3⟩
            have : q % 2 ^ bits.val = pt.val % 2 ^ bits.val := by rw [h3, hpt]
            have hd : 2 ^ bits.val ∣ q - pt.val := (Nat.modEq_iff_dvd' (by omega)).mp this.symm
            have := Nat.le_of_dvd (by omega) hd
            omega
          rw [pattern1_post, hiv]
          by_cases hcc : q % 2 ^ bits.val = pattern.val ∧ q < pt.val
          · rw [if_pos hcc, if_pos ⟨hcc.1, by omega⟩]
          · rw [if_neg hcc, if_neg]
            rintro ⟨h1, h2⟩
            rcases Nat.lt_or_ge q pt.val with h5 | h5
            · exact hcc ⟨h1, h5⟩
            · exact this ⟨by omega, h2, h1⟩
  · have hlt : ¬ pt < i := by assumption
    have hlt' : ¬ pt.val < 1024 := by rw [← i_post]; exact hlt
    simp only [WP.spec_ok, Steps]
    intro q hq
    rw [hc q hq]
    by_cases hcc : q % 2 ^ bits.val = pattern.val
    · rw [if_pos hcc, if_pos ⟨hcc, by omega⟩]
    · rw [if_neg hcc, if_neg (by tauto)]

open Classical in
def CInv (L : _root_.Array Nat) (a : huffman.Alphabet) (F0 : Std.Array Std.U32 1024#usize)
    (x : Std.Array Std.U32 1024#usize × Std.Array Std.U16 288#usize × Std.U16 × Std.Array Std.U16 16#usize ×
      Std.Array Std.U32 16#usize) : Prop :=
  x.2.2.1.val ≤ L.size ∧
  (∀ l, 1 ≤ l → l ≤ 15 → (x.2.2.2.1.val[l]!).val = idx L l + rU L x.2.2.1.val l ∧
    (x.2.2.2.2.val[l]!).val = nextCode L l + rU L x.2.2.1.val l) ∧
  (∀ t < x.2.2.1.val, 0 < L[t]! → (x.2.1.val[idx L L[t]! + rk L t]!).val = t) ∧
  (∀ q < 1024, x.1.val[q]! =
    if ∃ t < x.2.2.1.val, 0 < L[t]! ∧ covers L t q then fastOf (codeOf L) a q else F0.val[q]!)

open Classical in
def CPost (L : _root_.Array Nat) (a : huffman.Alphabet) (F0 : Std.Array Std.U32 1024#usize)
    (r : Std.Array Std.U32 1024#usize × Std.Array Std.U16 288#usize) : Prop :=
  (∀ t < L.size, 0 < L[t]! → (r.2.val[idx L L[t]! + rk L t]!).val = t) ∧
  (∀ q < 1024, r.1.val[q]! =
    if ∃ t < L.size, 0 < L[t]! ∧ covers L t q then fastOf (codeOf L) a q else F0.val[q]!)

theorem cast_us16 (x : Std.U16) : (UScalar.cast .Usize x).val = x.val :=
  cast_usize _ (by have := x.hBounds; simp [UScalarTy.numBits] at this; omega)

theorem cast_us8 (x : Std.U8) : (UScalar.cast .Usize x).val = x.val :=
  cast_usize _ (by have := x.hBounds; simp [UScalarTy.numBits] at this; omega)

theorem cast_us32 (x : Std.U32) : (UScalar.cast .Usize x).val = x.val :=
  cast_usize _ (by have := x.hBounds; simpa [UScalarTy.numBits] using this)

theorem cast_u32_8 (x : Std.U8) : (UScalar.cast .U32 x).val = x.val :=
  cast_u32 _ (by have := x.hBounds; simp [UScalarTy.numBits] at this; omega)

theorem fent_get (T : FT) (a s : Nat) (ha : a < T.val.length) (hs : s < (T.val[a]'ha).val.length) :
    ((T.val[a]'ha).val[s]'hs).val = fent T a s := by
  unfold fent
  rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hs]

section Lengths
variable (L : _root_.Array Nat) (h15 : ∀ x ∈ L.toList, x ≤ 15) (hK : K L 15 ≤ 2 ^ 15)

include h15 hK in
theorem complete_loop2_spec (lengths : Slice Std.U8) (hL : L = lengthsOf lengths.val) (hsz : L.size ≤ 288)
    (hpos : ∀ t < L.size, 0 < L[t]!) (h10 : ∀ t < L.size, L[t]! ≤ 10)
    (a : huffman.Alphabet) (F0 : Std.Array Std.U32 1024#usize)
    (x : Std.Array Std.U32 1024#usize × Std.Array Std.U16 288#usize × Std.U16 × Std.Array Std.U16 16#usize ×
      Std.Array Std.U32 16#usize) (hx : CInv L a F0 x) :
    huffman.Huffman.complete_loop2 lengths a x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 ⦃ r => CPost L a F0 r ⦄ := by
  unfold huffman.Huffman.complete_loop2
  refine loop_run _ (fun y : Std.Array Std.U32 1024#usize × Std.Array Std.U16 288#usize × Std.U16 ×
      Std.Array Std.U16 16#usize × Std.Array Std.U32 16#usize => L.size - y.2.2.1.val)
    (CInv L a F0) (fun _ r => CPost L a F0 r) ?_ x hx
  rintro ⟨fa, sy, sym, offs, nxt⟩ ⟨hk, hon, hsy, hfa⟩
  dsimp only at hk hon hsy hfa ⊢
  unfold huffman.Huffman.complete_loop2.body
  have hlen : lengths.val.length = L.size := by rw [hL, lengthsOf_size]
  have u16m : U16.max = 65535 := by simp [U16.max, U16.numBits]
  have hf : huffman.FAST_BITS.val = 10 := by simp [huffman.FAST_BITS]
  obtain ⟨T, hT, hP⟩ := fields_ok
  step*
  rotate_right
  · have hn : ¬ i < lengths.len := by assumption
    have hn' : ¬ i.val < lengths.len.val := hn
    rw [Slice.len_val, i_post, cast_us16] at hn'
    have : lengths.length = L.size := hlen
    have hk' : sym.val = L.size := by omega
    simp only [WP.spec_ok, Steps]
    rw [hk'] at hsy hfa
    exact ⟨hsy, hfa⟩
  all_goals
    try (have hsym : sym.val < L.size := (by
      have h' : i < lengths.len := by assumption
      have h'' : i.val < lengths.len.val := h'
      rw [Slice.len_val, i_post, cast_us16] at h''
      have : lengths.length = L.size := hlen
      omega))
  all_goals
    try (have e3 : i3.val = L[sym.val]! := (by
      rw [i3_post, gE, i2_post]; simp only [cast_us16]; rw [hL, lengthsOf_get]))
  all_goals try (have eb : bits.val = L[sym.val]! := (by rw [bits_post, cast_u32_8, e3]))
  all_goals try (have eat : «at».val = L[sym.val]! := (by rw [at_post, cast_us32, eb]))
  all_goals try (have hp0 := hpos sym.val hsym)
  all_goals try (have hl10 := h10 sym.val hsym)
  all_goals try (obtain ⟨hon1, hnx1⟩ := hon L[sym.val]! (by omega) (by omega))
  all_goals try (have ei4 : i4.val = idx L L[sym.val]! + rU L sym.val L[sym.val]! := (by
      rw [i4_post, gE]; simp only [eat]; exact hon1))
  all_goals try (have ei7 : i7.val = nextCode L L[sym.val]! + rU L sym.val L[sym.val]! := (by
      rw [i7_post, gE]; simp only [eat]; exact hnx1))
  all_goals try (have hrl := rU_lt L sym.val hsym)
  all_goals try (have hic := idx_cnt_le L L[sym.val]! hp0)
  all_goals try (have hKl : K L L[sym.val]! ≤ 2 ^ L[sym.val]! := K_le L _ 15 (by omega) hK)
  all_goals try (have hnk := nextCode_K L L[sym.val]!; rw [blCount_eq L _ hp0] at hnk)
  all_goals try (have hpw : 2 ^ L[sym.val]! ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) hl10)
  all_goals try (have hpw' : (2 : Nat) ^ 10 = 1024 := by norm_num)
  · show bits.val ≤ huffman.FAST_BITS.val
    rw [eb, hf]; exact hl10
  · rw [i5_post, cast_us16, ei4]; simp; omega
  · rw [ei4, u16m]; simp; omega
  · rw [i9_post, eb]; simp [UScalarTy.numBits]; omega
  · rw [ei7, u32_max]; simp; omega
  · rw [hT]; simp only [bind_ok]
    have er : reversed.val = msbFirst L[sym.val]! (nextCode L L[sym.val]! + rU L sym.val L[sym.val]!) := by
      rw [reversed_post, i8_post, i9_post, eb, ← ei7, show UScalarTy.U32.numBits = 32 from rfl,
        reverse_shift _ _ (by omega)]
    have hlt3 : alphIdx a < 3 := by cases a <;> simp [alphIdx]
    step*
    all_goals try (have e11 : i11.val = alphIdx a := by rw [i11_post, disc_val])
    all_goals try (have e12 : i12.val = sym.val := by rw [i12_post, cast_us16])
    all_goals try (rw [e11]; simp; omega)
    all_goals try (rw [e12]; simp; omega)
    · rw [pattern_post, cast_us32, er, eb]; exact msbFirst_lt _ _
    · have e13 : i13.val = fieldsOf a sym.val := by
        rw [i13_post, a6_post]
        rw [← fieldsOf_alph T hP a sym.val (by omega),
          show fent T (alphIdx a) sym.val = fent T i11.val i12.val by rw [e11, e12]]
        exact fent_get T _ _ _ _
      have hent : entry = entryOf a sym.val L[sym.val]! := by
        apply u32_ext
        rw [entryOf_val _ _ _ (by omega) (by omega), entry_post, UScalar.val_or, eb, e13]; rfl
      simp only [Steps]
      unfold CInv; dsimp only
      refine ⟨⟨by rw [symbol1_post]; omega, ?_, ?_, ?_⟩, by rw [symbol1_post]; omega, fun r hr => hr⟩
      · intro l hl1 hl15
        rw [a3_post, a4_post, arr_set_get _ _ _ _ (by simp; omega), arr_set_get _ _ _ _ (by simp; omega),
          symbol1_post, rU_succ, eat]
        obtain ⟨e1, e2⟩ := hon l hl1 hl15
        by_cases hlk : l = L[sym.val]!
        · rw [if_pos hlk, if_pos hlk, if_pos hlk.symm, i6_post, i10_post, ei4, ei7, hlk]; omega
        · rw [if_neg hlk, if_neg hlk, if_neg (Ne.symm hlk)]; omega
      · intro t ht htl
        rw [symbol1_post] at ht
        rw [a2_post, arr_set_get _ _ _ _ (by simp; rw [i5_post, cast_us16, ei4]; omega), i5_post, cast_us16, ei4]
        rcases Nat.lt_or_ge t sym.val with h | h
        · rw [if_neg (pos_ne L t sym.val h hsym htl hp0), hsy t h htl]
        · have : t = sym.val := by omega
          subst this; rw [if_pos (by rw [rk_rU])]
      · rw [symbol1_post]
        have hcan : nextCode L L[sym.val]! + rU L sym.val L[sym.val]! = canonical L sym.val := by
          rw [canonical_eq L sym.val hsym, rk_rU]
        apply fast_step L h15 hK a 1024 (le_refl _) fa a7 F0 sym.val hsym hp0 (Or.inl hl10) hfa
        intro q hq
        rw [a7_post q hq]
        unfold pcFast
        rw [if_pos hl10, pattern_post, cast_us32, er, eb, hcan, hent]
        by_cases hc : q % 2 ^ L[sym.val]! = msbFirst L[sym.val]! (canonical L sym.val)
        · rw [if_pos hc, if_pos ⟨hq, hc⟩]
        · rw [if_neg hc, if_neg (fun h => hc h.2)]

end Lengths

end

section
open ControlFlow
set_option linter.deprecated false
/-! ## `complete`'s counting and code loops -/

def C0Inv (L : _root_.Array Nat) (x : Std.Array Std.U16 16#usize × Std.U16) : Prop :=
  x.2.val ≤ L.size ∧ ∀ l < 16, (x.1.val[l]!).val = rU L x.2.val l

theorem complete_loop0_spec (lengths : Slice Std.U8) (L : _root_.Array Nat) (hL : L = lengthsOf lengths.val)
    (hsz : L.size ≤ 288) (hle : ∀ x ∈ lengths.val, x.val ≤ 15)
    (x : Std.Array Std.U16 16#usize × Std.U16) (hx : C0Inv L x) :
    huffman.Huffman.complete_loop0 lengths x.1 x.2 ⦃ r => ∀ l < 16, (r.val[l]!).val = cnt L l ⦄ := by
  unfold huffman.Huffman.complete_loop0
  refine loop_run _ (fun y : Std.Array Std.U16 16#usize × Std.U16 => L.size - y.2.val)
    (C0Inv L) (fun _ (r : Std.Array Std.U16 16#usize) => ∀ l < 16, (r.val[l]!).val = cnt L l) ?_ x hx
  rintro ⟨a, sym⟩ ⟨hk, ha⟩
  dsimp only at hk ha ⊢
  unfold huffman.Huffman.complete_loop0.body
  have hlen : lengths.val.length = L.size := by rw [hL, lengthsOf_size]
  have u16m : U16.max = 65535 := by simp [U16.max, U16.numBits]
  step*
  rotate_right
  · have hn : ¬ i < lengths.len := by assumption
    have hn' : ¬ i.val < lengths.len.val := hn
    rw [Slice.len_val, i_post, cast_us16] at hn'
    have : lengths.length = L.size := hlen
    simp only [WP.spec_ok, Steps]
    intro l hl
    rw [ha l hl, show sym.val = L.size by omega, rU_size]
  all_goals
    try (have hsym : sym.val < L.size := (by
      have h' : i < lengths.len := by assumption
      have h'' : i.val < lengths.len.val := h'
      rw [Slice.len_val, i_post, cast_us16] at h''
      have : lengths.length = L.size := hlen
      omega))
  all_goals try (have e3 : i3.val = L[sym.val]! := (by
      rw [i3_post, gE, i2_post]; simp only [cast_us16]; rw [hL, lengthsOf_get]))
  all_goals try (have hl15 : L[sym.val]! ≤ 15 := (by
      rw [hL, lengthsOf_get]; apply hle; rw [getElem!_pos _ _ (by omega)]; simp))
  all_goals try (have e4 : i4.val = L[sym.val]! := (by rw [i4_post, cast_us8, e3]))
  · rw [e4]; simp; omega
  · rw [i5_post, gE, e4, u16m, ha _ (by omega)]
    have := rU_le L sym.val L[sym.val]! (by omega)
    have := cnt_le L L[sym.val]!
    simp; omega
  · rw [e4]; simp; omega
  · simp only [Steps]
    unfold C0Inv; dsimp only
    refine ⟨⟨by rw [symbol1_post]; omega, ?_⟩, by rw [symbol1_post]; omega, fun r hr => hr⟩
    intro l hl
    rw [a1_post, arr_set_get _ _ _ _ (by simp; omega), symbol1_post, rU_succ]
    split
    · rename_i he
      rw [i6_post, i5_post, gE, ← he, ha _ hl, if_pos (by omega)]
    · rename_i he
      rw [ha _ hl, if_neg (by omega)]; rfl

theorem hcast_i32_u16 (x : Std.U16) : (UScalar.hcast .I32 x).val = x.val := by
  rw [UScalar.hcast_val_eq]
  have hx : x.val < 65536 := by have := x.hBounds; simpa [UScalarTy.numBits] using this
  have : Int.bmod (x.val : Int) (2 ^ IScalarTy.I32.numBits) = Int.bmod x.val 4294967296 := by
    congr 1
  rw [this]
  unfold Int.bmod
  dsimp only; push_cast; split <;> omega

abbrev C1St := Std.U32 × Std.Array Std.U16 16#usize × Std.Array Std.U32 16#usize × Std.U32 × Std.I32 × Std.U32

def C1Inv (L : _root_.Array Nat) (x : C1St) : Prop :=
  1 ≤ x.2.2.2.2.2.val ∧ x.2.2.2.2.2.val ≤ 16 ∧
  (∀ j, 1 ≤ j → j ≤ x.2.2.2.2.2.val → j ≤ 15 → (x.2.1.val[j]!).val = idx L j) ∧
  (∀ j, 1 ≤ j → j < x.2.2.2.2.2.val → (x.2.2.1.val[j]!).val = nextCode L j) ∧
  x.2.2.2.1.val = nextCode L (x.2.2.2.2.2.val - 1) ∧
  x.2.2.2.2.1.val = 2 ^ (x.2.2.2.2.2.val - 1) - (K L (x.2.2.2.2.2.val - 1) : Int) ∧
  x.1.val < x.2.2.2.2.2.val ∧ x.1.val ≤ 15 ∧
  (∀ l, x.1.val < l → l < x.2.2.2.2.2.val → cnt L l = 0) ∧ (x.1.val = 0 ∨ cnt L x.1.val ≠ 0)

def C1Post (L : _root_.Array Nat)
    (r : Std.U32 × Std.Array Std.U16 16#usize × Std.Array Std.U32 16#usize × Std.I32) : Prop :=
  r.1.val = longestOf L ∧
  (∀ l, 1 ≤ l → l ≤ 15 → (r.2.1.val[l]!).val = idx L l ∧ (r.2.2.1.val[l]!).val = nextCode L l) ∧
  r.2.2.2.val = 2 ^ 15 - (K L 15 : Int)

theorem complete_loop1_spec (L : _root_.Array Nat) (h15 : ∀ x ∈ L.toList, x ≤ 15) (hK : K L 15 ≤ 2 ^ 15)
    (hsz : L.size ≤ 288) (a : Std.Array Std.U16 16#usize) (hc0 : (a.val[0]!).val = 0)
    (ha : ∀ l, 1 ≤ l → l ≤ 15 → (a.val[l]!).val = cnt L l) (x : C1St) (hx : C1Inv L x) :
    huffman.Huffman.complete_loop1 a x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2
      ⦃ r => C1Post L r ⦄ := by
  unfold huffman.Huffman.complete_loop1
  refine loop_run _ (fun y : C1St => 16 - y.2.2.2.2.2.val) (C1Inv L) (fun _ r => C1Post L r) ?_ x hx
  rintro ⟨i, offs, nx, code, left, len⟩ ⟨h1, h16, ho, hn, hcode, hleft, hi, hi15, hab, hst⟩
  dsimp only at h1 h16 ho hn hcode hleft hi hi15 hab hst ⊢
  unfold huffman.Huffman.complete_loop1.body
  have hcm : huffman.CODE_BITS_MAX.val = 15 := by simp [huffman.CODE_BITS_MAX]
  have u16m : U16.max = 65535 := by simp [U16.max, U16.numBits]
  split
  · rename_i hle
    have hle' : len.val ≤ 15 := by have : len.val ≤ huffman.CODE_BITS_MAX.val := hle; omega
    have hb : (a.val[len.val - 1]!).val = blCount L (len.val - 1) := by
      by_cases h0 : len.val - 1 = 0
      · rw [h0, hc0, blCount_zero]
      · rw [ha _ (by omega) (by omega), blCount_eq L _ (by omega)]
    have hcl := ha len.val (by omega) hle'
    have hcl' := cnt_le L len.val
    have hk := nextCode_K L (len.val - 1)
    have hKl : K L (len.val - 1) ≤ 2 ^ (len.val - 1) := K_le L _ 15 (by omega) hK
    have hKl' : K L len.val ≤ 2 ^ len.val := K_le L _ 15 (by omega) hK
    have hpw : 2 ^ (len.val - 1) ≤ 2 ^ 15 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpw' : (2 : Nat) ^ 15 = 32768 := by norm_num
    have hns := nextCode_succ L (len.val - 1)
    rw [show len.val - 1 + 1 = len.val by omega] at hns
    have hKs := K_succ L (len.val - 1)
    rw [show len.val - 1 + 1 = len.val by omega, blCount_eq L _ (by omega)] at hKs
    have hps : (2 : Nat) ^ len.val = 2 * 2 ^ (len.val - 1) := by
      rw [← Nat.pow_succ']; congr 1; omega
    have hsucc := idx_succ L len.val
    rw [blCount_eq L _ (by omega)] at hsucc
    have hic := idx_cnt_le L len.val (by omega)
    have hi32 : I32.min = -2147483648 ∧ I32.max = 2147483647 := by
      exact ⟨I32.min_eq, I32.max_eq⟩
    have hK0 : (K L (len.val - 1) : Int) ≤ 2 ^ (len.val - 1) := by exact_mod_cast hKl
    have hpwi : (2 : Int) ^ (len.val - 1) ≤ 32768 := by exact_mod_cast (hpw.trans (by norm_num))
    have hcli : (cnt L len.val : Int) ≤ 288 := by exact_mod_cast (hcl'.trans hsz)
    step*
    have hat : «at».val = len.val := by rw [at_post, cast_us32]
    have hof : (if i1 < i2 then do
            let i3 ← offs.index_usize «at»
            let i4 ← a.index_usize «at»
            let i5 ← i3 + i4
            offs.update i1 i5
          else ok offs) ⦃ o => ∀ j, 1 ≤ j → j ≤ len.val + 1 → j ≤ 15 → (o.val[j]!).val = idx L j ⦄ := by
      split
      · rename_i hlt
        have hlt' : i1.val < i2.val := hlt
        step*
        · rw [i3_post, i4_post, gE, gE, hat, ho _ (by omega) (le_refl _) hle', hcl, u16m]; omega
        · rw [o_post, arr_set_get _ _ _ _ (by simp; omega)]
          split
          · rename_i he
            rw [i5_post, i3_post, i4_post, gE, gE, hat, ho _ (by omega) (le_refl _) hle', hcl, he,
              i1_post, hat, hsucc]
          · rename_i he
            exact ho j j_post (by rw [i1_post, hat] at he; omega) j_post2
      · rename_i hlt
        have hlt' : ¬ i1.val < i2.val := hlt
        simp only [WP.spec_ok]
        intro j hj1 hj2 hj3
        exact ho j hj1 (by rw [i1_post, hat, i2_post] at *; omega) hj3
    apply WP.spec_bind hof
    intro offs1 hoffs1
    step*
    all_goals try (have e5 : i5.val = blCount L (len.val - 1) := (by
      rw [i5_post, cast_u32 _ (by rw [i4_post, gE, i3_post, hat, hb]; omega), i4_post, gE, i3_post, hat, hb]))
    all_goals try (have e9 : i9.val = (cnt L len.val : Int) := (by
      rw [i9_post, hcast_i32_u16, i8_post, gE, hat, hcl]))
    · rw [e5, hcode, u32_max]; omega
    · rw [i7_post, e9, hleft, hi32.1]; omega
    · rw [i7_post, e9, hleft, hi32.2]; omega
    · have hc1 : code1.val = nextCode L len.val := by
        rw [code1_post, i6_post, hcode, e5, Nat.shiftLeft_eq, u32_size]
        omega
      have hl1 : left1.val = 2 ^ len.val - (K L len.val : Int) := by
        rw [left1_post, i7_post, e9, hleft]
        have hps' : (2 : Int) ^ len.val = 2 * 2 ^ (len.val - 1) := by exact_mod_cast hps
        have hKs' : (K L len.val : Int) = 2 * K L (len.val - 1) + cnt L len.val := by exact_mod_cast hKs
        rw [hps', hKs']; ring
      have hna : ∀ j, 1 ≤ j → j < len.val + 1 → (a1.val[j]!).val = nextCode L j := by
        intro j hj1 hj2
        rw [a1_post, arr_set_get _ _ _ _ (by simp; omega)]
        split
        · rename_i he; rw [hc1, he, hat]
        · rename_i he; exact hn j hj1 (by omega)
      have e8 : i8.val = cnt L len.val := by rw [i8_post, gE, hat, hcl]
      split
      · rename_i hnz
        have hnz' : cnt L len.val ≠ 0 := by
          intro hc
          have : i8 = 0#u16 := u16_ext _ _ (by rw [e8, hc]; rfl)
          simp [this] at hnz
        step*
        simp only [Steps]
        unfold C1Inv; dsimp only
        refine ⟨⟨by omega, by omega, fun j h1 h2 h3 => hoffs1 j h1 (by omega) h3,
          fun j h1 h2 => hna j h1 (by omega), ?_, ?_,
          by omega, by omega, fun l h1 h2 => by omega, Or.inr hnz'⟩, by omega, fun r hr => hr⟩
        · rw [hc1, length1_post]; rfl
        · rw [hl1, length1_post]; rfl
      · rename_i hnz
        have hz : cnt L len.val = 0 := by
          have : i8.val = 0 := by simpa using hnz
          omega
        step*
        simp only [Steps]
        unfold C1Inv; dsimp only
        refine ⟨⟨by omega, by omega, fun j h1 h2 h3 => hoffs1 j h1 (by omega) h3,
          fun j h1 h2 => hna j h1 (by omega), ?_, ?_,
          by omega, by omega, ?_, hst⟩, by omega, fun r hr => hr⟩
        · rw [hc1, length1_post]; rfl
        · rw [hl1, length1_post]; rfl
        · intro l h1 h2
          rcases Nat.lt_or_ge l len.val with h | h
          · exact hab l h1 h
          · rw [show l = len.val by omega]; exact hz

  · rename_i hle
    have hle' : ¬ len.val ≤ 15 := by
      intro h; apply hle; show len.val ≤ huffman.CODE_BITS_MAX.val; omega
    simp only [WP.spec_ok, Steps]
    have hl16 : len.val = 16 := by omega
    refine ⟨longest_eq L h15 i.val hi15 (fun l h1 h2 => hab l h1 (by omega)) hst, ?_, ?_⟩
    · intro l hl1 hl2
      exact ⟨ho l hl1 (by omega) hl2, hn l hl1 (by omega)⟩
    · rw [hleft, hl16]

theorem empty_counts : huffman.Huffman.EMPTY.counts = Std.Array.repeat 16#usize 0#u16 := by
  unfold huffman.Huffman.EMPTY; rfl

theorem empty_longest : huffman.Huffman.EMPTY.longest = 0#u32 := by
  unfold huffman.Huffman.EMPTY; rfl

theorem repeat_get {α : Type} [Inhabited α] (n : Std.Usize) (v : α) (l : Nat) (hl : l < n.val) :
    (Std.Array.repeat n v).val[l]! = v := by
  rw [Std.Array.repeat_val, getElem!_pos _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate]

theorem lengths_le (lengths : Slice Std.U8) (L : _root_.Array Nat) (hL : L = lengthsOf lengths.val)
    (h10 : ∀ t < L.size, L[t]! ≤ 10) : ∀ x ∈ lengths.val, x.val ≤ 10 := by
  intro x hx
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hx
  have hts : t < L.size := by rw [hL, lengthsOf_size]; exact ht
  have := h10 t hts
  rw [hL, lengthsOf_get, ← gE _ _ ht] at this
  exact this

theorem L_le (L : _root_.Array Nat) (h10 : ∀ t < L.size, L[t]! ≤ 10) : ∀ x ∈ L.toList, x ≤ 15 := by
  intro x hx
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hx
  have ht' : t < L.size := by simpa using ht
  have := h10 t ht'
  rw [getElem!_pos L t ht'] at this
  simp only [Array.getElem_toList]; omega

/-- `Huffman::complete` on lengths each from 1 to 10 whose code is complete builds that code. -/
theorem complete_spec (lengths : Slice Std.U8) (alphabet : huffman.Alphabet) (L : _root_.Array Nat)
    (hL : L = lengthsOf lengths.val) (hsz : L.size ≤ 288) (hpos : ∀ t < L.size, 0 < L[t]!)
    (h10 : ∀ t < L.size, L[t]! ≤ 10) (hK2 : K L 15 = 2 ^ 15) :
    huffman.Huffman.complete lengths alphabet ⦃ h => Built h (codeOf L) alphabet ⦄ := by
  have h15 := L_le L h10
  have hle : ∀ x ∈ lengths.val, x.val ≤ 15 := fun x hx => (lengths_le lengths L hL h10 x hx).trans (by omega)
  have hK : K L 15 ≤ 2 ^ 15 := by omega
  unfold huffman.Huffman.complete
  have hC0 : C0Inv L (huffman.Huffman.EMPTY.counts, 0#u16) := by
    refine ⟨by simp, fun l hl => ?_⟩
    rw [empty_counts, repeat_get _ _ _ (by simp; omega)]; rfl
  step with complete_loop0_spec lengths L hL hsz hle _ hC0 as ⟨a0, ha0⟩
  step*
  have hc0 : (a1.val[0]!).val = 0 := by rw [a1_post, if_pos rfl]; rfl
  have hc : ∀ l, 1 ≤ l → l ≤ 15 → (a1.val[l]!).val = cnt L l := by
    intro l h1 h2; rw [a1_post, if_neg (by omega), ha0 l (by omega)]
  have hC1 : C1Inv L (huffman.Huffman.EMPTY.longest, Std.Array.repeat 16#usize 0#u16,
      Std.Array.repeat 16#usize 0#u32, 0#u32, 1#i32, 1#u32) := by
    unfold C1Inv; dsimp only
    refine ⟨by simp, by simp, ?_, fun j h1 h2 => by simp at h2; omega, ?_, ?_, ?_, ?_,
      fun l h1 h2 => by simp at h2; rw [empty_longest] at h1; simp at h1; omega, ?_⟩
    · intro j h1 h2 h3
      have : j = 1 := by simp at h2; omega
      subst this
      rw [repeat_get _ _ _ (by simp)]
      simp [idx, blCount]
    · simp [nextCode]
    · simp [K_zero]
    · rw [empty_longest]; simp
    · rw [empty_longest]; simp
    · rw [empty_longest]; left; rfl
  step with complete_loop1_spec L h15 hK hsz a1 hc0 hc _ hC1 as ⟨i, offsets1, next1, left, hp1⟩
  obtain ⟨hi, hon, hlft⟩ := hp1
  have hl0 : left = 0#i32 := by
    have : left.val = 0 := by rw [hlft, hK2]; simp
    scalar_tac
  have hC2 : CInv L alphabet huffman.Huffman.EMPTY.fast
      (huffman.Huffman.EMPTY.fast, huffman.Huffman.EMPTY.symbols, 0#u16, offsets1, next1) := by
    unfold CInv; dsimp only
    refine ⟨by simp, fun l h1 h2 => ?_, fun t ht => by simp at ht, fun q hq => by simp⟩
    rw [show (0#u16 : Std.U16).val = 0 from rfl, rU_zero, Nat.add_zero, Nat.add_zero]
    exact ⟨(hon l h1 h2).1, (hon l h1 h2).2⟩
  step*
  step with complete_loop2_spec L h15 hK lengths hL hsz hpos h10 alphabet huffman.Huffman.EMPTY.fast _ hC2
    as ⟨a2, a3, hp2⟩
  try simp only [WP.spec_ok]
  refine built_of_tab L h15 hK hsz _ alphabet rfl ⟨hi, fun _ => ⟨?_, ?_⟩⟩ ?_
  · intro l h1 h2
    exact ⟨hc l h1 h2, (hon l h1 h2).2, (hon l h1 h2).1⟩
  · intro l q h1 h2 hq
    obtain ⟨t, ht, hts, htl, hrk⟩ := symbols_rank L l q h1 h2 hq
    rw [ht, ← htl, ← hrk]
    exact hp2.1 t hts (by omega)
  · intro p hp
    dsimp only
    rw [hp2.2 p (by cases alphabet <;> simp [slotsOf] at hp <;> omega),
      if_pos (complete_covers L h15 hK hK2 p)]

end

section
open ControlFlow
set_option linter.deprecated false
/-! ## The fixed codes -/

/-- RFC 1951 section 3.2.6: the fixed literal/length code's length of symbol `s`. -/
def fixedLengthOf (s : Nat) : Nat :=
  if s < 144 then 8 else if s < 256 then 9 else if s < 280 then 7 else 8

/-- The fixed literal/length code's lengths, as `Spec.fixedLiterals` builds them. -/
def Lfix : _root_.Array Nat := ((List.range 288).map fixedLengthOf).toArray

theorem fixedLiterals_eq : fixedLiterals = (Code.build Lfix false).get! := rfl

theorem fixedDistances_eq : fixedDistances = (Code.build (_root_.Array.replicate 32 5) false).get! := rfl

theorem Lfix_size : Lfix.size = 288 := by simp [Lfix]

theorem Lfix_get (t : Nat) (ht : t < 288) : Lfix[t]! = fixedLengthOf t := by
  rw [getElem!_pos Lfix t (by rw [Lfix_size]; exact ht)]
  simp [Lfix]

theorem Lfix_K : K Lfix 15 = 2 ^ 15 := by decide +kernel

theorem Ldist_K : K (_root_.Array.replicate 32 5) 15 = 2 ^ 15 := by decide +kernel

theorem lengthsOf_eq (l : List Std.U8) (L : _root_.Array Nat) (hs : l.length = L.size)
    (h : ∀ t < L.size, (l[t]!).val = L[t]!) : lengthsOf l = L := by
  apply _root_.Array.ext
  · rw [lengthsOf_size]; exact hs
  · intro i h1 h2
    have e := lengthsOf_get l i
    rw [getElem!_pos (lengthsOf l) i h1] at e
    rw [e, h i h2, getElem!_pos L i h2]

def FLInv (x : Std.Array Std.U8 288#usize × Std.Usize) : Prop :=
  144 ≤ x.2.val ∧ x.2.val ≤ 288 ∧
    ∀ s < 288, (x.1.val[s]!).val = if s < x.2.val then fixedLengthOf s else 8

theorem fixed_lengths_spec :
    huffman.FIXED_LITERAL_LENGTHS ⦃ A => ∀ s < 288, (A.val[s]!).val = fixedLengthOf s ⦄ := by
  unfold huffman.FIXED_LITERAL_LENGTHS huffman.FIXED_LITERAL_LENGTHS_loop
  have h0 : FLInv (Std.Array.repeat 288#usize 8#u8, 144#usize) := by
    refine ⟨by simp, by simp, fun s hs => ?_⟩
    rw [repeat_get _ _ _ (by simp; omega)]
    dsimp only
    split
    · rename_i h; simp at h; unfold fixedLengthOf; rw [if_pos h]; rfl
    · rfl
  refine loop_run _ (fun y : Std.Array Std.U8 288#usize × Std.Usize => 288 - y.2.val)
    FLInv (fun _ (A : Std.Array Std.U8 288#usize) => ∀ s < 288, (A.val[s]!).val = fixedLengthOf s) ?_ _ h0
  rintro ⟨A, at'⟩ ⟨h1, h2, hA⟩
  dsimp only at h1 h2 hA ⊢
  unfold huffman.FIXED_LITERAL_LENGTHS_loop.body
  have hfl : huffman.FIXED_LITERALS.val = 288 := by simp [huffman.FIXED_LITERALS]
  split
  · rename_i hlt
    have hlt' : at'.val < 288 := by rw [← hfl]; exact hlt
    have hv : ∀ (v : Std.U8), v.val = fixedLengthOf at'.val →
        (do let a ← Std.Array.update A at' v; let at1 ← at' + 1#usize; ok (cont (a, at1)) :
          Result (ControlFlow (Std.Array Std.U8 288#usize × Std.Usize) (Std.Array Std.U8 288#usize)))
          ⦃ c => Steps FLInv (fun y => 288 - y.2.val)
            (fun _ (A : Std.Array Std.U8 288#usize) => ∀ s < 288, (A.val[s]!).val = fixedLengthOf s)
            (A, at') c ⦄ := by
      intro v hv
      step*
      simp only [Steps]
      unfold FLInv; dsimp only
      refine ⟨⟨by omega, by omega, fun s hs => ?_⟩, by omega, fun r hr => hr⟩
      rw [a_post, arr_set_get _ _ _ _ (by simp; omega)]
      split
      · rename_i he; rw [if_pos (by omega), hv, he]
      · rename_i he
        rw [hA s hs]
        by_cases hs' : s < at'.val
        · rw [if_pos hs', if_pos (by omega)]
        · rw [if_neg hs', if_neg (by omega)]
    split
    · rename_i h256
      have : at'.val < 256 := h256
      simp only [bind_ok]
      exact hv 9#u8 (by unfold fixedLengthOf; rw [if_neg (by omega), if_pos this]; rfl)
    · rename_i h256
      have : ¬ at'.val < 256 := h256
      split
      · rename_i h280
        have : at'.val < 280 := h280
        simp only [bind_ok]
        exact hv 7#u8 (by unfold fixedLengthOf; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; rfl)
      · rename_i h280
        have : ¬ at'.val < 280 := h280
        simp only [bind_ok]
        exact hv 8#u8 (by unfold fixedLengthOf; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; rfl)
  · rename_i hlt
    have hlt' : ¬ at'.val < 288 := by rw [← hfl]; exact hlt
    simp only [WP.spec_ok, Steps]
    intro s hs
    rw [hA s hs, if_pos (by omega)]

theorem Lfix_bounds (t : Nat) (ht : t < Lfix.size) : 0 < Lfix[t]! ∧ Lfix[t]! ≤ 10 := by
  rw [Lfix_size] at ht
  rw [Lfix_get t ht]; unfold fixedLengthOf
  split_ifs <;> omega

theorem Ldist_get (t : Nat) (ht : t < 32) : (_root_.Array.replicate 32 5)[t]! = 5 := by
  rw [getElem!_pos _ t (by simpa using ht)]; simp

theorem fixedLiterals_codeOf : fixedLiterals = codeOf Lfix := by
  have h15 := L_le Lfix (fun t ht => (Lfix_bounds t ht).2)
  rw [fixedLiterals_eq, build_codeOf Lfix h15, if_pos (Or.inr ⟨by rw [Lfix_K], Or.inl Lfix_K⟩)]
  rfl

theorem fixedDistances_codeOf : fixedDistances = codeOf (_root_.Array.replicate 32 5) := by
  have h15 := L_le (_root_.Array.replicate 32 5) (fun t ht => by
    rw [Ldist_get t (by simpa using ht)]; omega)
  rw [fixedDistances_eq, build_codeOf _ h15, if_pos (Or.inr ⟨by rw [Ldist_K], Or.inl Ldist_K⟩)]
  rfl

theorem to_slice_val' {α : Type} {n : Std.Usize} (A : Std.Array α n) :
    (Std.Array.to_slice A).val = A.val := by
  simp [Std.Array.to_slice, Slice.from_val]

theorem fixed_literal_code_ok :
    ∃ h, huffman.FIXED_LITERAL_CODE = ok h ∧ Built h fixedLiterals .Literals := by
  unfold huffman.FIXED_LITERAL_CODE
  obtain ⟨A, hA, hAp⟩ := ok_of_spec fixed_lengths_spec
  rw [hA]
  simp only [bind_ok, lift]
  have hL : Lfix = lengthsOf (Std.Array.to_slice A).val := by
    symm; apply lengthsOf_eq
    · rw [to_slice_val', A.property, Lfix_size]; rfl
    · intro t ht
      rw [Lfix_size] at ht
      rw [to_slice_val', hAp t ht, Lfix_get t ht]
  obtain ⟨h, hh, hb⟩ := ok_of_spec (complete_spec (Std.Array.to_slice A) .Literals Lfix hL
    (by rw [Lfix_size]) (fun t ht => (Lfix_bounds t ht).1) (fun t ht => (Lfix_bounds t ht).2) Lfix_K)
  exact ⟨h, hh, by rw [fixedLiterals_codeOf]; exact hb⟩

theorem fixed_distance_code_ok :
    ∃ h, huffman.FIXED_DISTANCE_CODE = ok h ∧ Built h fixedDistances .Distances := by
  unfold huffman.FIXED_DISTANCE_CODE
  simp only [bind_ok, lift]
  have hL : _root_.Array.replicate 32 5 = lengthsOf (Std.Array.to_slice (Std.Array.repeat 32#usize 5#u8)).val := by
    symm; apply lengthsOf_eq
    · rw [to_slice_val']; simp
    · intro t ht
      simp at ht
      rw [to_slice_val', repeat_get _ _ _ (by simp; omega), Ldist_get t ht]; rfl
  obtain ⟨h, hh, hb⟩ := ok_of_spec (complete_spec _ .Distances _ hL
    (by simp) (fun t ht => by rw [Ldist_get t (by simpa using ht)]; omega)
    (fun t ht => by rw [Ldist_get t (by simpa using ht)]; omega) Ldist_K)
  exact ⟨h, hh, by rw [fixedDistances_codeOf]; exact hb⟩

end

section
open ControlFlow
set_option linter.deprecated false
/-! ## The pair table: bit facts and the code's slots -/

theorem orAdd (x y k : Nat) (hx : x < 2 ^ k) : x ||| y <<< k = x + y * 2 ^ k := by
  rw [Nat.lor_comm, ← Nat.shiftLeft_add_eq_or_of_lt hx, Nat.shiftLeft_eq]; omega

theorem and64_mod (n : Nat) : n &&& 64 = (n % 128) &&& 64 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_and, show (128 : Nat) = 2 ^ 7 from rfl, Nat.testBit_mod_two_pow,
    show (64 : Nat) = 2 ^ 6 from rfl, Nat.testBit_two_pow]
  by_cases h : 6 = i
  · subst h; simp
  · simp [h]

theorem and64_small : ∀ m < 128, (m &&& 64 = 0 ↔ m < 64) := by decide

theorem and64_iff (n : Nat) : n &&& 64 = 0 ↔ n % 128 < 64 := by
  rw [and64_mod]; exact and64_small _ (Nat.mod_lt _ (by omega))

theorem find_pos (code : Code) (x s len : Nat) (h : find code x = some (s, len)) : 1 ≤ len := by
  rw [find_fm, fm_some] at h
  obtain ⟨m, rfl, -⟩ := h
  omega

/-- A literal/length table entry, for any symbol: its length, whether it is a literal's, and a
literal's value. -/
theorem entL (s len : Nat) (hl : len ≤ 15) :
    (entryOf .Literals s len).val % 16 = len ∧
      ((entryOf .Literals s len).val &&& 64 = 0 ↔ s < 256) ∧
      (s < 256 → (entryOf .Literals s len).val = len + s * 256) := by
  by_cases hs : s < 288
  · rw [entryOf_val _ s len hs (by omega)]
    have h1 := entN_mod .Literals s len hs (by omega)
    refine ⟨by omega, (lit_facts s hs len (by omega)).2.2.2, fun h => ?_⟩
    unfold entN
    simp only [fieldsOf, if_pos h]
    exact orAdd len s 8 (by omega)
  · have hf : fieldsOf .Literals s = s <<< 8 ||| 192 := by
      simp only [fieldsOf, if_neg (show ¬ s < 256 by omega), if_neg (show ¬ (257 ≤ s ∧ s < 286) by omega)]
    have hv : len ||| fieldsOf .Literals s = (len + 192) + s * 256 := by
      rw [hf, Nat.lor_comm (s <<< 8), ← Nat.lor_assoc,
        show len ||| 192 = len + 192 by
          show len ||| 3 <<< 6 = len + 192
          rw [orAdd len 3 6 (by omega)]; rfl]
      exact orAdd (len + 192) s 8 (by omega)
    have hval : (entryOf .Literals s len).val = ((len + 192) + s * 256) % 2 ^ 32 := by
      unfold entryOf; simp [UScalar.val]
      rw [show (4294967296 : Nat) = 2 ^ 32 from rfl, ← Nat.or_mod_two_pow, hv]
    refine ⟨by rw [hval]; omega, ?_, fun h => absurd h (by omega)⟩
    rw [and64_iff, hval]
    constructor
    · intro h; omega
    · intro h; omega

theorem walk_used : walkEntry.val % 16 = 0 := by rw [walkEntry_val]
theorem walk_lit : ¬ (walkEntry.val &&& 64 = 0) := by rw [walkEntry_val]; decide

/-- What the fast table's entry of a slot is made of, for the literal/length code. -/
theorem fastL (code : Code) (p : Nat) :
    ((fastOf code .Literals p).val % 16 = 0 ∨ ¬ ((fastOf code .Literals p).val &&& 64 = 0) ∧
      ∀ s len, find code p = some (s, len) → len ≤ 10 → 256 ≤ s) ∨
    ∃ b u, find code p = some (b, u) ∧ 1 ≤ u ∧ u ≤ 10 ∧ b < 256 ∧
      (fastOf code .Literals p).val = u + b * 256 := by
  rcases fastOf_cases code .Literals p with hw | ⟨s, len, hf, hl, he⟩
  · left; left; rw [hw]; exact walk_used
  · have hp := find_pos code p s len hf
    obtain ⟨e1, e2, e3⟩ := entL s len (by omega)
    by_cases hs : s < 256
    · right; exact ⟨s, len, hf, hp, hl, hs, by rw [he]; exact e3 hs⟩
    · left; right
      refine ⟨by rw [he, e2]; exact hs, fun s' len' hf' _ => ?_⟩
      rw [hf] at hf'; cases hf'; omega

/-- The slot of the fast table whose first code a pair slot `s` starts with, when that code is a
literal's of at most ten bits: the code's bits, `s` modulo its span. -/
def wr (code : Code) (s : Nat) : Option Nat :=
  match find code s with
  | some (b, u) => if b < 256 ∧ u ≤ 10 then some (s % 2 ^ u) else none
  | none => none

theorem wr_some (code : Code) (s w : Nat) (h : wr code s = some w) :
    ∃ b u, find code s = some (b, u) ∧ b < 256 ∧ 1 ≤ u ∧ u ≤ 10 ∧ w = s % 2 ^ u ∧
      find code w = some (b, u) := by
  unfold wr at h
  cases hf : find code s with
  | none => rw [hf] at h; simp at h
  | some r =>
    obtain ⟨b, u⟩ := r
    rw [hf] at h
    simp only at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h
      refine ⟨b, u, rfl, hc.1, find_pos code s b u hf, hc.2, h.symm, ?_⟩
      rw [← h]; exact (find_mod code s u b u (le_refl _)).mpr hf
    · simp at h

theorem wr_none (code : Code) (s : Nat) (h : wr code s = none) : pairOf code s = ⟨BitVec.ofNat _ 64⟩ := by
  unfold wr at h; unfold pairOf
  cases hf : find code s with
  | none => rfl
  | some r =>
    obtain ⟨b, u⟩ := r
    rw [hf] at h
    simp only at h ⊢
    split at h
    · simp at h
    · rename_i hc; rw [if_neg hc]

theorem wr_of_mod (code : Code) (P b u : Nat) (hP : find code P = some (b, u)) (hb : b < 256) (hu : u ≤ 10)
    (s : Nat) (hs : s % 2 ^ u = P) : find code s = some (b, u) ∧ wr code s = some P := by
  have hf : find code s = some (b, u) := (find_mod code s u b u (le_refl _)).mp (hs ▸ hP)
  refine ⟨hf, ?_⟩
  unfold wr; rw [hf]; simp only; rw [if_pos ⟨hb, hu⟩, hs]

theorem wr_ne (code : Code) (P b u : Nat) (hP : find code P = some (b, u)) (s : Nat)
    (hs : s % 2 ^ u ≠ P) : wr code s ≠ some P := by
  intro h
  obtain ⟨b', u', hf, -, -, -, hw, hf'⟩ := wr_some code s P h
  rw [hP] at hf'; cases hf'
  exact hs hw.symm

theorem pairV (u v b c : Nat) (huv : u + v < 128) (hb : b < 256) :
    (u + v) ||| 128 ||| b <<< 8 ||| c <<< 16 = (u + v) + 128 + b * 256 + c * 65536 := by
  rw [show (128 : Nat) = 1 <<< 7 from rfl, orAdd _ 1 7 (by omega), orAdd _ b 8 (by omega),
    orAdd _ c 16 (by omega)]
  rfl

theorem singleV (u b : Nat) (hu : u < 16) : u ||| b <<< 8 = u + b * 256 := orAdd u b 8 (by omega)

/-- A pair slot whose first code is `b`'s, of `u` bits, followed by `at`. -/
theorem pairOf_slot (code : Code) (s b u at' : Nat) (hf : find code s = some (b, u)) (hb : b < 256)
    (hu : u ≤ 10) (hs : s >>> u = at') :
    pairOf code s = ⟨BitVec.ofNat _ (match find code at' with
      | some (c, v) => if c < 256 ∧ v ≤ 10 ∧ u + v ≤ 12 then (u + v) + 128 + b * 256 + c * 65536
        else u + b * 256
      | none => u + b * 256)⟩ := by
  unfold pairOf
  rw [hf]; simp only; rw [if_pos ⟨hb, hu⟩, hs]
  cases find code at' with
  | none => simp only; rw [singleV u b (by omega)]
  | some r =>
    obtain ⟨c, v⟩ := r
    simp only
    split
    · rename_i hc; rw [pairV u v b c (by omega) hb]
    · rw [singleV u b (by omega)]

theorem mask_single : ∀ b < 256, ∀ u < 16, (u + b * 256) &&& 4294967280 = b * 256 := by
  decide +kernel

theorem paired_ok (b c d : Bool) :
    (if b = true then (if c = true then (ok d : Result Bool) else ok false) else ok false) = ok (b && c && d) := by
  cases b <;> cases c <;> rfl

theorem ite_ok_bool {α : Type} (p : Bool) (x y : α) :
    (if p = true then (ok x : Result α) else ok y) = ok (if p = true then x else y) := by
  cases p <;> rfl

section PairLoops
variable (code : Code) (lit : huffman.Huffman)
  (hF : ∀ p < 1024, lit.fast.val[p]! = fastOf code .Literals p)

open Classical in
def PFInv (P u : Nat) (old : Std.Array Std.U32 4096#usize) (due : Bool)
    (x : huffman.Pairs × Std.U32 × Std.Usize × Std.Usize) : Prop :=
  x.2.2.1.val = P + x.2.2.2.val * 2 ^ u ∧ x.2.2.1.val < 4096 + 2 ^ u ∧ x.1.due = due ∧
  ∀ s < 4096, x.1.slots.val[s]! = if s % 2 ^ u = P ∧ s < x.2.2.1.val then pairOf code s else old.val[s]!

open Classical in
def PFPost (P u : Nat) (old : Std.Array Std.U32 4096#usize) (due : Bool)
    (r : Std.U32 × huffman.Pairs) : Prop :=
  r.2.due = due ∧ ∀ s < 4096, r.2.slots.val[s]! = if s % 2 ^ u = P then pairOf code s else old.val[s]!

include hF in
theorem pair_first_loop_spec (P fb u : Nat) (hP : find code P = some (fb, u)) (hb : fb < 256) (hu1 : 1 ≤ u)
    (hu : u ≤ 10) (hPu : P < 2 ^ u) (used single : Std.U32) (hused : used.val = u)
    (hsingle : single.val = u + fb * 256) (old : Std.Array Std.U32 4096#usize) (due : Bool)
    (x : huffman.Pairs × Std.U32 × Std.Usize × Std.Usize) (hx : PFInv code P u old due x) :
    huffman.Pairs.pair_first_loop x.1 lit used single x.2.1 x.2.2.1 x.2.2.2 ⦃ r =>
      PFPost code P u old due r ⦄ := by
  unfold huffman.Pairs.pair_first_loop
  have hpw : 2 ^ u ≤ 1024 := by
    calc 2 ^ u ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) hu
      _ = 1024 := by norm_num
  have hpw0 : 0 < 2 ^ u := Nat.two_pow_pos _
  refine loop_run _ (fun y : huffman.Pairs × Std.U32 × Std.Usize × Std.Usize => 4096 + 2 ^ u - y.2.2.1.val)
    (PFInv code P u old due) (fun _ r => PFPost code P u old due r) ?_ x hx
  rintro ⟨self, seen, slot, at'⟩ ⟨hsl, hlt, hdue, hs⟩
  dsimp only at hsl hlt hdue hs ⊢
  unfold huffman.Pairs.pair_first_loop.body
  simp only [pair_two_bit_eq, bind_ok]
  step*
  · rw [paired_ok]
    simp only [bind_ok]
    step*
    all_goals try (simp [huffman.PAIR_SECOND_SHIFT]; done)
    rw [ite_ok_bool]
    simp only [bind_ok]
    have hslot : slot.val < 4096 := by
      have : slot < i := by assumption
      have : slot.val < i.val := this
      omega
    have hnb : 32 ≤ System.Platform.numBits := by cases System.Platform.numBits_eq <;> simp_all
    have husz : (5120 : Nat) < Usize.size := by
      have : 2 ^ 32 ≤ Usize.size := by
        simp only [Usize.size, Usize.numBits]; exact Nat.pow_le_pow_right (by norm_num) hnb
      omega
    have hat : at'.val ≤ slot.val := by
      rw [hsl]; have := Nat.le_mul_of_pos_right at'.val hpw0; omega
    have hmod : slot.val % 2 ^ u = P := by
      rw [hsl, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hPu]
    obtain ⟨hfs, -⟩ := wr_of_mod code P fb u hP hb hu slot.val hmod
    have hsh : slot.val >>> u = at'.val := by
      rw [Nat.shiftRight_eq_div_pow, hsl, Nat.add_mul_div_right _ _ hpw0, Nat.div_eq_of_lt hPu]; simp
    have hsec : second = fastOf code .Literals at'.val := by
      rw [second_post, gE, i2_post, i1_post, hF _ (Nat.mod_lt _ (by omega)),
        show (1024 : Nat) = 2 ^ 10 from rfl, fastOf_mod code _ _ 10 (le_refl _)]
    have hi4 : i4.val = 4294967280 := by
      rw [i4_post, show huffman.ENTRY_LENGTH_MASK = 15#u32 by simp [huffman.ENTRY_LENGTH_MASK]]; rfl
    have hpb : huffman.PAIR_BITS.val = 12 := by simp [huffman.PAIR_BITS]
    have hss : huffman.PAIR_SECOND_SHIFT.val = 16 := by simp [huffman.PAIR_SECOND_SHIFT]
    have hent : (if (b && i3 != 0#u32 && decide (both ≤ huffman.PAIR_BITS)) = true then pair else single) =
        pairOf code slot.val := by
      rw [pairOf_slot code slot.val fb u at'.val hfs hb hu hsh]
      rcases fastL code at'.val with (h0 | ⟨hnl, hns⟩) | ⟨c, v, hfa, hv1, hv10, hc, hval⟩
      · have hi3 : i3 = 0#u32 := u32_ext _ _ (by rw [i3_post, hsec, h0]; rfl)
        have hno : ∀ c v, find code at'.val = some (c, v) → v ≤ 10 → False := by
          intro c v hf hv
          have := (entL c v (by omega)).1
          unfold fastOf at h0; rw [hf] at h0; simp only [if_pos hv] at h0
          have := find_pos code _ c v hf
          omega
        rw [hi3]; simp only [bne_self_eq_false, Bool.and_false, Bool.false_and, Bool.false_eq_true,
          if_false]
        apply u32_ext
        rw [hsingle]
        cases hf : find code at'.val with
        | none => simp only; rw [ofNat_val32 _ (by omega)]
        | some r =>
          obtain ⟨c, v⟩ := r
          simp only
          rw [if_neg (fun h => hno c v hf h.2.1), ofNat_val32 _ (by omega)]
      · have hb' : b = false := by rw [b_post, hsec]; simpa using hnl
        rw [hb']; simp only [Bool.false_and, Bool.false_eq_true, if_false]
        apply u32_ext
        rw [hsingle]
        cases hf : find code at'.val with
        | none => simp only; rw [ofNat_val32 _ (by omega)]
        | some r =>
          obtain ⟨c, v⟩ := r
          simp only
          rw [if_neg (fun h => by have := hns c v hf h.2.1; omega), ofNat_val32 _ (by omega)]
      · rw [hfa]; simp only
        have hsv : second.val = v + c * 256 := by rw [hsec, hval]
        have hb' : b = true := by
          rw [b_post]; simp only [decide_eq_true_eq]; rw [and64_iff, hsv]; omega
        have hi3v : i3.val = v := by rw [i3_post, hsv]; omega
        have hi3 : (i3 != 0#u32) = true := by
          simp only [bne_iff_ne, ne_eq]; intro h; rw [h] at hi3v; simp at hi3v; omega
        have hbv : both.val = u + v := by rw [both_post, hused, hi3v]
        rw [hb', hi3]; simp only [Bool.true_and]
        by_cases hle : u + v ≤ 12
        · have hd : decide (both ≤ huffman.PAIR_BITS) = true := by
            simp only [decide_eq_true_eq]; show both.val ≤ huffman.PAIR_BITS.val; omega
          rw [hd, if_pos rfl, if_pos ⟨hc, hv10, hle⟩]
          apply u32_ext
          rw [ofNat_val32 _ (by omega), pair_post, UScalar.val_or, i8_post, UScalar.val_or, i6_post,
            UScalar.val_or, i5_post, UScalar.val_and, hi4, hsingle, mask_single fb hb u (by omega),
            i11_post, i10_post, i9_post, hsv, hss, hbv]
          rw [show (128#u32 : Std.U32).val = 128 from rfl,
            show (v + c * 256) >>> 8 % 256 = c by rw [Nat.shiftRight_eq_div_pow]; omega,
            show c <<< 16 % U32.size = c <<< 16 by
              rw [Nat.mod_eq_of_lt]; rw [Nat.shiftLeft_eq, u32_size]; omega]
          rw [← pairV u v fb c (by omega) hb, Nat.lor_comm (fb * 256),
            show fb * 256 = fb <<< 8 by rw [Nat.shiftLeft_eq], Nat.lor_assoc (u + v),
            Nat.lor_comm (fb <<< 8) 128, ← Nat.lor_assoc]
        · have hd : decide (both ≤ huffman.PAIR_BITS) = false := by
            simp only [decide_eq_false_iff_not]; show ¬ both.val ≤ huffman.PAIR_BITS.val; omega
          rw [hd]; simp only [Bool.false_eq_true, if_false]
          rw [if_neg (fun h => hle h.2.2)]
          apply u32_ext; rw [hsingle, ofNat_val32 _ (by omega)]
    rw [hent]
    step*
    all_goals try (have hi12 : i12.val = 2 ^ u := (by
      rw [i12_post, hused, Nat.shiftLeft_eq, one_mul]; apply Nat.mod_eq_of_lt; omega))
    all_goals try (rw [hused]; omega)
    all_goals try (rw [hi12]; omega)
    all_goals try omega
    · have : Usize.max = Usize.size - 1 := by simp [Usize.max, Usize.size]
      rw [hi12, this]; omega
    simp only [Steps]
    unfold PFInv; dsimp only
    refine ⟨⟨by rw [slot1_post, hi12, at1_post, hsl]; ring, by rw [slot1_post, hi12]; omega, hdue, ?_⟩,
      by rw [slot1_post, hi12]; omega, fun r hr => hr⟩
    intro q hq
    rw [a_post, arr_set_get _ _ _ _ (by simp; omega), hs q hq, slot1_post, hi12]
    by_cases hqs : q = slot.val
    · subst hqs; rw [if_pos rfl, if_pos ⟨hmod, by omega⟩]
    · rw [if_neg hqs]
      by_cases hqp : q % 2 ^ u = P
      · have hne : ¬ (slot.val < q ∧ q < slot.val + 2 ^ u) := by
          rintro ⟨h1, h2⟩
          have : q % 2 ^ u = slot.val % 2 ^ u := by rw [hqp, hmod]
          have hd : 2 ^ u ∣ q - slot.val := (Nat.modEq_iff_dvd' (by omega)).mp this.symm
          have := Nat.le_of_dvd (by omega) hd
          omega
        by_cases hq2 : q < slot.val
        · rw [if_pos ⟨hqp, hq2⟩, if_pos ⟨hqp, by omega⟩]
        · rw [if_neg (fun h => hq2 h.2), if_neg (fun h => hne ⟨by omega, h.2⟩)]
      · rw [if_neg (fun h => hqp h.1), if_neg (fun h => hqp h.1)]
  · have : ¬ slot < i := by assumption
    have hge : ¬ slot.val < 4096 := by rw [← i_post]; exact this
    simp only [WP.spec_ok, Steps]
    refine ⟨hdue, fun q hq => ?_⟩
    rw [hs q hq]
    by_cases hqp : q % 2 ^ u = P
    · rw [if_pos ⟨hqp, by omega⟩, if_pos hqp]
    · rw [if_neg (fun h => hqp h.1), if_neg hqp]

include hF in
theorem pair_first_spec (self : huffman.Pairs) (P fb u : Nat) (hP : find code P = some (fb, u))
    (hb : fb < 256) (hu1 : 1 ≤ u) (hu : u ≤ 10) (hPu : P < 2 ^ u) (pattern : Std.Usize)
    (hpat : pattern.val = P) (first : Std.U32) (hfirst : first.val = u + fb * 256) :
    huffman.Pairs.pair_first self lit pattern first ⦃ r => PFPost code P u self.slots self.due r ⦄ := by
  unfold huffman.Pairs.pair_first
  have hfs : huffman.PAIR_FIRST_SHIFT.val = 8 := by simp [huffman.PAIR_FIRST_SHIFT]
  have hpw : 2 ^ u ≤ 1024 := by
    calc 2 ^ u ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) hu
      _ = 1024 := by norm_num
  step*
  all_goals try (simp [huffman.PAIR_FIRST_SHIFT]; done)
  have hused : used.val = u := by rw [used_post, hfirst]; omega
  have hi : i.val = fb := by rw [i_post, hfirst, Nat.shiftRight_eq_div_pow]; omega
  have hsingle : single.val = u + fb * 256 := by
    rw [single_post, UScalar.val_or, hused, i2_post, i1_post, hi, hfs,
      Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq, u32_size]; omega)]
    exact singleV u fb (by omega)
  apply pair_first_loop_spec code lit hF P fb u hP hb hu1 hu hPu used single hused hsingle self.slots self.due
    (self, 0#u32, pattern, 0#usize)
  refine ⟨by simp [hpat], by simp [hpat]; omega, rfl, fun q hq => ?_⟩
  dsimp only
  rw [if_neg]
  rintro ⟨h1, h2⟩
  have := Nat.mod_le q (2 ^ u)
  rw [hpat] at h2
  omega

open Classical in
def BLInv (x : huffman.Pairs × Std.U32 × Std.Usize) : Prop :=
  x.2.2.val ≤ 1024 ∧ x.1.due = false ∧
  ∀ s < 4096, x.1.slots.val[s]! =
    if ∃ w, wr code s = some w ∧ w < x.2.2.val then pairOf code s else ⟨BitVec.ofNat _ 64⟩

include hF in
theorem pairs_build_loop_spec (x : huffman.Pairs × Std.U32 × Std.Usize) (hx : BLInv code x) :
    huffman.Pairs.build_loop x.1 lit x.2.1 x.2.2 ⦃ r =>
      r.1.due = false ∧ ∀ s < 4096, r.1.slots.val[s]! = pairOf code s ⦄ := by
  unfold huffman.Pairs.build_loop
  refine loop_run _ (fun y : huffman.Pairs × Std.U32 × Std.Usize => 1024 - y.2.2.val) (BLInv code)
    (fun _ (r : huffman.Pairs × Std.U32) => r.1.due = false ∧ ∀ s < 4096, r.1.slots.val[s]! = pairOf code s)
    ?_ x hx
  rintro ⟨self, seen, pat⟩ ⟨hle, hdue, hs⟩
  dsimp only at hle hdue hs ⊢
  unfold huffman.Pairs.build_loop.body
  have hnb : 32 ≤ System.Platform.numBits := by cases System.Platform.numBits_eq <;> simp_all
  step*
  · have hP' : pat.val < 1024 := by
      have : pat < i := by assumption
      have : pat.val < i.val := this
      omega
    have hfirst : first = fastOf code .Literals pat.val := by rw [first_post, gE, hF _ hP']
    have finS : ∀ (self' : huffman.Pairs) (seen' : Std.U32) (pat' : Std.Usize), pat'.val = pat.val + 1 →
        self'.due = false →
        (∀ s < 4096, self'.slots.val[s]! =
          if ∃ w, wr code s = some w ∧ w < pat.val + 1 then pairOf code s else ⟨BitVec.ofNat _ 64⟩) →
        Steps (BLInv code) (fun y => 1024 - y.2.2.val)
            (fun _ (r : huffman.Pairs × Std.U32) => r.1.due = false ∧ ∀ s < 4096, r.1.slots.val[s]! = pairOf code s)
            (self, seen, pat) (cont (self', seen', pat')) := by
      intro self' seen' pat' hp hd hr
      simp only [Steps]
      unfold BLInv; dsimp only
      refine ⟨⟨by omega, hd, fun q hq => by rw [hr q hq, hp]⟩, by omega, fun r hr => hr⟩
    have skip : (∀ q, wr code q ≠ some pat.val) → ∀ s < 4096, self.slots.val[s]! =
        if ∃ w, wr code s = some w ∧ w < pat.val + 1 then pairOf code s else ⟨BitVec.ofNat _ 64⟩ := by
      intro hn q hq
      rw [hs q hq]
      congr 1
      apply propext
      constructor
      · rintro ⟨w, h1, h2⟩; exact ⟨w, h1, by omega⟩
      · rintro ⟨w, h1, h2⟩
        refine ⟨w, h1, ?_⟩
        rcases Nat.lt_or_ge w pat.val with h | h
        · exact h
        · have : w = pat.val := by omega
          subst this; exact absurd h1 (hn q)
    have nowr : (∀ b u, find code pat.val = some (b, u) → b < 256 → u ≤ 10 →
        (¬ (first.val &&& 64 = 0) ∨ first.val % 16 = 0 ∨ ¬ pat.val < 2 ^ u)) →
        ∀ q, wr code q ≠ some pat.val := by
      intro hc q hq
      obtain ⟨b, u, -, hb, hu1, hu, hw, hfw⟩ := wr_some code q pat.val hq
      have hfe : first = entryOf .Literals b u := by
        rw [hfirst]; unfold fastOf; rw [hfw]; simp only; rw [if_pos hu]
      obtain ⟨e1, e2, -⟩ := entL b u (by omega)
      rcases hc b u hfw hb hu with h | h | h
      · rw [hfe] at h; exact h (e2.mpr hb)
      · rw [hfe] at h; omega
      · apply h; rw [hw]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    have hfe : ∀ b u, find code pat.val = some (b, u) → u ≤ 10 → first = entryOf .Literals b u := by
      intro b u hf hu; rw [hfirst]; unfold fastOf; rw [hf]; simp only; rw [if_pos hu]
    split
    · rename_i hbt
      split
      · rename_i hut
        step as ⟨i1, i1_post, i1_post'⟩
        split
        · rename_i hi0
          rcases fastL code pat.val with (h0 | ⟨hnl, -⟩) | ⟨fb, u, hfa, hu1, hu10, hb, hval⟩
          · exfalso
            have : used = 0#u32 := u32_ext _ _ (by rw [used_post, hfirst, h0]; rfl)
            rw [this] at hut; simp at hut
          · exfalso
            rw [b_post, hfirst] at hbt; simp at hbt; exact hnl hbt
          · have hfv : first.val = u + fb * 256 := by rw [hfirst, hval]
            have hu' : used.val = u := by rw [used_post, hfv]; omega
            have hPu : pat.val < 2 ^ u := by
              have h1 : i1.val = 0 := by rw [hi0]; rfl
              rw [i1_post, hu', Nat.shiftRight_eq_div_pow] at h1
              exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).mp h1
            step with pair_first_spec code lit hF self pat.val fb u hfa hb hu1 hu10 hPu pat rfl first hfv
              as ⟨r2, hpf⟩
            obtain ⟨i2, self2⟩ := r2
            obtain ⟨hd2, hs2⟩ := hpf
            dsimp only at hd2 hs2
            step*
            apply finS _ _ _ (by omega) (by rw [hd2, hdue])
            intro q hq
            rw [hs2 q hq]
            by_cases hqm : q % 2 ^ u = pat.val
            · rw [if_pos hqm, if_pos ⟨pat.val, (wr_of_mod code pat.val fb u hfa hb hu10 q hqm).2, by omega⟩]
            · rw [if_neg hqm, hs q hq]
              have hne := wr_ne code pat.val fb u hfa q hqm
              congr 1
              apply propext
              constructor
              · rintro ⟨w, h1, h2⟩; exact ⟨w, h1, by omega⟩
              · rintro ⟨w, h1, h2⟩
                refine ⟨w, h1, ?_⟩
                rcases Nat.lt_or_ge w pat.val with h | h
                · exact h
                · have : w = pat.val := by omega
                  subst this; exact absurd h1 hne
        · rename_i hi0
          simp only [bind_ok]
          step*
          apply finS _ _ _ (by omega) hdue
          apply skip; apply nowr
          intro b u hf hb hu
          right; right
          intro hlt
          apply hi0
          have hu' : used.val = u := by
            rw [used_post, hfe b u hf hu]; exact (entL b u (by omega)).1
          apply usize_ext
          rw [i1_post, hu', Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]; rfl
      · rename_i hut
        simp only [bind_ok]
        step*
        all_goals
          apply finS _ _ _ (by omega) hdue
          apply skip; apply nowr
          intro b u hf hb hu
          right; left
          have : used = 0#u32 := by simpa using hut
          rw [← used_post, this]; rfl
    · rename_i hbt
      simp only [bind_ok]
      step*
      all_goals
        apply finS _ _ _ (by omega) hdue
        apply skip; apply nowr
        intro b u hf hb hu
        left
        rw [b_post] at hbt; simpa using hbt
  · have : ¬ pat < i := by assumption
    have hge : ¬ pat.val < 1024 := by rw [← i_post]; exact this
    simp only [WP.spec_ok, Steps]
    refine ⟨hdue, fun q hq => ?_⟩
    rw [hs q hq]
    split
    · rfl
    · rename_i hn
      cases hw : wr code q with
      | none => exact (wr_none code q hw).symm
      | some w =>
        obtain ⟨b, u, -, -, -, hu, hww, -⟩ := wr_some code q w hw
        exfalso; apply hn
        refine ⟨w, hw, ?_⟩
        have : w < 2 ^ u := by rw [hww]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
        have : 2 ^ u ≤ 1024 := by
          calc 2 ^ u ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) hu
            _ = 1024 := by norm_num
        omega

end PairLoops

theorem opt_congr {β : Type} (f : Option (Nat × Nat) → β) (m : Nat) (d : β)
    (hf : ∀ r, (∀ s len, r = some (s, len) → m < len) → f r = d) (x y : Option (Nat × Nat))
    (hxy : ∀ s len, len ≤ m → (x = some (s, len) ↔ y = some (s, len))) : f x = f y := by
  by_cases hx : ∃ s len, x = some (s, len) ∧ len ≤ m
  · obtain ⟨s, len, h1, h2⟩ := hx
    rw [h1, ← (hxy s len h2).mp h1]
  · have hy : ¬ ∃ s len, y = some (s, len) ∧ len ≤ m := by
      rintro ⟨s, len, h1, h2⟩; exact hx ⟨s, len, (hxy s len h2).mpr h1, h2⟩
    rw [hf x (fun s len h => by by_contra hc; exact hx ⟨s, len, h, by omega⟩),
      hf y (fun s len h => by by_contra hc; exact hy ⟨s, len, h, by omega⟩)]

/-- `pairOf`'s value after the second lookup. -/
def pairSecond (b u : Nat) (r : Option (Nat × Nat)) : Nat :=
  match r with
  | some (c, v) => if c < 256 ∧ v ≤ 10 ∧ u + v ≤ 12 then (u + v) ||| 128 ||| b <<< 8 ||| c <<< 16
    else u ||| b <<< 8
  | none => u ||| b <<< 8

/-- `pairOf`'s value after the first lookup. -/
def pairFirst (code : Code) (hold : Nat) (r : Option (Nat × Nat)) : Nat :=
  match r with
  | some (b, u) => if b < 256 ∧ u ≤ 10 then pairSecond b u (find code (hold >>> u)) else 64
  | none => 64

theorem pairOf_eq (code : Code) (hold : Nat) :
    pairOf code hold = ⟨BitVec.ofNat _ (pairFirst code hold (find code hold))⟩ := by
  unfold pairOf pairFirst pairSecond; rfl

/-- A pair slot holds what the code reads from the first twelve bits. -/
theorem pairOf_mod (code : Code) (x : Nat) : pairOf code (x % 4096) = pairOf code x := by
  rw [pairOf_eq, pairOf_eq, show (4096 : Nat) = 2 ^ 12 from rfl]
  have inner : ∀ (b u : Nat), u ≤ 10 →
      pairSecond b u (find code ((x % 2 ^ 12) >>> u)) = pairSecond b u (find code (x >>> u)) := by
    intro b u hu
    have hsh : (x % 2 ^ 12) >>> u = (x >>> u) % 2 ^ (12 - u) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        show (2 : Nat) ^ 12 = 2 ^ u * 2 ^ (12 - u) by rw [← Nat.pow_add]; congr 1; omega,
        Nat.mod_mul_right_div_self]
    rw [hsh]
    apply opt_congr (pairSecond b u) (12 - u) (u ||| b <<< 8)
    · intro r hr
      cases r with
      | none => rfl
      | some q =>
        obtain ⟨c, v⟩ := q
        have := hr c v rfl
        simp only [pairSecond]; rw [if_neg (by omega)]
    · intro s len hl
      exact find_mod code (x >>> u) (12 - u) s len hl
  have outer : ∀ r, pairFirst code (x % 2 ^ 12) r = pairFirst code x r := by
    intro r
    cases r with
    | none => rfl
    | some q =>
      obtain ⟨b, u⟩ := q
      simp only [pairFirst]
      split
      · rename_i h; exact inner b u h.2
      · rfl
  rw [outer]
  congr 2
  apply opt_congr (pairFirst code x) 12 64
  · intro r hr
    cases r with
    | none => rfl
    | some q =>
      obtain ⟨b, u⟩ := q
      have := hr b u rfl
      simp only [pairFirst]; rw [if_neg (by omega)]
  · intro s len hl
    exact find_mod code x 12 s len hl

theorem fast_of_built (lit : huffman.Huffman) (code : Code) (h : Built lit code .Literals) :
    ∀ p < 1024, lit.fast.val[p]! = fastOf code .Literals p := by
  intro p hp
  have hfe := h.2.2.2 (by simp) ⟨BitVec.ofNat _ p⟩
  have hpv : (⟨BitVec.ofNat _ p⟩ : Std.U64).val = p := by
    simp only [UScalar.val, BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt
    simp [UScalarTy.numBits]; omega
  have hs : lit.fast_entry ⟨BitVec.ofNat _ p⟩ ⦃ r => r = lit.fast.val[p]! ⦄ := by
    unfold huffman.Huffman.fast_entry
    step*
    rw [r_post, gE]; simp only [i_post, hpv, Nat.mod_eq_of_lt hp]
  rw [hfe, WP.spec_ok, hpv] at hs
  rw [← hs]; rfl

theorem fill_64 (s : Slice Std.U32) (n : Nat) (hn : s.val.length = n) (s1 : Slice Std.U32)
    (h1 : s1.val = List.replicate s.length 64#u32) (q : Nat) (hq : q < n) : s1.val[q]! = 64#u32 := by
  rw [h1, getElem!_pos _ _ (by rw [List.length_replicate]; show q < s.val.length; omega),
    List.getElem_replicate]

theorem pairs_build_spec (self : huffman.Pairs) (literals : huffman.Huffman) (code : Code)
    (h : Built literals code .Literals) :
    self.build literals ⦃ p => p.due = false ∧ PairsOf p code ⦄ := by
  have hF := fast_of_built literals code h
  unfold huffman.Pairs.build
  simp only [pair_miss_eq, pair_two_bit_eq, bind_ok]
  step*
  have hsl : s.val.length = 4096 := by rw [s_post]; exact self.slots.property
  have hB : BLInv code ({ slots := to_slice_mut_back s1, useful := self.useful, due := false }, 0#u32, 0#usize) := by
    refine ⟨by simp, rfl, fun q hq => ?_⟩
    dsimp only
    rw [if_neg (by rintro ⟨w, -, hw⟩; simp at hw), to_slice_mut_back_post,
      Std.Array.from_slice_val _ _ (by rw [s1_post, List.length_replicate]; exact hsl),
      fill_64 s 4096 hsl s1 s1_post q hq]
    rfl
  step with pairs_build_loop_spec code literals hF _ hB as ⟨self1, seen, hd, hsl1⟩
  step*
  refine ⟨hd, fun hold => ?_⟩
  apply eq_of_spec
  unfold huffman.Pairs.entry
  have hpb : huffman.PAIR_BITS.val = 12 := by simp [huffman.PAIR_BITS]
  step*
  all_goals have hi : i.val = 4096 := (by
    rw [i_post, hpb]; simp [U64.size, U64.numBits])
  all_goals have hi1 : i1.val = hold.val % 4096 := (by rw [i1_post, hi])
  all_goals have hi3 : i3.val = hold.val % 4096 := (by
    have hc := cast_u32 i1 (by rw [hi1]; omega)
    rw [i3_post, i2_post]; simp only [*, core.result.Result.unwrap_or]
    try simp [U64.size, U64.numBits])
  · rw [hi3]; simp; omega
  · rw [r_post, gE, hi3, hsl1 _ (Nat.mod_lt _ (by omega)), pairOf_mod]

end

section
open ControlFlow
set_option linter.deprecated false
/-! ## The pair accessors on `pairOf`'s three cases -/

/-- `pairOf`'s three shapes: a miss; one literal of `u` bits, `b`; two literals `b` and `c`
taking `u + v` bits. -/
theorem pairOf_cases (code : Code) (hold : Nat) :
    (pairOf code hold = ⟨BitVec.ofNat _ 64⟩ ∧ ∀ b u, find code hold = some (b, u) → ¬ (b < 256 ∧ u ≤ 10)) ∨
    ∃ b u, find code hold = some (b, u) ∧ b < 256 ∧ 1 ≤ u ∧ u ≤ 10 ∧
      ((pairOf code hold = ⟨BitVec.ofNat _ (u + b * 256)⟩ ∧
          ∀ c v, find code (hold >>> u) = some (c, v) → ¬ (c < 256 ∧ v ≤ 10 ∧ u + v ≤ 12)) ∨
        ∃ c v, find code (hold >>> u) = some (c, v) ∧ c < 256 ∧ 1 ≤ v ∧ v ≤ 10 ∧ u + v ≤ 12 ∧
          pairOf code hold = ⟨BitVec.ofNat _ ((u + v) + 128 + b * 256 + c * 65536)⟩) := by
  rw [pairOf_eq]
  cases hf : find code hold with
  | none => left; exact ⟨rfl, fun b u h => by simp at h⟩
  | some r =>
    obtain ⟨b, u⟩ := r
    simp only [pairFirst]
    by_cases hc : b < 256 ∧ u ≤ 10
    · rw [if_pos hc]
      right
      refine ⟨b, u, rfl, hc.1, find_pos code hold b u hf, hc.2, ?_⟩
      cases hs : find code (hold >>> u) with
      | none =>
        left; simp only [pairSecond]
        exact ⟨by rw [singleV u b (by omega)], fun c v h => by simp at h⟩
      | some q =>
        obtain ⟨c, v⟩ := q
        simp only [pairSecond]
        by_cases hd : c < 256 ∧ v ≤ 10 ∧ u + v ≤ 12
        · right
          rw [if_pos hd, pairV u v b c (by omega) hc.1]
          exact ⟨c, v, rfl, hd.1, find_pos code _ c v hs, hd.2.1, hd.2.2, rfl⟩
        · left
          rw [if_neg hd, singleV u b (by omega)]
          refine ⟨rfl, fun c' v' h => ?_⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h; exact hd
    · rw [if_neg hc]
      left
      refine ⟨rfl, fun b' u' h => ?_⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact hc

theorem and128_iff (n : Nat) : n &&& 128 = 0 ↔ n % 256 < 128 := by
  have e : n &&& 128 = (n % 256) &&& 128 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_and, show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow,
      show (128 : Nat) = 2 ^ 7 from rfl, Nat.testBit_two_pow]
    by_cases h : 7 = i
    · subst h; simp
    · simp [h]
  have small : ∀ m < 256, (m &&& 128 = 0 ↔ m < 128) := by decide +kernel
  rw [e]; exact small _ (Nat.mod_lt _ (by omega))

theorem pairMiss_facts :
    huffman.pair_is_miss ⟨BitVec.ofNat _ 64⟩ = ok true := by
  apply eq_of_spec; apply WP.spec_mono (miss_spec _); intro r hr
  rw [hr, ofNat_val32 _ (by omega)]; decide

/-- A single literal's pair entry: not a miss, one byte, `b`, and `u` bits. -/
theorem pairSingle_facts (u b : Nat) (hu : 1 ≤ u ∧ u ≤ 10) (hb : b < 256) :
    huffman.pair_is_miss ⟨BitVec.ofNat _ (u + b * 256)⟩ = ok false ∧
    huffman.pair_count ⟨BitVec.ofNat _ (u + b * 256)⟩ = ok 1#usize ∧
    huffman.entry_used ⟨BitVec.ofNat _ (u + b * 256)⟩ = ok ⟨BitVec.ofNat _ u⟩ ∧
    huffman.pair_bytes ⟨BitVec.ofNat _ (u + b * 256)⟩ ⦃ r => r.val.map (·.val) = [b, 0] ⦄ ∧
    ∀ hold : Std.U64,
      (core.num.U64.wrapping_shr hold ⟨BitVec.ofNat _ (u + b * 256)⟩).val = hold.val >>> u := by
  have hv : (⟨BitVec.ofNat _ (u + b * 256)⟩ : Std.U32).val = u + b * 256 := ofNat_val32 _ (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply eq_of_spec; apply WP.spec_mono (miss_spec _); intro r hr
    rw [hr, hv]; simp only [decide_eq_false_iff_not, ne_eq, not_not]; rw [and64_iff]; omega
  · apply eq_of_spec; apply WP.spec_mono (count_spec _); intro r hr
    apply usize_ext; rw [hr, hv, if_pos ((and128_iff _).mpr (by omega))]; rfl
  · apply eq_u32_of_spec _ (by omega)
    apply WP.spec_mono (used_spec _); intro r hr
    rw [hr, hv]; omega
  · apply WP.spec_mono (bytes_spec _); intro r hr
    rw [hr, hv, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    simp only [List.cons.injEq, and_true]; omega
  · intro hold; rw [wrapping_shr_val, hv]; congr 1; omega

/-- A pair of literals' entry: not a miss, two bytes, `b` then `c`, and `u + v` bits. -/
theorem pairTwo_facts (u v b c : Nat) (huv : 2 ≤ u + v ∧ u + v ≤ 12) (hb : b < 256) (hc : c < 256) :
    huffman.pair_is_miss ⟨BitVec.ofNat _ ((u + v) + 128 + b * 256 + c * 65536)⟩ = ok false ∧
    huffman.pair_count ⟨BitVec.ofNat _ ((u + v) + 128 + b * 256 + c * 65536)⟩ = ok 2#usize ∧
    huffman.entry_used ⟨BitVec.ofNat _ ((u + v) + 128 + b * 256 + c * 65536)⟩ =
      ok ⟨BitVec.ofNat _ (u + v)⟩ ∧
    huffman.pair_bytes ⟨BitVec.ofNat _ ((u + v) + 128 + b * 256 + c * 65536)⟩ ⦃ r =>
      r.val.map (·.val) = [b, c] ⦄ ∧
    ∀ hold : Std.U64,
      (core.num.U64.wrapping_shr hold ⟨BitVec.ofNat _ ((u + v) + 128 + b * 256 + c * 65536)⟩).val =
        hold.val >>> (u + v) := by
  have hv : (⟨BitVec.ofNat _ ((u + v) + 128 + b * 256 + c * 65536)⟩ : Std.U32).val =
      (u + v) + 128 + b * 256 + c * 65536 := ofNat_val32 _ (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply eq_of_spec; apply WP.spec_mono (miss_spec _); intro r hr
    rw [hr, hv]; simp only [decide_eq_false_iff_not, ne_eq, not_not]; rw [and64_iff]; omega
  · apply eq_of_spec; apply WP.spec_mono (count_spec _); intro r hr
    apply usize_ext; rw [hr, hv, if_neg (fun h => by have := (and128_iff _).mp h; omega)]; rfl
  · apply eq_u32_of_spec _ (by omega)
    apply WP.spec_mono (used_spec _); intro r hr
    rw [hr, hv]; omega
  · apply WP.spec_mono (bytes_spec _); intro r hr
    rw [hr, hv, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    simp only [List.cons.injEq, and_true]; omega
  · intro hold; rw [wrapping_shr_val, hv]; congr 1; omega

end

end inflate_decoder
