/-
The number reader (`src/read.rs`), proved on the extracted code: a number read that answers `Ok`
read RFC 8259's `number`, and answers the `u64`, the `i64` or the float that serde_json's
`parse_number` values it at. A float is `f64_from_parts` of the significand and exponent the text
writes, as serde_json takes them without its `float_roundtrip` feature.
-/
module
public import Json.Proofs.Parser
public import Json.Proofs.Digits
import all Aeneas.Data.List.List
import all Aeneas.Std.Scalar.SaturatingOps
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow

namespace json.read
open rfc8259 scan

set_option allowUnsafeReducibility true in
attribute [local reducible] Aeneas.Std.Str

/-! ## What serde_json values a number at -/

/-- serde_json's significand: from `v`, the digits of `ds` while each keeps it within a `u64`, and
how many it took. -/
def significand (v : Nat) : Text → Nat × Nat
  | [] => (v, 0)
  | d :: ds =>
    if shift v d ≤ U64.max then ((significand (shift v d) ds).1, (significand (shift v d) ds).2 + 1)
    else (v, 0)

/-- `i32`'s saturating arithmetic. -/
def saturate (x : ℤ) : ℤ := max I32.min (min I32.max x)

/-- After an exponent's `e`, its sign and digits `e`, and the significand and exponent they give a
number whose significand is `s` and exponent `x` before them. An exponent past an `i32` gives zero
where the significand is zero or the exponent negative, and the read refuses it otherwise. -/
def ExpTail (s : Nat) (x : ℤ) (e : Text) (S : Nat) (E : ℤ) : Prop :=
  ∃ sign ds, e = sign ++ ds ∧ (sign = [] ∨ sign = [0x2D#u8] ∨ sign = [0x2B#u8]) ∧ ds ≠ [] ∧
    Digits ds ∧
    if (valueFrom 0 ds : ℤ) ≤ I32.max then
      S = s ∧ E = saturate (if sign = [0x2D#u8] then x - valueFrom 0 ds else x + valueFrom 0 ds)
    else (s = 0 ∨ sign = [0x2D#u8]) ∧ S = 0 ∧ E = 0

/-- A number's `[ exp ]` after a significand `s` and exponent `x`, and the significand and exponent
it gives. -/
def ExpParts (s : Nat) (x : ℤ) (e : Text) (S : Nat) (E : ℤ) : Prop :=
  (e = [] ∧ S = s ∧ E = x) ∨
    ∃ mark e', e = mark :: e' ∧ (mark = 0x65#u8 ∨ mark = 0x45#u8) ∧ ExpTail s x e' S E

/-- After its point, a fraction's digits `ds` and what follows them: the significand takes the digits
that keep it within a `u64`, and the exponent falls by one for each digit taken, the fall saturating
at `i32::MIN`. -/
def FracTail (s : Nat) (x : ℤ) (t : Text) (S : Nat) (E : ℤ) : Prop :=
  ∃ ds e, t = ds ++ e ∧ ds ≠ [] ∧ Digits ds ∧
    ExpParts (significand s ds).1 (x + max I32.min (-((significand s ds).2 : ℤ))) e S E

/-- A number's `[ frac ] [ exp ]` after a significand `s` and exponent `x`. -/
def FracParts (s : Nat) (x : ℤ) (t : Text) (S : Nat) (E : ℤ) : Prop :=
  ExpParts s x t S E ∨ ∃ t', t = 0x2E#u8 :: t' ∧ FracTail s x t' S E

/-- The significand `S` and exponent `E` that serde_json values the number `u`, past its sign, at:
the significand takes the integer's digits while they keep it within a `u64`, and each integer
digit it doesn't take raises the exponent by one, saturating at `i32::MAX`. -/
def FloatParts (u : Text) (S : Nat) (E : ℤ) : Prop :=
  ∃ i t, u = i ++ t ∧ Int i ∧
    FracParts (significand 0 i).1 (min ((i.length - (significand 0 i).2 : Nat) : ℤ) I32.max) t S E

/-- The float `f64_from_parts` makes of the significand `S` and exponent `E`, negated where the
number isn't positive. -/
def Valued (positive : Bool) (S : Nat) (E : ℤ) (f : F64) : Prop :=
  ∃ (s : Std.U64) (x : Std.I32), s.val = S ∧ x.val = E ∧
    number.f64_from_parts positive s x = ok (some f)

/-- The value of the number `u`, past its sign: a `u64` for a positive integer within one, an
`i64` for a negative integer within one, and otherwise a float. -/
def UnsignedValue (positive : Bool) (u : Text) : number.Num → Prop
  | .U64 x => positive = true ∧ Int u ∧ x.val = valueFrom 0 u
  | .I64 v => positive = false ∧ Int u ∧ 0 < valueFrom 0 u ∧ valueFrom 0 u ≤ 2 ^ 63 ∧
      v.val = -(valueFrom 0 u : ℤ)
  | .F64 f => ∃ S E, FloatParts u S E ∧ Valued positive S E f

/-- The value of the number `t`. -/
def NumberValue (t : Text) (n : number.Num) : Prop :=
  UnsignedValue true t n ∨ ∃ u, t = 0x2D#u8 :: u ∧ UnsignedValue false u n

/-! ## Arithmetic -/

theorem add_val {ty} {x y z : UScalar ty} (h : x + y = ok z) : z.val = x.val + y.val := by
  have e := UScalar.add_equiv x y; rw [h] at e; exact e.2.1

theorem mul_val {ty} {x y z : UScalar ty} (h : x * y = ok z) : z.val = x.val * y.val := by
  have e := UScalar.mul_equiv x y
  have : x * y = UScalar.mul x y := rfl
  rw [← this, h] at e; exact e.2.1

theorem sub_val {ty} {x y z : UScalar ty} (h : x - y = ok z) : z.val + y.val = x.val := by
  have e := UScalar.sub_equiv x y; rw [h] at e; exact e.2.1.symm

theorem iadd_val {ty} {x y z : IScalar ty} (h : x + y = ok z) : z.val = x.val + y.val := by
  have e := IScalar.add_equiv x y; rw [h] at e; exact e.2.1

theorem isub_val {ty} {x y z : IScalar ty} (h : x - y = ok z) : z.val = x.val - y.val := by
  have e := IScalar.sub_equiv x y; rw [h] at e; exact e.2.1

theorem imul_val {ty} {x y z : IScalar ty} (h : x * y = ok z) : z.val = x.val * y.val := by
  have e := IScalar.mul_equiv x y
  have : x * y = IScalar.mul x y := rfl
  rw [← this, h] at e; exact e.2.2.1

theorem i32_max : (I32.max : ℤ) = 2147483647 := by scalar_tac
theorem i32_min : (I32.min : ℤ) = -2147483648 := by scalar_tac
theorem u64_max : U64.max = 18446744073709551615 := by scalar_tac

theorem i32_MAX : (core.num.I32.MAX).val = 2147483647 := rfl

theorem u64_le_max (x : Std.U64) : x.val ≤ U64.max := by scalar_tac

theorem i32_max_div : ∃ t, core.num.I32.MAX / 10#i32 = ok t ∧ t.val = 214748364 := by
  obtain ⟨t, ht, h⟩ := ok_of_spec (I32.div_spec (x := core.num.I32.MAX) (y := 10#i32) (by decide)
    (by rw [i32_MAX]; intro h; have := h.1; scalar_tac))
  exact ⟨t, ht, by rw [h]; rfl⟩

theorem i32_max_rem : ∃ t, core.num.I32.MAX % 10#i32 = ok t ∧ t.val = 7 := by
  obtain ⟨t, ht, h⟩ := ok_of_spec (I32.rem_spec core.num.I32.MAX (y := 10#i32) (by decide))
  exact ⟨t, ht, by rw [h]; rfl⟩

theorem i32_from (x : Std.U8) : I32.Insts.CoreConvertFromU8.from x = ok (UScalar.hcast .I32 x) := rfl

theorem i32_from_val (x : Std.U8) : (UScalar.hcast .I32 x).val = x.val := by
  rw [UScalar.hcast_val_eq]; have := x.hBounds
  simp only [IScalarTy.numBits, UScalarTy.numBits] at *
  rw [_root_.Int.bmod_eq_of_le] <;> omega

theorem saturating_add_val (x y : Std.I32) :
    (core.num.I32.saturating_add x y).val = saturate (x.val + y.val) := by
  show (BitVec.ofInt 32 _).toInt = _
  have h3 : IScalar.min IScalarTy.I32 = -2147483648 := by scalar_tac
  have h4 : IScalar.max IScalarTy.I32 = 2147483647 := by scalar_tac
  rw [BitVec.toInt_ofInt, saturate, i32_min, i32_max, h3, h4]
  rw [_root_.Int.bmod_eq_of_le] <;> omega

theorem saturating_sub_val (x y : Std.I32) :
    (core.num.I32.saturating_sub x y).val = saturate (x.val - y.val) := by
  show (BitVec.ofInt 32 _).toInt = _
  have h3 : IScalar.min IScalarTy.I32 = -2147483648 := by scalar_tac
  have h4 : IScalar.max IScalarTy.I32 = 2147483647 := by scalar_tac
  rw [BitVec.toInt_ofInt, saturate, i32_min, i32_max, h3, h4]
  rw [_root_.Int.bmod_eq_of_le] <;> omega

/-! ## The significand -/

theorem valueFrom_ge (v : Nat) (s : Text) : v ≤ valueFrom v s := by
  rw [valueFrom_eq]
  have := Nat.one_le_two_pow (n := 0)
  have : 1 ≤ 10 ^ s.length := Nat.one_le_pow _ _ (by decide)
  have := Nat.le_mul_of_pos_right v this
  omega

theorem significand_append {v : Nat} {s : Text} (w : Text) (h : valueFrom v s ≤ U64.max) :
    significand v (s ++ w) =
      ((significand (valueFrom v s) w).1, s.length + (significand (valueFrom v s) w).2) := by
  induction s generalizing v with
  | nil => simp [valueFrom_nil]
  | cons d s ih =>
    rw [valueFrom_cons] at h ⊢
    have hd : shift v d ≤ U64.max := (valueFrom_ge _ s).trans h
    simp only [List.cons_append, significand, hd, ite_true, ih h, List.length_cons]
    congr 1; omega

theorem significand_nil (v : Nat) : significand v [] = (v, 0) := rfl

theorem significand_over {v : Nat} {d : Std.U8} (w : Text) (h : U64.max < shift v d) :
    significand v (d :: w) = (v, 0) := by
  simp only [significand]; rw [ite_eq_right (by omega)]

/-! ## Reads that answer a float -/

/-- A float read from `p` to `q`: `P` holds of the text between and the significand and exponent
the float is made of. -/
def FloatRead (p q : Parser) (P : Text → Nat → ℤ → Prop) (positive : Bool) (f : F64) : Prop :=
  q = { p with pos := q.pos } ∧ ∃ t S E, Span p.src p.pos t q.pos ∧ P t S E ∧ Valued positive S E f

theorem FloatRead.after {p q : Parser} {j : Std.Usize} {t0 : Text} {P P' positive f}
    (h : FloatRead { p with pos := j } q P positive f) (hs : Span p.src p.pos t0 j)
    (hP : ∀ t S E, P t S E → P' (t0 ++ t) S E) : FloatRead p q P' positive f := by
  obtain ⟨hq, t, S, E, ht, hpt, hv⟩ := h
  refine ⟨by rw [hq], t0 ++ t, S, E, hs.trans ht, hP _ _ _ hpt, hv⟩

theorem float_value_ok {p : Parser} {positive s x f}
    (h : Parser.float_value p positive s x = ok (.Ok f)) : Valued positive s.val x.val f := by
  unfold Parser.float_value at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  cases o with
  | none => obtain ⟨e, -, h⟩ := bind_eq_ok h; simp at h
  | some v =>
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h
    exact ⟨s, x, rfl, rfl, by rw [ho, h]⟩

/-- A float read that ends where its significand's digits do. -/
theorem end_sound {p q : Parser} {positive s x f}
    (h : (do let r ← Parser.float_value p positive s x; ok (r, p)) = ok (.Ok f, q)) :
    FloatRead p q (ExpParts s.val x.val) positive f := by
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  simp only [Result.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, [], _, _, Span.nil, .inl ⟨rfl, rfl, rfl⟩, float_value_ok hr⟩

/-! ## The exponent -/

/-- What the exponent's digit loop answers: the digits it took and their value after `v`, stopping
where they end, or past the digit that takes the value past an `i32`. -/
def ExpCounted (src : Slice Std.U8) (a : Std.Usize) (v : Nat) (y : Std.I32) (b : Std.Usize)
    (over : Bool) : Prop :=
  ∃ s, Span src a s b ∧ Digits s ∧
    if over then I32.max < (valueFrom v s : ℤ)
    else y.val = valueFrom v s ∧ Stopped isDigit (rest src b)

theorem exponent_loop_sound (p : Parser) (fits : Fits p.src) : ∀ (n : Nat) (a : Std.Usize)
    (x : Std.I32) (v : Nat) b y over, x.val = v → (rest p.src a).length < n →
    Parser.exponent_loop p.src a p.remaining_depth p.content p.skip_key p.strict p.store
      p.ignored x = ok (b, y, over) → ExpCounted p.src a v y b over := by
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
  intro a x v b y over hx hn h
  unfold Parser.exponent_loop at h
  rw [loop_unfold] at h
  obtain ⟨r, hb, h⟩ := bind_eq_ok h
  dsimp only at hb
  unfold Parser.exponent_loop.body at hb
  simp only [byte_eq, bind_ok] at hb
  have stop : Stopped isDigit (rest p.src a) → r = done (a, x, false) →
      ExpCounted p.src a v y b over := by
    rintro hs rfl
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨[], Span.nil, by intro b hb; simp at hb, ⟨hx, hs⟩⟩
  cases hr : rest p.src a with
  | nil => rw [hr] at hb; simp only [List.head?_nil, Result.ok.injEq] at hb
           exact stop (by rw [hr]; exact Stopped.nil) hb.symm
  | cons d t =>
    rw [hr] at hb
    simp only [List.head?_cons] at hb
    have hstop : ¬ isDigit d → r = done (a, x, false) → ExpCounted p.src a v y b over :=
      fun hd => stop (by rw [hr]; exact Stopped.cons hd)
    split at hb
    · split at hb
      · rename_i h1 h2
        have hd : isDigit d := digit_iff.mpr ⟨h1, h2⟩
        obtain ⟨j, hj, hs, hrj⟩ := advance_one fits hr
        obtain ⟨i2, hi2, hb⟩ := bind_eq_ok hb
        rw [hj, Result.ok.injEq] at hi2
        subst hi2
        obtain ⟨i3, hi3, hb⟩ := bind_eq_ok hb
        have hi3v := sub_val hi3
        have h48 : (48#u8 : Std.U8).val = 48 := rfl
        rw [h48] at hi3v
        rw [i32_from, bind_ok] at hb
        have hdv := i32_from_val i3
        obtain ⟨t4, ht4, ht4v⟩ := i32_max_div
        rw [ht4, bind_ok] at hb
        have hd9 : d.val ≤ 57 := by scalar_tac
        have hsh : shift v d = v * 10 + (d.val - 48) := rfl
        have hv0 : 0 ≤ x.val := by rw [hx]; omega
        have cont_case : ∀ (z : Std.I32), z.val = shift v d → r = cont (j, z) →
            ExpCounted p.src a v y b over := by
          intro z hz hr'
          subst hr'
          simp only at h
          obtain ⟨s', hs', hds', hc⟩ := ih j z (shift v d) b y over hz
            (by rw [hrj]; rw [hr] at hn; simp at hn; omega)
            (by unfold Parser.exponent_loop; exact h)
          refine ⟨d :: s', hs.trans hs', ?_, ?_⟩
          · intro c hc
            rcases List.mem_cons.mp hc with rfl | hc
            exacts [hd, hds' c hc]
          · rw [valueFrom_cons]; exact hc
        have over_case : I32.max < (shift v d : ℤ) → r = done (j, x, true) →
            ExpCounted p.src a v y b over := by
          intro hlt hr'
          subst hr'
          simp only [Result.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          refine ⟨[d], hs, by simpa [Digits] using hd, ?_⟩
          rw [ite_eq_left rfl, valueFrom_cons, valueFrom_nil]; exact hlt
        rw [i32_max] at *
        split at hb
        · rename_i c1
          have c1' : 214748364 ≤ x.val := by scalar_tac
          split at hb
          · rename_i c2
            have c2' : 214748364 < x.val := by scalar_tac
            exact over_case (by push_cast [hsh]; omega) (by rw [Result.ok.injEq] at hb; exact hb.symm)
          · rename_i c2
            have c2' : ¬ 214748364 < x.val := by scalar_tac
            obtain ⟨t5, ht5, ht5v⟩ := i32_max_rem
            rw [ht5, bind_ok] at hb
            split at hb
            · rename_i c3
              have c3' : 7 < (UScalar.hcast .I32 i3 : Std.I32).val := by scalar_tac
              exact over_case (by push_cast [hsh]; rw [hdv] at c3'; omega)
                (by rw [Result.ok.injEq] at hb; exact hb.symm)
            · rename_i c3
              have c3' : ¬ 7 < (UScalar.hcast .I32 i3 : Std.I32).val := by scalar_tac
              obtain ⟨i6, hi6, hb⟩ := bind_eq_ok hb
              obtain ⟨e1, he1, hb⟩ := bind_eq_ok hb
              rw [Result.ok.injEq] at hb
              refine cont_case e1 ?_ hb.symm
              rw [iadd_val he1, imul_val hi6, hdv, hx, hsh]
              have : (10#i32 : Std.I32).val = 10 := rfl
              rw [this]; push_cast; omega
        · rename_i c1
          have c1' : x.val < 214748364 := by scalar_tac
          obtain ⟨i5, hi5, hb⟩ := bind_eq_ok hb
          obtain ⟨e1, he1, hb⟩ := bind_eq_ok hb
          rw [Result.ok.injEq] at hb
          refine cont_case e1 ?_ hb.symm
          rw [iadd_val he1, imul_val hi5, hdv, hx, hsh]
          have : (10#i32 : Std.I32).val = 10 := rfl
          rw [this]; push_cast; omega
      · rename_i h1 h2
        rw [Result.ok.injEq] at hb
        exact hstop (fun hd => h2 (digit_iff.mp hd).2) hb.symm
    · rename_i h1
      rw [Result.ok.injEq] at hb
      exact hstop (fun hd => h1 (digit_iff.mp hd).1) hb.symm

/-- `exponent` at an exponent's `e`: its sign and digits, and the float of the significand and the
exponent they give. -/
theorem exponent_sound {p q : Parser} {positive : Bool} {sig : Std.U64} {start : Std.I32} {f : F64}
    {mark : Std.U8} {r : Text} (fits : Fits p.src) (hr : rest p.src p.pos = mark :: r)
    (h : Parser.exponent p positive sig start = ok (.Ok f, q)) :
    FloatRead p q (fun t S E => ∃ e, t = mark :: e ∧ ExpTail sig.val start.val e S E) positive f := by
  unfold Parser.exponent at h
  obtain ⟨j, hj, hs, hrj⟩ := advance_one fits hr
  rw [hj, bind_ok, byte_eq, bind_ok] at h
  dsimp only at h
  obtain ⟨⟨i1, pe⟩, hsg, h⟩ := bind_eq_ok h
  have sign : ∃ sign, Span p.src j sign i1 ∧ (sign = [] ∨ sign = [0x2D#u8] ∨ sign = [0x2B#u8]) ∧
      (pe = false ↔ sign = [0x2D#u8]) := by
    cases hr2 : rest p.src j with
    | nil =>
      rw [hr2] at hsg
      simp only [List.head?_nil, Result.ok.injEq, Prod.mk.injEq] at hsg
      obtain ⟨rfl, rfl⟩ := hsg
      exact ⟨[], Span.nil, .inl rfl, by simp⟩
    | cons c r2 =>
      rw [hr2] at hsg
      simp only [List.head?_cons] at hsg
      obtain ⟨k, hk, hsk, -⟩ := advance_one fits hr2
      split at hsg
      · obtain ⟨i3, hi3, hsg⟩ := bind_eq_ok hsg
        rw [hk, Result.ok.injEq] at hi3
        subst hi3
        simp only [Result.ok.injEq, Prod.mk.injEq] at hsg
        obtain ⟨rfl, rfl⟩ := hsg
        exact ⟨_, hsk, .inr (.inr (by decide)), by simp; decide⟩
      · obtain ⟨i3, hi3, hsg⟩ := bind_eq_ok hsg
        rw [hk, Result.ok.injEq] at hi3
        subst hi3
        simp only [Result.ok.injEq, Prod.mk.injEq] at hsg
        obtain ⟨rfl, rfl⟩ := hsg
        exact ⟨_, hsk, .inr (.inl (by decide)), by simp; decide⟩
      · simp only [Result.ok.injEq, Prod.mk.injEq] at hsg
        obtain ⟨rfl, rfl⟩ := hsg
        exact ⟨[], Span.nil, .inl rfl, by simp⟩
  obtain ⟨sign, hss, hsign, hpe⟩ := sign
  simp only [uncurry_apply_pair] at h
  rw [byte_eq, bind_ok] at h
  dsimp only at h
  cases hr3 : rest p.src i1 with
  | nil => rw [hr3] at h; simp only [List.head?_nil] at h; exact absurd h err_ne
  | cons first r3 =>
    rw [hr3] at h
    simp only [List.head?_cons] at h
    obtain ⟨k, hk, hsk, hrk⟩ := advance_one fits hr3
    rw [hk, bind_ok] at h
    split at h
    · split at h
      · rename_i h1 h2
        have hfd : isDigit first := digit_iff.mpr ⟨h1, h2⟩
        obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
        have hi3v := sub_val hi3
        have h48 : (48#u8 : Std.U8).val = 48 := rfl
        rw [h48] at hi3v
        rw [i32_from, bind_ok] at h
        obtain ⟨⟨i4, e1, over⟩, hl, h⟩ := bind_eq_ok h
        simp only [uncurry_apply_pair] at h
        have hc := exponent_loop_sound p fits _ k _ (first.val - 48) i4 e1 over
          (by rw [i32_from_val]; omega) (Nat.lt_succ_self _) hl
        have hv0 : valueFrom 0 [first] = first.val - 48 := by
          simp [valueFrom_cons, valueFrom_nil, shift]
        have hspan : ∀ {s m}, Span p.src k s m →
            Span p.src p.pos (mark :: (sign ++ first :: s)) m := by
          intro s m hsm
          have := hs.trans (hss.trans (hsk.trans hsm))
          simpa using this
        have hdig : ∀ {s}, Digits s → Digits (first :: s) := by
          intro s hd b hb
          rcases List.mem_cons.mp hb with rfl | hb
          exacts [hfd, hd b hb]
        cases over
        · simp only [Bool.false_eq_true, ite_false] at h
          obtain ⟨s, hsp, hds, he1, -⟩ := hc
          obtain ⟨e2, he2, h⟩ := bind_eq_ok h
          obtain ⟨r', hr', h⟩ := bind_eq_ok h
          simp only [Result.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨rfl, _, _, _, hspan hsp, ⟨_, rfl, sign, first :: s, rfl, hsign, by simp, hdig hds,
            ?_⟩, float_value_ok hr'⟩
          have hv : valueFrom 0 (first :: s) = valueFrom (first.val - 48) s := by
            rw [valueFrom_cons]; simp [shift]
          have hle : (valueFrom 0 (first :: s) : ℤ) ≤ I32.max := by
            rw [hv, ← he1]; scalar_tac
          rw [ite_eq_left hle, hv, ← he1]
          refine ⟨rfl, ?_⟩
          cases pe
          · simp only [Bool.false_eq_true, ite_false, Result.ok.injEq] at he2
            rw [← he2, saturating_sub_val, ite_eq_left (hpe.mp rfl)]
          · simp only [ite_true, Result.ok.injEq] at he2
            have : sign ≠ [0x2D#u8] := fun e => by simpa using hpe.mpr e
            rw [← he2, saturating_add_val, ite_eq_right this]
        · simp only [ite_true] at h
          obtain ⟨s, hsp, hds, hlt⟩ := hc
          simp only [ite_true] at hlt
          unfold Parser.exponent_overflow at h
          obtain ⟨w, r'', hsplit, hw, hst⟩ := json.scan.split isDigit (rest p.src i4)
          obtain ⟨k', hk', hsw, -⟩ := digits_complete fits w i4 hsplit hw hst
          have hds' : Digits (s ++ w) := by
            intro b hb
            rcases List.mem_append.mp hb with hb | hb
            exacts [hds b hb, hw b hb]
          have hbig : ¬ (valueFrom 0 (first :: (s ++ w)) : ℤ) ≤ I32.max := by
            rw [valueFrom_cons, valueFrom_append]
            have := valueFrom_ge (valueFrom (shift 0 first) s) w
            have e : shift 0 first = first.val - 48 := by simp [shift]
            rw [e] at this ⊢
            omega
          have finish : ∀ {r'}, Parser.float_value { p with pos := k' } positive 0#u64 0#i32 = ok r' →
              (sig.val = 0 ∨ sign = [0x2D#u8]) → ok (r', { p with pos := k' }) = ok (.Ok f, q) →
              FloatRead p q (fun t S E => ∃ e, t = mark :: e ∧ ExpTail sig.val start.val e S E)
                positive f := by
            intro r' hr' hz h
            simp only [Result.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨rfl, _, _, _, hspan (hsp.trans hsw), ⟨_, rfl, sign, first :: (s ++ w), rfl, hsign,
              by simp, hdig hds', ?_⟩, float_value_ok hr'⟩
            rw [ite_eq_right hbig]
            exact ⟨hz, rfl, rfl⟩
          split at h
          · rename_i hz
            rw [as_bytes_bind] at h
            dsimp only at h
            rw [hk', bind_ok] at h
            obtain ⟨r', hr', h⟩ := bind_eq_ok h
            exact finish hr' (.inl (by simp at hz; rw [hz]; rfl)) (by simpa using h)
          · split at h
            · exact absurd h err_ne
            · rename_i hpe'
              rw [as_bytes_bind] at h
              dsimp only at h
              rw [hk', bind_ok] at h
              obtain ⟨r', hr', h⟩ := bind_eq_ok h
              exact finish hr' (.inr (hpe.mp (by simpa using hpe'))) (by simpa using h)
      · exact absurd h err_ne
    · exact absurd h err_ne

theorem FloatRead.mono {p q : Parser} {P P' : Text → Nat → ℤ → Prop} {positive f}
    (h : FloatRead p q P positive f) (hP : ∀ t S E, P t S E → P' t S E) :
    FloatRead p q P' positive f := by
  obtain ⟨hq, t, S, E, ht, hpt, hv⟩ := h
  exact ⟨hq, t, S, E, ht, hP _ _ _ hpt, hv⟩

/-- `exponent` at an `e` or `E` reads the number's `exp`. -/
theorem exp_parts {p q : Parser} {positive : Bool} {sig : Std.U64} {x : Std.I32} {f : F64}
    {mark : Std.U8} {r : Text} (fits : Fits p.src) (hr : rest p.src p.pos = mark :: r)
    (hm : mark = 0x65#u8 ∨ mark = 0x45#u8)
    (h : Parser.exponent p positive sig x = ok (.Ok f, q)) :
    FloatRead p q (ExpParts sig.val x.val) positive f :=
  (exponent_sound fits hr h).mono fun _ _ _ ⟨e, ht, he⟩ => .inr ⟨mark, e, ht, hm, he⟩

/-! ## The fraction -/

/-- What the fraction's digit loop answers: the digits it took after the significand `v`, the
significand they make, and the exponent `x` lowered by one for each, saturating at `i32::MIN`. It
stops where the digits end,
or before one that would take the significand past a `u64`. -/
def FracCounted (src : Slice Std.U8) (a : Std.Usize) (v : Nat) (x : ℤ) (S : Std.U64) (y : Std.I32)
    (b : Std.Usize) (over : Bool) : Prop :=
  ∃ s, Span src a s b ∧ Digits s ∧ S.val = valueFrom v s ∧ y.val = max I32.min (x - s.length) ∧
    if over then ∃ d r, rest src b = d :: r ∧ isDigit d ∧ U64.max < shift S.val d
    else Stopped isDigit (rest src b)

theorem u64_max_div : ∃ t, core.num.U64.MAX / 10#u64 = ok t ∧ t.val = 1844674407370955161 := by
  obtain ⟨t, ht, h⟩ := ok_of_spec (U64.div_spec core.num.U64.MAX (y := 10#u64) (by decide))
  exact ⟨t, ht, by rw [h]; rfl⟩

theorem u64_max_rem : ∃ m, core.num.U64.MAX % 10#u64 = ok m ∧ m.val = 5 := by
  obtain ⟨t, ht, h⟩ := ok_of_spec (U64.rem_spec core.num.U64.MAX (y := 10#u64) (by decide))
  exact ⟨t, ht, by rw [h]; rfl⟩

theorem decimal_loop_sound (p : Parser) (fits : Fits p.src) : ∀ (n : Nat) (a : Std.Usize)
    (S : Std.U64) (x : Std.I32) b S' y over, (rest p.src a).length < n →
    Parser.decimal_loop p.src a p.remaining_depth p.content p.skip_key p.strict p.store
      p.ignored S x = ok (b, S', y, over) → FracCounted p.src a S.val x.val S' y b over := by
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
  intro a S x b S' y over hn h
  unfold Parser.decimal_loop at h
  rw [loop_unfold] at h
  obtain ⟨r, hb, h⟩ := bind_eq_ok h
  dsimp only at hb
  unfold Parser.decimal_loop.body at hb
  simp only [byte_eq, bind_ok] at hb
  have done_case : Stopped isDigit (rest p.src a) ∨ (∃ d r, rest p.src a = d :: r ∧ isDigit d ∧
      U64.max < shift S.val d) → ∀ over', r = done (a, S, x, over') →
      (over' = true → ∃ d r, rest p.src a = d :: r ∧ isDigit d ∧ U64.max < shift S.val d) →
      (over' = false → Stopped isDigit (rest p.src a)) →
      FracCounted p.src a S.val x.val S' y b over := by
    rintro - over' rfl h1 h2
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    have hx0 : (I32.min : ℤ) ≤ x.val := by scalar_tac
    refine ⟨[], Span.nil, by intro b hb; simp at hb, by simp [valueFrom_nil], by simp; omega, ?_⟩
    cases over'
    · exact h2 rfl
    · exact h1 rfl
  cases hr : rest p.src a with
  | nil =>
    rw [hr] at hb
    simp only [List.head?_nil, Result.ok.injEq] at hb
    exact done_case (.inl (by rw [hr]; exact Stopped.nil)) false hb.symm (by simp)
      (fun _ => by rw [hr]; exact Stopped.nil)
  | cons d t =>
    rw [hr] at hb
    simp only [List.head?_cons] at hb
    have hstop : ¬ isDigit d → r = done (a, S, x, false) →
        FracCounted p.src a S.val x.val S' y b over := fun hd e =>
      done_case (.inl (by rw [hr]; exact Stopped.cons hd)) false e (by simp)
        (fun _ => by rw [hr]; exact Stopped.cons hd)
    split at hb
    · split at hb
      · rename_i h1 h2
        have hd : isDigit d := digit_iff.mpr ⟨h1, h2⟩
        have hd9 : d.val ≤ 57 := by scalar_tac
        obtain ⟨j, hj, hs, hrj⟩ := advance_one fits hr
        obtain ⟨i2, hi2, hb⟩ := bind_eq_ok hb
        have hi2v := sub_val hi2
        have h48 : (48#u8 : Std.U8).val = 48 := rfl
        rw [h48] at hi2v
        obtain ⟨d1, hd1, hb⟩ := bind_eq_ok hb
        simp only [lift, Result.ok.injEq] at hd1
        have hd1v : d1.val = d.val - 48 := by
          rw [← hd1, core.convert.num.FromU64U8.from_val_eq]; omega
        obtain ⟨t3, ht3, ht3v⟩ := u64_max_div
        rw [ht3, bind_ok] at hb
        have hsh : shift S.val d = S.val * 10 + (d.val - 48) := rfl
        have hmax := u64_max
        have over_case : U64.max < shift S.val d → r = done (a, S, x, true) →
            FracCounted p.src a S.val x.val S' y b over := fun hlt e =>
          done_case (.inr ⟨d, t, hr, hd, hlt⟩) true e (fun _ => ⟨d, t, hr, hd, hlt⟩) (by simp)
        have cont_case : ∀ (z : Std.U64) (w : Std.I32), z.val = shift S.val d →
            w.val = max I32.min (x.val - 1) →
            r = cont (j, z, w) → FracCounted p.src a S.val x.val S' y b over := by
          intro z w hz hw hr'
          subst hr'
          simp only at h
          obtain ⟨s', hs', hds', hS', hy', hc⟩ := ih j z w b S' y over
            (by rw [hrj]; rw [hr] at hn; simp at hn; omega)
            (by unfold Parser.decimal_loop; exact h)
          refine ⟨d :: s', hs.trans hs', ?_, ?_, ?_, hc⟩
          · intro c hc
            rcases List.mem_cons.mp hc with rfl | hc
            exacts [hd, hds' c hc]
          · rw [valueFrom_cons, hS', hz]
          · rw [hy', hw, List.length_cons]; push_cast; omega
        have step : S.val * 10 + d1.val ≤ U64.max → ∀ {hb' : _}, (do
              let i5 ← a + 1#usize
              let i6 ← S * 10#u64
              let significand1 ← i6 + d1
              let after_point1 ← lift (core.num.I32.saturating_sub x 1#i32)
              ok (cont (i5, significand1, after_point1))) = ok hb' → r = hb' →
              FracCounted p.src a S.val x.val S' y b over := by
          intro hle hb' hm hrr
          subst hrr
          obtain ⟨i5, hi5, hm⟩ := bind_eq_ok hm
          rw [hj, Result.ok.injEq] at hi5
          subst hi5
          obtain ⟨i6, hi6, hm⟩ := bind_eq_ok hm
          obtain ⟨s1, hs1, hm⟩ := bind_eq_ok hm
          obtain ⟨a1, ha1, hm⟩ := bind_eq_ok hm
          rw [Result.ok.injEq] at hm
          have hxm : x.val ≤ (I32.max : ℤ) := by scalar_tac
          refine cont_case s1 a1 ?_ ?_ hm.symm
          · rw [add_val hs1, mul_val hi6, hd1v, hsh]; rfl
          simp only [lift, Result.ok.injEq] at ha1
          rw [← ha1, saturating_sub_val, saturate]
          have : (1#i32 : Std.I32).val = 1 := rfl
          rw [this]; omega
        split at hb
        · rename_i c1
          have c1' : 1844674407370955161 ≤ S.val := by scalar_tac
          split at hb
          · rename_i c2
            have c2' : 1844674407370955161 < S.val := by scalar_tac
            exact over_case (by omega) (by rw [Result.ok.injEq] at hb; exact hb.symm)
          · rename_i c2
            have c2' : ¬ 1844674407370955161 < S.val := by scalar_tac
            obtain ⟨m, hm, hmv⟩ := u64_max_rem
            rw [hm, bind_ok] at hb
            split at hb
            · rename_i c3
              have c3' : 5 < d1.val := by scalar_tac
              exact over_case (by omega) (by rw [Result.ok.injEq] at hb; exact hb.symm)
            · rename_i c3
              have c3' : ¬ 5 < d1.val := by scalar_tac
              exact step (by omega) hb rfl
        · rename_i c1
          have c1' : S.val < 1844674407370955161 := by scalar_tac
          exact step (by omega) hb rfl
      · rename_i h1 h2
        rw [Result.ok.injEq] at hb
        exact hstop (fun hd => h2 (digit_iff.mp hd).2) hb.symm
    · rename_i h1
      rw [Result.ok.injEq] at hb
      exact hstop (fun hd => h1 (digit_iff.mp hd).1) hb.symm

/-- `decimal` at a fraction's point: its digits, and the float of the significand and exponent they
give with the exponent after them. -/
theorem decimal_sound {p q : Parser} {positive : Bool} {sig : Std.U64} {before : Std.I32}
    {f : F64} {b : Std.U8} {r : Text} (fits : Fits p.src) (hr : rest p.src p.pos = b :: r)
    (h : Parser.decimal p positive sig before = ok (.Ok f, q)) :
    FloatRead p q (fun t S E => ∃ t', t = b :: t' ∧ FracTail sig.val before.val t' S E)
      positive f := by
  unfold Parser.decimal at h
  obtain ⟨j, hj, hs, hrj⟩ := advance_one fits hr
  rw [hj, bind_ok] at h
  obtain ⟨⟨i1, S1, ap, over⟩, hl, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  obtain ⟨s, hsp, hds, hS1, hap, hc⟩ :=
    decimal_loop_sound p fits _ j sig 0#i32 i1 S1 ap over (Nat.lt_succ_self _) hl
  have h0 : (0#i32 : Std.I32).val = 0 := rfl
  rw [h0] at hap
  have hfit : valueFrom sig.val s ≤ U64.max := by rw [← hS1]; scalar_tac
  -- The digits after the fraction's, to its end, and the exponent after them.
  have tail : ∀ {k : Std.Usize} {w : Text} {x : Std.I32}, Span p.src i1 w k →
      (s ++ w) ≠ [] → Digits w → significand sig.val (s ++ w) = (S1.val, s.length) →
      x.val = before.val + max I32.min (-(s.length : ℤ)) →
      FloatRead { p with pos := k } q (ExpParts S1.val x.val) positive f →
      FloatRead p q (fun t S E => ∃ t', t = b :: t' ∧ FracTail sig.val before.val t' S E)
        positive f := by
    intro k w x hw hne hdw hsig hx hread
    refine hread.after (hs.trans (hsp.trans hw)) fun t S E he => ⟨(s ++ w) ++ t, by simp, s ++ w, t,
      rfl, hne, ?_, ?_⟩
    · intro c hc
      rcases List.mem_append.mp hc with hc | hc
      exacts [hds c hc, hdw c hc]
    · simpa only [hsig, hx] using he
  cases over
  · simp only [Bool.false_eq_true, ite_false] at h
    split at h
    · rw [byte_eq, bind_ok] at h
      split at h <;> exact absurd h err_ne
    · rename_i hne
      obtain ⟨x, hx, h⟩ := bind_eq_ok h
      rw [byte_eq, bind_ok] at h
      have hsne : s ≠ [] := by
        rintro rfl
        apply hne
        apply IScalar.eq_of_val_eq
        rw [hap, i32_min]; rfl
      refine tail (w := []) (x := x) Span.nil (by simpa using hsne) (by simp [Digits])
        (by
          have := significand_append [] hfit
          simp only [List.append_nil] at this ⊢
          rw [this, significand_nil, hS1]; simp)
        (by rw [iadd_val hx, hap]; omega) ?_
      cases hrk : rest p.src i1 with
      | nil => rw [hrk] at h; exact end_sound h
      | cons c r' =>
        rw [hrk] at h
        simp only [List.head?_cons] at h
        split at h
        · exact exp_parts fits hrk (.inl (by decide)) h
        · exact exp_parts fits hrk (.inr (by decide)) h
        · exact end_sound h
  · simp only [ite_true] at h
    obtain ⟨d, r0, hr0, hd, hover⟩ := hc
    obtain ⟨x, hx, h⟩ := bind_eq_ok h
    unfold Parser.decimal_overflow at h
    rw [as_bytes_bind] at h
    obtain ⟨w, r'', hsplit, hw, hst⟩ := json.scan.split isDigit (rest p.src i1)
    obtain ⟨k, hk, hsw, -⟩ := digits_complete fits w i1 hsplit hw hst
    rw [hk, bind_ok, byte_eq, bind_ok] at h
    obtain ⟨w', rfl⟩ : ∃ w', w = d :: w' := by
      cases w with
      | nil =>
        rw [hr0, List.nil_append] at hsplit
        exact absurd hd (hst d (by rw [← hsplit]; simp))
      | cons d' w' =>
        rw [hr0, List.cons_append] at hsplit
        exact ⟨w', by rw [(List.cons.inj hsplit).1]⟩
    refine tail (w := d :: w') (x := x) hsw (by simp) hw
      (by rw [significand_append _ hfit, ← hS1, significand_over _ hover]; simp) (by rw [iadd_val hx, hap]; omega) ?_
    cases hrk : rest p.src k with
    | nil => rw [hrk] at h; exact end_sound h
    | cons c r' =>
      rw [hrk] at h
      simp only [List.head?_cons] at h
      split at h
      · exact exp_parts fits hrk (.inl (by decide)) h
      · exact exp_parts fits hrk (.inr (by decide)) h
      · exact end_sound h

/-! ## Integers past 64 bits -/

/-- What the loop over an integer's digits past 64 bits answers: the digits, to their end, and the
count `c` raised by one for each, saturating at `i32::MAX`. -/
def IntCounted (src : Slice Std.U8) (a : Std.Usize) (c : ℤ) (y : Std.I32) (b : Std.Usize) : Prop :=
  ∃ s, Span src a s b ∧ Digits s ∧ Stopped isDigit (rest src b) ∧
    y.val = min (c + s.length) I32.max

theorem long_integer_loop_sound (p : Parser) (fits : Fits p.src) : ∀ (n : Nat) (a : Std.Usize)
    (x : Std.I32) b y, 0 ≤ x.val → (rest p.src a).length < n →
    Parser.long_integer_loop p.src a p.remaining_depth p.content p.skip_key p.strict p.store
      p.ignored x = ok (b, y) → IntCounted p.src a x.val y b := by
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
  intro a x b y hx hn h
  unfold Parser.long_integer_loop at h
  rw [loop_unfold] at h
  obtain ⟨r, hb, h⟩ := bind_eq_ok h
  dsimp only at hb
  unfold Parser.long_integer_loop.body at hb
  simp only [byte_eq, bind_ok] at hb
  have stop : Stopped isDigit (rest p.src a) → r = done (a, x) → IntCounted p.src a x.val y b := by
    rintro hs rfl
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨[], Span.nil, by intro b hb; simp at hb, hs, ?_⟩
    have : x.val ≤ I32.max := by scalar_tac
    simp only [List.length_nil, Nat.cast_zero, Int.add_zero]; omega
  cases hr : rest p.src a with
  | nil =>
    rw [hr] at hb
    simp only [List.head?_nil, Result.ok.injEq] at hb
    exact stop (by rw [hr]; exact Stopped.nil) hb.symm
  | cons d t =>
    rw [hr] at hb
    simp only [List.head?_cons] at hb
    split at hb
    · split at hb
      · rename_i h1 h2
        have hd : isDigit d := digit_iff.mpr ⟨h1, h2⟩
        obtain ⟨j, hj, hs, hrj⟩ := advance_one fits hr
        obtain ⟨i3, hi3, hb⟩ := bind_eq_ok hb
        rw [hj, Result.ok.injEq] at hi3
        subst hi3
        obtain ⟨e1, he1, hb⟩ := bind_eq_ok hb
        simp only [lift, Result.ok.injEq] at he1
        rw [Result.ok.injEq] at hb
        subst hb
        simp only at h
        have he1v : e1.val = saturate (x.val + 1) := by
          rw [← he1, saturating_add_val]; rfl
        rw [saturate, i32_min, i32_max] at he1v
        obtain ⟨s', hs', hds', hst, hy⟩ := ih j e1 b y (by omega)
          (by rw [hrj]; rw [hr] at hn; simp at hn; omega)
          (by unfold Parser.long_integer_loop; exact h)
        refine ⟨d :: s', hs.trans hs', ?_, hst, ?_⟩
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          exacts [hd, hds' c hc]
        · rw [hy, he1v, i32_max, List.length_cons]; push_cast; omega
      · rename_i h1 h2
        rw [Result.ok.injEq] at hb
        exact stop (by rw [hr]; exact Stopped.cons fun hd => h2 (digit_iff.mp hd).2) hb.symm
    · rename_i h1
      rw [Result.ok.injEq] at hb
      exact stop (by rw [hr]; exact Stopped.cons fun hd => h1 (digit_iff.mp hd).1) hb.symm

/-- `long_integer` at the first of an integer's digits past 64 bits: the digits, each raising the
exponent, and the fraction and exponent after them. -/
theorem long_integer_sound {p q : Parser} {positive : Bool} {sig : Std.U64} {f : F64}
    {d : Std.U8} {r : Text} (fits : Fits p.src) (hr : rest p.src p.pos = d :: r) (hd : isDigit d)
    (h : Parser.long_integer p positive sig = ok (.Ok f, q)) :
    FloatRead p q (fun t S E => ∃ i' t', t = d :: (i' ++ t') ∧ Digits i' ∧
      FracParts sig.val (min ((i'.length + 1 : Nat) : ℤ) I32.max) t' S E) positive f := by
  unfold Parser.long_integer at h
  obtain ⟨⟨i, c⟩, hl, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  obtain ⟨s, hs, hds, hst, hc⟩ :=
    long_integer_loop_sound p fits _ p.pos 0#i32 i c (by decide) (Nat.lt_succ_self _) hl
  obtain ⟨i', rfl⟩ : ∃ i', s = d :: i' := by
    cases s with
    | nil =>
      have := hs.1
      rw [List.nil_append, hr] at this
      exact absurd hd (hst d (by rw [← this]; simp))
    | cons d' i' =>
      have := hs.1
      rw [hr, List.cons_append] at this
      exact ⟨i', by rw [(List.cons.inj this).1]⟩
  have hcv : c.val = min ((i'.length + 1 : Nat) : ℤ) I32.max := by
    rw [hc]; simp
  have hdi' : Digits i' := fun c hc => hds c (List.mem_cons_of_mem _ hc)
  have hread : FloatRead { p with pos := i } q (FracParts sig.val c.val) positive f := by
    rw [byte_eq, bind_ok] at h
    cases hri : rest p.src i with
    | nil => rw [hri] at h; exact (end_sound h).mono fun _ _ _ he => .inl he
    | cons b r' =>
      rw [hri] at h
      simp only [List.head?_cons] at h
      split at h
      · exact (decimal_sound (p := { p with pos := i }) fits hri h).mono fun _ _ _ ⟨t', ht, he⟩ =>
          .inr ⟨t', by rw [ht]; rfl, he⟩
      · exact (exp_parts (p := { p with pos := i }) fits hri (.inl (by decide)) h).mono
          fun _ _ _ he => .inl he
      · exact (exp_parts (p := { p with pos := i }) fits hri (.inr (by decide)) h).mono
          fun _ _ _ he => .inl he
      · exact (end_sound h).mono fun _ _ _ he => .inl he
  exact hread.after hs fun t S E he => ⟨i', t, by simp, hdi', by rw [← hcv]; exact he⟩

/-! ## Negative integers -/

theorem negative_magnitude : read.NEGATIVE_MAGNITUDE_MAX = 9223372036854775808#u64 := by
  unfold read.NEGATIVE_MAGNITUDE_MAX; rfl

/-- `negative_integer`: an `i64` from -1 down to -2^63, and otherwise the float of the significand. -/
theorem negative_integer_sound {p : Parser} {sig : Std.U64} {n}
    (h : Parser.negative_integer p sig = ok (.Ok n)) :
    (∃ v : Std.I64, n = .I64 v ∧ 0 < sig.val ∧ sig.val ≤ 2 ^ 63 ∧ v.val = -(sig.val : ℤ)) ∨
      ∃ f, n = .F64 f ∧ Valued false sig.val 0 f := by
  unfold Parser.negative_integer at h
  have float : ∀ {r : core.result.Result F64 error.Error},
      Parser.float_value p false sig 0#i32 = ok r → (do
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          ok (core.result.Result.Ok (number.Num.F64 val))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            number.Num (core.convert.FromSame error.Error) residual) = ok (.Ok n) →
      ∃ f, n = .F64 f ∧ Valued false sig.val 0 f := by
    intro r hr h
    cases r with
    | Err e => rw [branch_err, bind_ok] at h; simp [residual_error] at h
    | Ok fv =>
      rw [branch_ok, bind_ok] at h
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h
      exact ⟨fv, h.symm, float_value_ok hr⟩
  split at h
  · obtain ⟨r, hr, h⟩ := bind_eq_ok h
    exact .inr (float hr h)
  · rename_i h0
    rw [negative_magnitude] at h
    split at h
    · obtain ⟨r, hr, h⟩ := bind_eq_ok h
      exact .inr (float hr h)
    · rename_i hle
      have h0' : sig.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by rw [e]; rfl))
      have hle' : sig.val ≤ 9223372036854775808 := by scalar_tac
      obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      have hi1v := sub_val hi1
      have h1 : (1#u64 : Std.U64).val = 1 := rfl
      rw [h1] at hi1v
      simp only [lift, bind_ok] at h
      have hc : (UScalar.hcast .I64 i1).val = i1.val := by
        rw [UScalar.hcast_val_eq]
        simp only [IScalarTy.numBits]
        rw [_root_.Int.bmod_eq_of_le] <;> omega
      obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
      obtain ⟨z, hz, hzv⟩ := ok_of_spec (HNeg.hNeg.step (UScalar.hcast .I64 i1) (by
        intro e; rw [hc] at e
        have : IScalar.min IScalarTy.I64 = -9223372036854775808 := by scalar_tac
        rw [this] at e; omega))
      rw [hz, Result.ok.injEq] at hi3
      subst hi3
      obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h
      refine .inl ⟨i4, h.symm, by omega, by omega, ?_⟩
      rw [isub_val hi4, hzv, hc]
      have : (1#i64 : Std.I64).val = 1 := rfl
      rw [this]; omega

/-! ## After an integer's digits -/

/-- What `after_integer` answers after an integer's digits of value `sig`: the integer, a `u64` where
it's positive or an `i64` where it's negative and fits, or the float of the fraction and exponent
`t` after it. -/
def AfterValue (positive : Bool) (sig : Std.U64) (t : Text) : number.Num → Prop
  | .U64 x => positive = true ∧ t = [] ∧ x = sig
  | .I64 v => positive = false ∧ t = [] ∧ 0 < sig.val ∧ sig.val ≤ 2 ^ 63 ∧ v.val = -(sig.val : ℤ)
  | .F64 f => ∃ S E, FracParts sig.val 0 t S E ∧ Valued positive S E f

theorem FloatRead.after_value {p q : Parser} {positive : Bool} {sig : Std.U64} {f : F64}
    (h : FloatRead p q (FracParts sig.val 0) positive f) :
    q = { p with pos := q.pos } ∧ ∃ t, Span p.src p.pos t q.pos ∧ AfterValue positive sig t (.F64 f) := by
  obtain ⟨hq, t, S, E, ht, he, hv⟩ := h
  exact ⟨hq, t, ht, S, E, he, hv⟩

theorem after_integer_sound {p q : Parser} {positive : Bool} {sig : Std.U64} {n}
    (fits : Fits p.src) (h : Parser.after_integer p positive sig = ok (.Ok n, q)) :
    q = { p with pos := q.pos } ∧ ∃ t, Span p.src p.pos t q.pos ∧ AfterValue positive sig t n := by
  unfold Parser.after_integer at h
  rw [byte_eq, bind_ok] at h
  have h0 : (0#i32 : Std.I32).val = 0 := rfl
  have plain : (if positive = true then ok (core.result.Result.Ok (number.Num.U64 sig), p)
      else do
        let r ← Parser.negative_integer p sig
        ok (r, p)) = ok (.Ok n, q) →
      q = { p with pos := q.pos } ∧ ∃ t, Span p.src p.pos t q.pos ∧ AfterValue positive sig t n := by
    intro h
    cases positive
    · simp only [Bool.false_eq_true, ite_false] at h
      obtain ⟨r, hr, h⟩ := bind_eq_ok h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨rfl, [], Span.nil, ?_⟩
      rcases negative_integer_sound hr with ⟨v, rfl, hp, h63, hv⟩ | ⟨f, rfl, hf⟩
      · exact ⟨rfl, rfl, hp, h63, hv⟩
      · exact ⟨_, _, .inl (.inl ⟨rfl, rfl, rfl⟩), hf⟩
    · simp only [ite_true, Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, [], Span.nil, rfl, rfl, rfl⟩
  cases hr : rest p.src p.pos with
  | nil => rw [hr] at h; exact plain h
  | cons b r' =>
    rw [hr] at h
    simp only [List.head?_cons] at h
    split at h
    · obtain ⟨⟨r, q1⟩, hd, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      cases r with
      | Err e => rw [branch_err, bind_ok] at h; obtain ⟨_, h1, h⟩ := bind_eq_ok h
                 simp [residual_error] at h1; subst h1; simp at h
      | Ok f =>
        rw [branch_ok, bind_ok] at h
        simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine FloatRead.after_value ((decimal_sound fits hr hd).mono fun _ _ _ ⟨t', ht, he⟩ =>
          .inr ⟨t', by rw [ht]; rfl, ?_⟩)
        rw [h0] at he; exact he
    · obtain ⟨⟨r, q1⟩, hd, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      cases r with
      | Err e => rw [branch_err, bind_ok] at h; obtain ⟨_, h1, h⟩ := bind_eq_ok h
                 simp [residual_error] at h1; subst h1; simp at h
      | Ok f =>
        rw [branch_ok, bind_ok] at h
        simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine FloatRead.after_value ((exp_parts fits hr (.inl (by decide)) hd).mono
          fun _ _ _ he => .inl ?_)
        rw [h0] at he; exact he
    · obtain ⟨⟨r, q1⟩, hd, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      cases r with
      | Err e => rw [branch_err, bind_ok] at h; obtain ⟨_, h1, h⟩ := bind_eq_ok h
                 simp [residual_error] at h1; subst h1; simp at h
      | Ok f =>
        rw [branch_ok, bind_ok] at h
        simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine FloatRead.after_value ((exp_parts fits hr (.inr (by decide)) hd).mono
          fun _ _ _ he => .inl ?_)
        rw [h0] at he; exact he
    · exact plain h

/-! ## The integer -/

/-- The value of an integer `i` within a `u64` with the fraction and exponent `t` after it. -/
theorem unsigned_after {i t : Text} {positive : Bool} {sig : Std.U64} {n} (hi : Int i)
    (hv : valueFrom 0 i = sig.val) (h : AfterValue positive sig t n) :
    UnsignedValue positive (i ++ t) n := by
  cases n with
  | U64 x =>
    obtain ⟨hp, rfl, rfl⟩ := h
    exact ⟨hp, by simpa using hi, by simpa using hv.symm⟩
  | I64 v =>
    obtain ⟨hp, rfl, h0, h63, hv'⟩ := h
    simp only [List.append_nil]
    exact ⟨hp, hi, by omega, by omega, by rw [hv', hv]⟩
  | F64 f =>
    obtain ⟨S, E, he, hf⟩ := h
    have hfit : valueFrom 0 i ≤ U64.max := by rw [hv]; exact u64_le_max sig
    have hsig : significand 0 i = (sig.val, i.length) := by
      have := significand_append [] hfit
      simp only [List.append_nil] at this
      rw [this, significand_nil, hv]; simp
    refine ⟨S, E, ⟨i, t, rfl, hi, ?_⟩, hf⟩
    rw [hsig]
    simp only [Nat.sub_self, Nat.cast_zero]
    rw [show min (0 : ℤ) I32.max = 0 by rw [i32_max]; decide]
    exact he

theorem int_cons {b : Std.U8} {s : Text} (h1 : 0x31 ≤ b.val) (h9 : b.val ≤ 0x39) (hs : Digits s) :
    Int (b :: s) := .inr ⟨b, s, rfl, h1, h9, hs⟩

theorem integer_sound {p q : Parser} {positive : Bool} {n} (fits : Fits p.src)
    (h : Parser.integer p positive = ok (.Ok n, q)) :
    q = { p with pos := q.pos } ∧ ∃ u, Span p.src p.pos u q.pos ∧ UnsignedValue positive u n := by
  unfold Parser.integer at h
  rw [byte_eq, bind_ok] at h
  cases hr : rest p.src p.pos with
  | nil => rw [hr] at h; exact absurd h err_ne
  | cons b r =>
    rw [hr] at h
    simp only [List.head?_cons] at h
    obtain ⟨k, hk, hsk, hrk⟩ := advance_one fits hr
    rw [hk, bind_ok] at h
    split at h
    · rw [byte_eq, bind_ok] at h
      have zero : ∀ {q'}, Parser.after_integer { p with pos := k } positive 0#u64 = ok (.Ok n, q') →
          q' = q → q = { p with pos := q.pos } ∧ ∃ u, Span p.src p.pos u q.pos ∧
            UnsignedValue positive u n := by
        intro q' h' hq
        subst hq
        obtain ⟨hq, t, ht, ha⟩ := after_integer_sound (p := { p with pos := k }) fits h'
        refine ⟨by rw [hq], _, hsk.trans ht, unsigned_after (.inl (by decide))
          (by simp [valueFrom, shift]; decide) ha⟩
      dsimp only at h
      split at h
      · exact zero h rfl
      · split at h
        · split at h
          · exact absurd h err_ne
          · exact zero h rfl
        · exact zero h rfl
    · split at h
      · split at h
        · rename_i hne h1 h2
          obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
          simp only [lift, bind_ok] at h
          rw [as_bytes_bind] at h
          obtain ⟨x, j, over, hd, hc⟩ :=
            json.scan.digits_spec fits k (core.convert.num.FromU64U8.from i1)
          rw [hd, bind_ok] at h
          simp only [uncurry_apply_pair] at h
          have hi1v := sub_val hi1
          have h48 : (48#u8 : Std.U8).val = 48 := rfl
          rw [h48] at hi1v
          have hb1 : 0x31 ≤ b.val := by have : (49#u8 : Std.U8).val = 49 := rfl; scalar_tac
          have hb9 : b.val ≤ 0x39 := by have : (57#u8 : Std.U8).val = 57 := rfl; scalar_tac
          have hv0 : (core.convert.num.FromU64U8.from i1).val = shift 0 b := by
            rw [core.convert.num.FromU64U8.from_val_eq]; unfold shift; omega
          obtain ⟨s, hs, hds, hxv, hc⟩ := hc
          have hval : valueFrom 0 (b :: s) = x.val := by rw [valueFrom_cons, hxv, hv0]
          have hint : ∀ {s'}, Digits s' → Int (b :: (s ++ s')) := fun hs' =>
            int_cons hb1 hb9 fun c hc => by
              rcases List.mem_append.mp hc with hc | hc
              exacts [hds c hc, hs' c hc]
          cases over
          · simp only [Bool.false_eq_true, ite_false] at h
            obtain ⟨hq, t, ht, ha⟩ := after_integer_sound (p := { p with pos := j }) fits h
            refine ⟨by rw [hq], (b :: s) ++ t, ?_, unsigned_after ?_ hval ha⟩
            · have := hsk.trans (hs.trans ht); simpa using this
            · simpa using hint (s' := []) (by simp [Digits])
          · simp only [ite_true] at h
            obtain ⟨d, r', hrd, hdd, hover⟩ := hc
            obtain ⟨⟨r1, q1⟩, hl, h⟩ := bind_eq_ok h
            simp only [uncurry_apply_pair] at h
            cases r1 with
            | Err e => rw [branch_err, bind_ok] at h; obtain ⟨_, h1, h⟩ := bind_eq_ok h
                       simp [residual_error] at h1; subst h1; simp at h
            | Ok f =>
              rw [branch_ok, bind_ok] at h
              simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              obtain ⟨hq, t, S, E, ht, ⟨i', t', rfl, hdi', he⟩, hf⟩ :=
                long_integer_sound (p := { p with pos := j }) fits hrd hdd hl
              refine ⟨by rw [hq], (b :: (s ++ d :: i')) ++ t', ?_, S, E,
                ⟨b :: (s ++ d :: i'), t', rfl, hint ?_, ?_⟩, hf⟩
              · have := hsk.trans (hs.trans ht); simpa using this
              · intro c hc
                rcases List.mem_cons.mp hc with rfl | hc
                exacts [hdd, hdi' c hc]
              · have hfit : valueFrom 0 (b :: s) ≤ U64.max := by rw [hval]; exact u64_le_max x
                have hover' : U64.max < shift (valueFrom 0 (b :: s)) d := by
                  rw [hval, hxv]; rw [valueFrom_append, valueFrom_cons, valueFrom_nil] at hover
                  rw [hv0] at hover ⊢; exact hover
                have hsig : significand 0 (b :: (s ++ d :: i')) = (x.val, s.length + 1) := by
                  have := significand_append (d :: i') hfit
                  rw [List.cons_append] at this
                  rw [this, significand_over _ hover', hval]; simp
                rw [hsig]
                have : (b :: (s ++ d :: i')).length - (s.length + 1) = i'.length + 1 := by
                  simp only [List.length_cons, List.length_append]; omega
                rw [this]; exact he
        · exact absurd h err_ne
      · exact absurd h err_ne

/-! ## A number -/

/-- **A number.** `text_number` reads RFC 8259's `number`, and answers the value serde_json's
`parse_number` gives it: a `u64` for a positive integer within one, an `i64` for a negative integer
within one, and otherwise the float `f64_from_parts` makes of the significand and exponent its
digits write. -/
theorem text_number_sound {p q : Parser} {n} (fits : Fits p.src)
    (h : Parser.text_number p = ok (.Ok n, q)) :
    q = { p with pos := q.pos } ∧ ∃ t, Span p.src p.pos t q.pos ∧ NumberValue t n := by
  unfold Parser.text_number at h
  rw [byte_eq, bind_ok] at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  obtain ⟨⟨i, positive⟩, hi, h⟩ := bind_eq_ok h
  cases b
  · simp only [Bool.false_eq_true, ite_false, Result.ok.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    obtain ⟨hq, u, hu, hv⟩ := integer_sound (p := { p with pos := p.pos }) fits h
    exact ⟨hq, u, hu, .inl hv⟩
  · simp only [ite_true] at hi
    obtain ⟨i1, hi1, hi⟩ := bind_eq_ok hi
    simp only [Result.ok.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    cases hr : rest p.src p.pos with
    | nil =>
      rw [hr] at hb
      simp only [List.head?_nil, core.option.Option.Insts.CoreCmpPartialEqOption.eq,
        Result.ok.injEq] at hb
      cases hb
    | cons c r =>
      rw [hr] at hb
      simp only [List.head?_cons, core.option.Option.Insts.CoreCmpPartialEqOption.eq,
        core.cmp.impls.PartialEqU8.eq, Result.ok.injEq] at hb
      have hc : c = 0x2D#u8 := by simpa using hb
      subst hc
      obtain ⟨j, hj, hs, -⟩ := advance_one fits hr
      rw [hj, Result.ok.injEq] at hi1
      subst hi1
      obtain ⟨hq, u, hu, hv⟩ := integer_sound (p := { p with pos := j }) fits h
      exact ⟨by rw [hq], _, hs.trans hu, .inr ⟨u, rfl, hv⟩⟩

/-! ## The grammar -/

theorem exp_parts_exp {s x e S E} (h : ExpParts s x e S E) : e = [] ∨ Exp e := by
  rcases h with ⟨rfl, -, -⟩ | ⟨mark, e', rfl, hm, sign, ds, rfl, hsign, hne, hds, -⟩
  · exact .inl rfl
  · obtain ⟨d, ds', rfl⟩ := List.exists_cons_of_ne_nil hne
    exact .inr ⟨mark, sign, d, ds', rfl, hm, hsign, hds d (by simp),
      fun b hb => hds b (List.mem_cons_of_mem _ hb)⟩

theorem frac_parts_grammar {s x t S E} (h : FracParts s x t S E) :
    ∃ f e, t = f ++ e ∧ (f = [] ∨ Frac f) ∧ (e = [] ∨ Exp e) := by
  rcases h with he | ⟨t', rfl, ds, e, rfl, hne, hds, he⟩
  · exact ⟨[], t, rfl, .inl rfl, exp_parts_exp he⟩
  · obtain ⟨d, ds', rfl⟩ := List.exists_cons_of_ne_nil hne
    exact ⟨0x2E#u8 :: d :: ds', e, by simp, .inr ⟨d, ds', rfl, hds d (by simp),
      fun b hb => hds b (List.mem_cons_of_mem _ hb)⟩, exp_parts_exp he⟩

theorem unsigned_of_value {positive : Bool} {u : Text} {n} (h : UnsignedValue positive u n) :
    Unsigned u := by
  cases n with
  | U64 x => exact ⟨u, [], [], by simp, h.2.1, .inl rfl, .inl rfl⟩
  | I64 v => exact ⟨u, [], [], by simp, h.2.1, .inl rfl, .inl rfl⟩
  | F64 f =>
    obtain ⟨S, E, ⟨i, t, rfl, hi, ht⟩, -⟩ := h
    obtain ⟨f', e, rfl, hf, he⟩ := frac_parts_grammar ht
    exact ⟨i, f', e, rfl, hi, hf, he⟩

theorem NumberValue.number {t : Text} {n} (h : NumberValue t n) : Number t := by
  rcases h with h | ⟨u, rfl, h⟩
  exacts [.inl (unsigned_of_value h), .inr ⟨u, rfl, unsigned_of_value h⟩]

end json.read
