/-
The number conversions of `src/scan.rs`, proved on the extracted code: `digits` reads the value of
the decimal digits before it or says which digit takes it past a `u64`, and `decimal` writes the
one decimal form that RFC 8259 allows for a `u64`.
-/
module
public import Aeneas
public import Json.Funs
public import Json.Proofs.Grammar
public import Json.Proofs.Scan
import all Aeneas.Data.List.List
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow

namespace json.scan
open rfc8259

/-- A digit after the number `v`. -/
def shift (v : Nat) (d : Std.U8) : Nat := v * 10 + (d.val - 48)

/-- The number that the digits `ds` write after the number `v`. -/
def valueFrom (v : Nat) (ds : Text) : Nat := List.foldl shift v ds

theorem valueFrom_nil (v : Nat) : valueFrom v [] = v := rfl

theorem valueFrom_cons (v : Nat) (d) (s : Text) : valueFrom v (d :: s) = valueFrom (shift v d) s := by
  unfold valueFrom; rw [List.foldl_cons]

theorem valueFrom_append (v : Nat) (s t : Text) :
    valueFrom v (s ++ t) = valueFrom (valueFrom v s) t := by
  unfold valueFrom; rw [List.foldl_append]

theorem valueFrom_eq (v : Nat) (s : Text) : valueFrom v s = v * 10 ^ s.length + valueFrom 0 s := by
  induction s generalizing v with
  | nil => simp [valueFrom_nil]
  | cons d s ih =>
    rw [valueFrom_cons, valueFrom_cons, ih, ih (shift 0 d), List.length_cons, Nat.pow_succ]
    unfold shift
    generalize 10 ^ s.length = p
    generalize d.val - 48 = q
    generalize valueFrom 0 s = t
    simp only [Nat.zero_mul, Nat.zero_add, Nat.add_mul]
    rw [Nat.mul_assoc, Nat.mul_comm 10 p, Nat.add_assoc]

/-- What `digits` answers where the digits end, or where one takes the number past a `u64`. -/
def Counted (src : Slice Std.U8) (i : Std.Usize) (v : Nat) (x : Std.U64) (j : Std.Usize)
    (over : Bool) : Prop :=
  ∃ s, Span src i s j ∧ Digits s ∧ x.val = valueFrom v s ∧
    if over then ∃ d r, rest src j = d :: r ∧ isDigit d ∧ U64.max < valueFrom v (s ++ [d])
    else Stopped isDigit (rest src j)

theorem digits_step {src : Slice Std.U8} {i : Std.Usize} {v : Std.U64} {d r} (fits : Fits src)
    (h : rest src i = d :: r) (hd : isDigit d) :
    (U64.max < shift v.val d ∧ digits_loop.body src i v = ok (done (v, i, true))) ∨
      ∃ (w : Std.U64) (j : Std.Usize), w.val = shift v.val d ∧ i + 1#usize = ok j ∧
        digits_loop.body src i v = ok (cont (j, w)) := by
  obtain ⟨h1, h2⟩ := digit_iff.mp hd
  obtain ⟨j, hj, hs, hr⟩ := advance_one fits h
  obtain ⟨n, hn, hnv⟩ : ∃ n, d - 48#u8 = ok n ∧ n.val = d.val - 48 := by
    obtain ⟨n, hn, h⟩ := ok_of_spec (U8.sub_spec (x := d) (y := 48#u8) (by scalar_tac))
    exact ⟨n, hn, by scalar_tac⟩
  have hd9 : d.val ≤ 57 := by scalar_tac
  have hw : ∃ w : Std.U64, core.convert.num.FromU64U8.from n = w ∧ w.val = d.val - 48 :=
    ⟨_, rfl, by
      rw [← hnv]; exact core.convert.num.FromU64U8.from_val_eq n⟩
  obtain ⟨w, hw, hwv⟩ := hw
  obtain ⟨t, ht, htv⟩ : ∃ t, core.num.U64.MAX / 10#u64 = ok t ∧ t.val = 1844674407370955161 := by
    obtain ⟨t, ht, h⟩ := ok_of_spec (U64.div_spec core.num.U64.MAX (y := 10#u64) (by decide))
    exact ⟨t, ht, by rw [h]; rfl⟩
  obtain ⟨m, hm, hmv⟩ : ∃ m, core.num.U64.MAX % 10#u64 = ok m ∧ m.val = 5 := by
    obtain ⟨t, ht, h⟩ := ok_of_spec (U64.rem_spec core.num.U64.MAX (y := 10#u64) (by decide))
    exact ⟨t, ht, by rw [h]; rfl⟩
  have add : v.val * 10 + w.val ≤ U64.max →
      ∃ x y : Std.U64, v * 10#u64 = ok x ∧ x + w = ok y ∧ y.val = v.val * 10 + w.val := by
    intro hle
    obtain ⟨x, hx, hxv⟩ := ok_of_spec (U64.mul_spec (x := v) (y := 10#u64) (by scalar_tac))
    obtain ⟨y, hy, hyv⟩ := ok_of_spec (U64.add_spec (x := x) (y := w) (by scalar_tac))
    exact ⟨x, y, hx, hy, by rw [hyv, hxv]; rfl⟩
  have hmax : U64.max = 18446744073709551615 := by scalar_tac
  unfold shift
  rw [← hwv]
  unfold digits_loop.body
  simp only [get_eq, h, List.head?_cons, bind_ok, h1, h2, ite_true, hn, hj, lift, hw, ht, hm]
  by_cases c1 : v ≥ t
  · have c1' : t.val ≤ v.val := by scalar_tac
    simp only [c1, ite_true]
    by_cases c2 : v > t
    · have c2' : t.val < v.val := by scalar_tac
      exact .inl ⟨by omega, by simp only [c2, ite_true]⟩
    · have c2' : ¬ t.val < v.val := by scalar_tac
      by_cases c3 : w > m
      · have c3' : m.val < w.val := by scalar_tac
        exact .inl ⟨by omega, by simp only [c2, c3, ite_true, ite_false]⟩
      · have c3' : ¬ m.val < w.val := by scalar_tac
        obtain ⟨x, y, hx, hy, hyv⟩ := add (by omega)
        exact .inr ⟨y, j, hyv, rfl, by simp only [c2, c3, ite_false, hx, hy, bind_ok]⟩
  · have c1' : ¬ t.val ≤ v.val := by scalar_tac
    obtain ⟨x, y, hx, hy, hyv⟩ := add (by omega)
    exact .inr ⟨y, j, hyv, rfl, by simp only [c1, ite_false, hx, hy, bind_ok]⟩

theorem digits_loop_spec {src : Slice Std.U8} (fits : Fits src) : ∀ (n : Nat) (i : Std.Usize)
    (v : Std.U64), (rest src i).length < n →
      ∃ x j over, digits_loop i src v = ok (x, j, over) ∧ Counted src i v.val x j over := by
  intro n
  induction n with
  | zero => intro i v h; omega
  | succ n ih =>
    intro i v hn
    have stop : Stopped isDigit (rest src i) → digits_loop.body src i v = ok (done (v, i, false)) := by
      intro hs
      unfold digits_loop.body
      rw [get_eq]
      cases h : rest src i with
      | nil => simp
      | cons d r =>
        have hd : ¬ isDigit d := hs d (by simp [h])
        rw [digit_iff] at hd
        by_cases h1 : 48#u8 ≤ d
        · have h2 : ¬ d ≤ 57#u8 := fun h2 => hd ⟨h1, h2⟩
          simp only [List.head?_cons, bind_ok, h1, h2, ite_true, ite_false]
        · simp only [List.head?_cons, bind_ok, h1, ite_false]
    unfold digits_loop
    rw [loop_unfold]
    dsimp only
    by_cases hs : Stopped isDigit (rest src i)
    · rw [stop hs]
      exact ⟨v, i, false, by simp, [], .nil, by intro b hb; simp at hb, rfl, by simpa using hs⟩
    · cases h : rest src i with
      | nil => exact absurd (h ▸ .nil) hs
      | cons d r =>
        have hd : isDigit d := by
          by_contra hd
          exact hs (by rw [h]; exact .cons hd)
        rcases digits_step (v := v) fits h hd with ⟨hlt, hb⟩ | ⟨w, j, hw, hj, hb⟩
        · rw [hb]
          exact ⟨v, i, true, by simp, [], .nil, by intro b hb; simp at hb, rfl,
            by simp only [ite_true]; exact ⟨d, r, h, hd, hlt⟩⟩
        · obtain ⟨j', hj', hs1, hr⟩ := advance_one fits h
          rw [hj] at hj'
          obtain rfl : j = j' := by simpa using hj'
          obtain ⟨x, k, over, hl, s, hs2, hds, hx, ho⟩ := ih j w (by
            rw [hr]; rw [h] at hn; simp at hn; omega)
          rw [hb]
          refine ⟨x, k, over, by simp only [bind_ok]; exact hl, d :: s, hs1.trans hs2, ?_, ?_, ?_⟩
          · intro b hb
            rcases List.mem_cons.mp hb with rfl | hb
            exacts [hd, hds b hb]
          · rw [valueFrom_cons, ← hw, hx]
          · simp only [List.cons_append, valueFrom_cons, ← hw]; exact ho

/-- `digits` reads the digits at `i` into the number they write after `v`, and stops early only at a
digit that takes it past a `u64`. -/
theorem digits_spec {src : Slice Std.U8} (fits : Fits src) (i : Std.Usize) (v : Std.U64) :
    ∃ x j over, digits src i v = ok (x, j, over) ∧ Counted src i v.val x j over :=
  digits_loop_spec fits _ i v (Nat.lt_succ_self _)

/-! ## Writing a number -/

/-- The octet of the digit `n`. -/
theorem digit_ok {p : Std.U8} (h : p.val < 10) :
    ∃ b, 48#u8 + p = ok b ∧ isDigit b ∧ b.val - 48 = p.val ∧ b.val = 48 + p.val := by
  obtain ⟨b, hb, hv⟩ := ok_of_spec (U8.add_spec (x := 48#u8) (y := p) (by scalar_tac))
  have hv : b.val = 48 + p.val := by scalar_tac
  exact ⟨b, hb, by unfold isDigit; omega, by omega, hv⟩

/-- `decimal` has written the digits after `start`, and they follow `value` in `v`. -/
def Written (v : Nat) (value : Std.U64) (text : Array Std.U8 20#usize) (start : Std.Usize) : Prop :=
  start.val ≤ 20 ∧ value.val < 10 ^ start.val ∧ Digits (text.val.drop start.val) ∧
    valueFrom value.val (text.val.drop start.val) = v ∧ (value.val = 0 → start.val = 20)

theorem set_drop {l : Text} {k : Nat} (b : Std.U8) (h : k < l.length) :
    (l.set k b).drop k = b :: l.drop (k + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using h)]
  simp [List.drop_set_of_lt]

theorem update_ok {text : Array Std.U8 20#usize} {k : Std.Usize} (b : Std.U8) (h : k.val < 20) :
    ∃ text' : Array Std.U8 20#usize, Array.update text k b = ok text' ∧
      text'.val = text.val.set k.val b := by
  obtain ⟨t, ht, hv⟩ := ok_of_spec (Array.update_spec text k b (by scalar_tac))
  exact ⟨t, ht, by rw [hv, Array.set_val_eq]⟩

theorem cast_ok {x : Std.U64} (h : x.val < 256) : (UScalar.cast .U8 x).val = x.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simpa using h)

theorem divmod {p : Std.U8} : ∃ q m, p / 10#u8 = ok q ∧ p % 10#u8 = ok m ∧
    q.val = p.val / 10 ∧ m.val = p.val % 10 := by
  obtain ⟨q, hq, hqv⟩ := ok_of_spec (U8.div_spec p (y := 10#u8) (by decide))
  obtain ⟨m, hm, hmv⟩ := ok_of_spec (U8.rem_spec p (y := 10#u8) (by decide))
  exact ⟨q, m, hq, hm, by rw [hqv]; rfl, by rw [hmv]; rfl⟩

theorem decimal_step {v value text start} (h : Written v value text start) (hc : 100 ≤ value.val) :
    ∃ value' text' start', decimal_loop.body value text start = ok (cont (value', text', start')) ∧
      Written v value' text' start' ∧ value'.val < value.val := by
  obtain ⟨hs, hlt, hds, hval, _⟩ := h
  have hlen : text.val.length = 20 := by scalar_tac
  have hs3 : 3 ≤ start.val := by
    by_contra hn
    have : 10 ^ start.val ≤ 10 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  obtain ⟨r, hr, hrv⟩ := ok_of_spec (U64.rem_spec value (y := 100#u64) (by decide))
  obtain ⟨q, hq, hqv⟩ := ok_of_spec (U64.div_spec value (y := 100#u64) (by decide))
  have hrv : r.val = value.val % 100 := by rw [hrv]; rfl
  have hqv : q.val = value.val / 100 := by rw [hqv]; rfl
  have hp := cast_ok (x := r) (by omega)
  obtain ⟨s1, hs1, hs1v⟩ := ok_of_spec (Usize.sub_spec (x := start) (y := 2#usize) (by scalar_tac))
  have hs1v : s1.val = start.val - 2 := by scalar_tac
  obtain ⟨a, b, ha, hb, hav, hbv⟩ := divmod (p := UScalar.cast .U8 r)
  obtain ⟨a', ha', da, va, _⟩ := digit_ok (p := a) (by omega)
  obtain ⟨b', hb', db, vb, _⟩ := digit_ok (p := b) (by omega)
  obtain ⟨t1, ht1, ht1v⟩ := update_ok (text := text) (k := s1) a' (by omega)
  obtain ⟨s2, hs2, hs2v⟩ := ok_of_spec (Usize.add_spec (x := s1) (y := 1#usize) (by scalar_tac))
  have hs2v : s2.val = s1.val + 1 := by scalar_tac
  obtain ⟨t2, ht2, ht2v⟩ := update_ok (text := t1) (k := s2) b' (by omega)
  have hdrop : t2.val.drop s1.val = a' :: b' :: text.val.drop start.val := by
    rw [ht2v, ht1v, hs2v, List.set_comm _ _ (by omega), set_drop _ (by simp; omega),
      set_drop _ (by omega)]
    congr 3; omega
  refine ⟨q, t2, s1, ?_, ⟨by omega, ?_, ?_, ?_, ?_⟩, by omega⟩
  · unfold decimal_loop.body
    have : value ≥ 100#u64 := by scalar_tac
    simp only [this, ite_true, hr, hq, hs1, ha, hb, ha', hb', ht1, ht2, hs2, bind_ok, lift]
  · have e : start.val = s1.val + 2 := by omega
    rw [e, Nat.pow_add] at hlt
    omega
  · rw [hdrop]
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    exacts [da, db, hds x hx]
  · rw [hdrop, valueFrom_cons, valueFrom_cons, ← hval]
    congr 1
    unfold shift
    omega
  · omega

theorem decimal_loop_spec {v} : ∀ (n : Nat) value text start, value.val < n →
    Written v value text start → ∃ value' text' start',
      decimal_loop value text start = ok (value', text', start') ∧
        Written v value' text' start' ∧ value'.val < 100 := by
  intro n
  induction n with
  | zero => intro value _ _ h; omega
  | succ n ih =>
    intro value text start hn h
    unfold decimal_loop
    rw [loop_unfold]
    dsimp only
    by_cases hc : 100 ≤ value.val
    · obtain ⟨value', text', start', hb, h', hlt⟩ := decimal_step h hc
      rw [hb]
      obtain ⟨a, b, c, hl, hr⟩ := ih value' text' start' (by omega) h'
      exact ⟨a, b, c, by simp only [bind_ok]; exact hl, hr⟩
    · refine ⟨value, text, start, ?_, h, by omega⟩
      have : ¬ value ≥ 100#u64 := by scalar_tac
      unfold decimal_loop.body
      simp only [this, ite_false, bind_ok]

/-- `decimal` writes `v` as RFC 8259's `int`, which has one form for each number: its digits' value
is `v`, and a leading zero stands alone. -/
theorem decimal_spec (v : Std.U64) : ∃ (text : Array Std.U8 20#usize) (start : Std.Usize),
    decimal v = ok (text, start) ∧ start.val < 20 ∧ Int (text.val.drop start.val) ∧
      valueFrom 0 (text.val.drop start.val) = v.val := by
  have hmax : DECIMAL_MAX.val = 20 := by unfold DECIMAL_MAX; rfl
  have init : Written v.val v (Array.repeat 20#usize 48#u8) DECIMAL_MAX := by
    have hd : (Array.repeat 20#usize 48#u8).val.drop DECIMAL_MAX.val = [] := by
      rw [hmax]; apply List.drop_eq_nil_of_le; scalar_tac
    have hv : v.val < 10 ^ 20 := by scalar_tac
    refine ⟨by omega, by rw [hmax]; exact hv, ?_, ?_, fun _ => hmax⟩
    · rw [hd]; intro b hb; simp at hb
    · rw [hd, valueFrom_nil]
  obtain ⟨value, text, start, hl, ⟨hs, hlt, hds, hval, hz⟩, hc⟩ :=
    decimal_loop_spec _ _ _ _ (Nat.lt_succ_self _) init
  have hlen : text.val.length = 20 := by scalar_tac
  have hs1 : 1 ≤ start.val := by
    by_contra hn
    have h0 : start.val = 0 := by omega
    rw [h0] at hlt; simp at hlt; omega
  have hp := cast_ok (x := value) (by omega)
  obtain ⟨a, b, ha, hb, hav, hbv⟩ := divmod (p := UScalar.cast .U8 value)
  obtain ⟨a', ha', da, va, hva⟩ := digit_ok (p := a) (by omega)
  obtain ⟨b', hb', db, vb, hvb⟩ := digit_ok (p := b) (by omega)
  obtain ⟨s1, hs1, hs1v⟩ := ok_of_spec (Usize.sub_spec (x := start) (y := 1#usize) (by scalar_tac))
  have hs1v : s1.val = start.val - 1 := by scalar_tac
  obtain ⟨⟨c, back⟩, hm, hmv⟩ :=
    ok_of_spec (Array.index_mut_usize_spec text s1 (by scalar_tac))
  have hback : back = text.set s1 := by simp at hmv; exact hmv.2
  have hdrop : (text.set s1 b').val.drop s1.val = b' :: text.val.drop start.val := by
    rw [Array.set_val_eq, set_drop _ (by omega)]
    congr 2; omega
  unfold decimal
  simp only [hl, bind_ok, lift, Std.uncurry_apply_pair, hs1, hb, hb', hm, hback]
  by_cases h10 : 10 ≤ value.val
  · have hc10 : UScalar.cast .U8 value ≥ 10#u8 := by scalar_tac
    have hs2 : 2 ≤ start.val := by
      by_contra hn
      have h0 : start.val = 1 := by omega
      rw [h0] at hlt; omega
    obtain ⟨s2, hs2, hs2v⟩ := ok_of_spec (Usize.sub_spec (x := s1) (y := 1#usize) (by scalar_tac))
    have hs2v : s2.val = s1.val - 1 := by scalar_tac
    obtain ⟨t, ht, htv⟩ := update_ok (text := text.set s1 b') (k := s2) a' (by omega)
    have hd2 : t.val.drop s2.val = a' :: b' :: text.val.drop start.val := by
      rw [htv, set_drop _ (by rw [Array.set_val_eq]; simp; omega), ← hdrop]
      congr 2; omega
    refine ⟨t, s2, by simp only [hc10, ite_true, hs2, ha, ha', ht, bind_ok], by omega, ?_, ?_⟩
    · rw [hd2]
      refine .inr ⟨a', _, rfl, by omega, by omega, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      exacts [db, hds x hx]
    · rw [hd2, valueFrom_cons, valueFrom_cons, ← hval]
      congr 1; unfold shift; omega
  · have hc10 : ¬ UScalar.cast .U8 value ≥ 10#u8 := by scalar_tac
    refine ⟨text.set s1 b', s1, by simp only [hc10, ite_false], by omega, ?_, ?_⟩
    · rw [hdrop]
      by_cases h0 : value.val = 0
      · left
        rw [List.drop_eq_nil_of_le (by have := hz h0; omega)]
        congr 1
        apply UScalar.eq_of_val_eq
        rw [hvb]; show 48 + b.val = 48; omega
      · exact .inr ⟨b', _, rfl, by omega, by omega, hds⟩
    · rw [hdrop, valueFrom_cons, ← hval]
      congr 1; unfold shift; omega

end json.scan
