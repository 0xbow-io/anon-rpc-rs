/-
TCP sequence arithmetic, proven on the extracted `Seq` methods: RFC 1982 serial order on 32 bits.
`lt a b` holds when `b` lies within 2^31 after `a`, so the order survives the wrap at 2^32.
-/
import Tcpip.Funs

open Aeneas Aeneas.Std Result

namespace tcpip

/-- The distance from `b` forward to `a`, modulo 2^32. -/
def gap (a b : seq.Seq) : Nat := (a.val + 2 ^ 32 - b.val) % 2 ^ 32

theorem u32_size : UScalar.size UScalarTy.U32 = 2 ^ 32 := by simp [U32.size_def, U32.numBits_def]

theorem u32_bound (a : Std.U32) : a.val < 2 ^ 32 := by scalar_tac

theorem wrapping_sub_val (a b : Std.U32) :
    (core.num.U32.wrapping_sub a b).val = gap a b := by
  have hb := u32_bound b
  rw [core.num.U32.wrapping_sub_val_eq, u32_size, gap]
  congr 1
  omega

theorem wrapping_add_val (a n : Std.U32) :
    (core.num.U32.wrapping_add a n).val = (a.val + n.val) % 2 ^ 32 := by
  rw [core.num.U32.wrapping_add_val_eq, u32_size]

theorem since_spec (a b : seq.Seq) :
    ∃ d, seq.Seq.since a b = ok d ∧ d.val = gap a b :=
  ⟨_, rfl, wrapping_sub_val a b⟩

theorem lt_spec (a b : seq.Seq) : seq.Seq.lt a b = ok (decide (2 ^ 31 ≤ gap a b)) := by
  simp only [seq.Seq.lt, lift, bind_ok]
  congr 1
  apply decide_eq_decide.mpr
  rw [GE.ge, UScalar.le_equiv, wrapping_sub_val]
  simp

theorem add_spec (a n : seq.Seq) :
    ∃ c, seq.Seq.add a n = ok c ∧ c.val = (a.val + n.val) % 2 ^ 32 :=
  ⟨core.num.U32.wrapping_add a n, by simp [seq.Seq.add, lift], wrapping_add_val a n⟩

theorem gap_lt (a b : seq.Seq) : gap a b < 2 ^ 32 := Nat.mod_lt _ (by norm_num)

/-- No sequence number is before itself. -/
theorem lt_irrefl (a : seq.Seq) : seq.Seq.lt a a = ok false := by
  rw [lt_spec]; simp [gap]

/-- The order is asymmetric, except between two numbers exactly 2^31 apart, where RFC 1982
leaves it undefined. -/
theorem lt_asymm (a b : seq.Seq) (hhalf : gap a b ≠ 2 ^ 31) (h : seq.Seq.lt a b = ok true) :
    seq.Seq.lt b a = ok false := by
  have ha := u32_bound a; have hb := u32_bound b
  rw [lt_spec] at h ⊢
  simp only [ok.injEq, decide_eq_true_eq] at h
  simp only [ok.injEq, decide_eq_false_iff_not, not_le]
  simp only [gap] at *
  omega

/-- Each number is before every number up to 2^31 - 1 past it, across the wrap. -/
theorem lt_add (a n : seq.Seq) (hpos : 0 < n.val) (hsmall : n.val < 2 ^ 31) :
    ∃ c, seq.Seq.add a n = ok c ∧ seq.Seq.lt a c = ok true ∧ seq.Seq.since c a = ok n := by
  obtain ⟨c, hc, hcv⟩ := add_spec a n
  have ha := u32_bound a; have hn := u32_bound n; have hcb := u32_bound c
  refine ⟨c, hc, ?_, ?_⟩
  · rw [lt_spec]
    simp only [ok.injEq, decide_eq_true_eq]
    simp only [gap] at *
    omega
  · obtain ⟨d, hd, hdv⟩ := since_spec c a
    rw [hd]
    congr 1
    apply UScalar.eq_of_val_eq
    simp only [gap] at *
    omega

/-- Adding one offset to both sides keeps their order. -/
theorem lt_shift (a b k c d : seq.Seq) (hc : seq.Seq.add a k = ok c) (hd : seq.Seq.add b k = ok d) :
    seq.Seq.lt c d = seq.Seq.lt a b := by
  obtain ⟨c', hc', hcv⟩ := add_spec a k
  obtain ⟨d', hd', hdv⟩ := add_spec b k
  rw [hc] at hc'; rw [hd] at hd'
  simp only [ok.injEq] at hc' hd'
  subst hc' hd'
  have ha := u32_bound a; have hb := u32_bound b; have hk := u32_bound k
  rw [lt_spec, lt_spec]
  congr 2
  apply propext
  simp only [gap] at *
  omega

/-- Order is transitive among numbers that span less than half the space. -/
theorem lt_trans (a b c : seq.Seq) (hspan : gap b a + gap c b < 2 ^ 31)
    (hab : seq.Seq.lt a b = ok true) (hbc : seq.Seq.lt b c = ok true) :
    seq.Seq.lt a c = ok true := by
  have ha := u32_bound a; have hb := u32_bound b; have hc := u32_bound c
  rw [lt_spec] at hab hbc ⊢
  simp only [ok.injEq, decide_eq_true_eq] at hab hbc ⊢
  simp only [gap] at *
  omega

theorem le_spec (a b : seq.Seq) :
    seq.Seq.le a b = ok (decide (a = b) || decide (2 ^ 31 ≤ gap a b)) := by
  unfold seq.Seq.le
  by_cases h : a = b
  · subst h; simp
  · simp [h, lt_spec]

theorem within_spec (s start : seq.Seq) (length : Std.U32) :
    seq.Seq.within s start length = ok (decide (gap s start < length.val)) := by
  unfold seq.Seq.within
  obtain ⟨d, hd, hdv⟩ := since_spec s start
  rw [hd]
  simp only [bind_ok, ok.injEq]
  apply decide_eq_decide.mpr
  rw [← hdv]
  simp [UScalar.lt_equiv]

theorem max_spec (a b : seq.Seq) :
    seq.Seq.max a b = ok (if 2 ^ 31 ≤ gap a b then b else a) := by
  unfold seq.Seq.max
  rw [lt_spec]
  by_cases h : 2147483648 ≤ gap a b <;> simp [h]

theorem min_spec (a b : seq.Seq) :
    seq.Seq.min a b = ok (if 2 ^ 31 ≤ gap a b then a else b) := by
  unfold seq.Seq.min
  rw [lt_spec]
  by_cases h : 2147483648 ≤ gap a b <;> simp [h]

end tcpip
