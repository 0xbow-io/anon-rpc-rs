/-
Montgomery form at the level of values: with a valid modulus, `mul` and `square` take the forms
`X R mod p` and `Y R mod p` to `X Y R mod p`, and `pow` (four-bit fixed windows) takes `A R mod p`
to `A^e R mod p` for the exponent's value `e`.
-/
import EccField.Proofs.Modulus

open Aeneas Aeneas.Std Result

namespace ecc_field

/-- `R` is a unit modulo an odd `p`, so it cancels. -/
theorem cancel_r {N : Std.Usize} (P u v : Nat) (hodd : P % 2 = 1)
    (h : u * R N % P = v * R N % P) : u % P = v % P := by
  have h2 : Nat.Coprime P 2 :=
    Nat.coprime_comm.mp ((Nat.prime_two.coprime_iff_not_dvd).mpr (by omega))
  exact Nat.ModEq.cancel_right_of_coprime (h2.pow_right (64 * N.val)) h

theorem mont_repr {N : Std.Usize} (P x y X Y r : Nat) (hodd : P % 2 = 1) (hr : r < P)
    (hx : x = X * R N % P) (hy : y = Y * R N % P) (h : r * R N % P = x * y % P) :
    r = X * Y * R N % P := by
  have h' : r * R N % P = X * Y * R N * R N % P := by
    rw [h, hx, hy, ← Nat.mul_mod]; congr 1; ring
  have := cancel_r (N := N) P r (X * Y * R N) hodd h'
  rwa [Nat.mod_eq_of_lt hr] at this

/-- `mul` on Montgomery forms. -/
theorem mul_repr {N : Std.Usize} (m : modulus.Modulus N) (hv : Valid m) (x y : Array Std.U64 N)
    (X Y : Nat) (hx : val x = X * R N % val m.p) (hy : val y = Y * R N % val m.p) :
    mont.mul x y m ⦃ r => val r = X * Y * R N % val m.p ⦄ := by
  have hP : 0 < val m.p := by have := hv.hp3; omega
  step with mul_spec x y m hv.hN hv.hinv (by rw [hx]; exact Nat.mod_lt _ hP) as ⟨r, hr1, hr2⟩
  exact mont_repr _ _ _ X Y _ hv.hodd hr1 hx hy hr2

/-- `square` on Montgomery forms. -/
theorem square_repr {N : Std.Usize} (m : modulus.Modulus N) (hv : Valid m) (x : Array Std.U64 N)
    (X : Nat) (hx : val x = X * R N % val m.p) :
    mont.square x m ⦃ r => val r = X * X * R N % val m.p ⦄ := by
  have hP : 0 < val m.p := by have := hv.hp3; omega
  step with square_spec x m hv.hN hv.hinv (by rw [hx]; exact Nat.mod_lt _ hP) as ⟨r, hr1, hr2⟩
  exact mont_repr _ _ _ X X _ hv.hodd hr1 hx hx hr2

/-! ## `pow` -/

theorem getElem_eq_getD' {α : Type} (l : List α) (k : Nat) (d : α) (h : k < l.length) :
    l[k] = l.getD k d := by
  simp [List.getD_eq_getElem?_getD, h]

theorem getD_set_eq {α : Type} (l : List α) (i k : Nat) (x d : α) (hi : i < l.length) :
    (l.set i x).getD k d = if k = i then x else l.getD k d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : k = i
  · subst h; simp [hi]
  · simp [Ne.symm h, h]

theorem window_bits_eq : mont.WINDOW_BITS = 4#usize := by unfold mont.WINDOW_BITS; rfl

theorem window_entries_spec : mont.WINDOW_ENTRIES ⦃ x => x.val = 16 ⦄ := by
  unfold mont.WINDOW_ENTRIES
  rw [window_bits_eq]
  step as ⟨x, hx, _⟩
  · cases System.Platform.numBits_eq <;> simp [*]
  · rw [hx, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by scalar_tac)]

theorem windows_per_limb_spec : mont.WINDOWS_PER_LIMB ⦃ x => x.val = 16 ⦄ := by
  unfold mont.WINDOWS_PER_LIMB
  rw [window_bits_eq]
  step as ⟨x, hx⟩
  rw [hx]

theorem pow_loop0_spec {N : Std.Usize} (base p : Array Std.U64 N) (inv : Std.U64)
    (one r2 pm2 : Array Std.U64 N) (sg : safegcd.SignedModulus 5#usize)
    (hv : Valid ⟨p, inv, one, r2, pm2, sg⟩) (A : Nat)
    (hA : val base = A * R N % val p) (table : Array (Array Std.U64 N) 16#usize)
    (entry : Std.Usize) (h1 : 1 ≤ entry.val) (h16 : entry.val ≤ 16)
    (ht : ∀ k < entry.val, val (table.val.getD k one) = A^k * R N % val p) :
    mont.pow_loop0 base p inv one r2 pm2 sg table entry ⦃ t =>
      ∀ k < 16, val (t.val.getD k one) = A^k * R N % val p ⦄ := by
  unfold mont.pow_loop0
  apply loop.spec_decr_nat
    (fun (x : Array (Array Std.U64 N) 16#usize × Std.Usize) => 16 - x.2.val)
    (fun x => 1 ≤ x.2.val ∧ x.2.val ≤ 16 ∧
      ∀ k < x.2.val, val (x.1.val.getD k one) = A^k * R N % val p)
  · rintro ⟨table, entry⟩ ⟨h1, h16, ht⟩
    simp only at h1 h16 ht ⊢
    unfold mont.pow_loop0.body
    step with window_entries_spec as ⟨we, hwe⟩
    split
    · step as ⟨e1, he1⟩
      step as ⟨prev, hprev⟩
      have hprev' : val prev = A^(entry.val - 1) * R N % val p := by
        rw [hprev, getElem_eq_getD' table.val _ one (by simp; omega), ← he1]
        exact ht _ (by omega)
      step with mul_repr ⟨p, inv, one, r2, pm2, sg⟩ hv prev base _ A hprev' hA as ⟨nxt, hnxt⟩
      step as ⟨t2, ht2⟩
      step as ⟨entry1, hentry1⟩
      refine ⟨by omega, by scalar_tac, ?_, by scalar_tac⟩
      intro k hk
      subst ht2
      rw [Array.set_val_eq, getD_set_eq _ _ _ _ _ (by simp; scalar_tac)]
      split
      · rename_i hke
        rw [hke, hnxt, ← pow_succ, Nat.sub_add_cancel h1]
      · exact ht k (by scalar_tac)
    · have : entry.val = 16 := by scalar_tac
      rw [WP.spec_ok]
      intro k hk
      exact ht k (by omega)
  · exact ⟨h1, h16, ht⟩

theorem pow_squarings_spec {N : Std.Usize} (p : Array Std.U64 N) (inv : Std.U64)
    (one r2 pm2 : Array Std.U64 N) (sg : safegcd.SignedModulus 5#usize)
    (hv : Valid ⟨p, inv, one, r2, pm2, sg⟩) (x : Array Std.U64 N)
    (X : Nat) (s : Std.Usize) (hs : s.val ≤ 4) (hx : val x = X^(2^s.val) * R N % val p) :
    mont.pow_loop1_loop0 p inv one r2 pm2 sg x s ⦃ r => val r = X^(2^4) * R N % val p ⦄ := by
  unfold mont.pow_loop1_loop0
  apply loop.spec_decr_nat (fun (y : Array Std.U64 N × Std.Usize) => 4 - y.2.val)
    (fun y => y.2.val ≤ 4 ∧ val y.1 = X^(2^y.2.val) * R N % val p)
  · rintro ⟨x, s⟩ ⟨hs, hx⟩
    simp only at hs hx ⊢
    unfold mont.pow_loop1_loop0.body
    rw [window_bits_eq]
    split
    · step with square_repr ⟨p, inv, one, r2, pm2, sg⟩ hv x _ hx as ⟨y, hy⟩
      step as ⟨s1, hs1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hy, hs1, pow_succ, pow_mul, sq]
    · have : s.val = 4 := by scalar_tac
      rw [WP.spec_ok, ← this]
      exact hx
  · exact ⟨hs, hx⟩

/-- Limb `k` of a value is its `k`-th base-`2^64` digit. -/
theorem limbSum_limb (l : List Std.U64) (k n : Nat) (hk : k < n) :
    limbSum l n / 2^(64*k) % 2^64 = (l.getD k 0#u64).val := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [limbSum_succ]
    rcases Nat.lt_or_ge k n with h | h
    · obtain ⟨c, hc⟩ : ∃ c, 2^(64*n) = 2^(64*k) * (2^64 * c) :=
        ⟨2^(64*(n-k-1)), by rw [← pow_add, ← pow_add]; congr 1; omega⟩
      rw [hc, show (l.getD n 0#u64).val * (2^(64*k) * (2^64 * c))
          = 2^(64*k) * (2^64 * ((l.getD n 0#u64).val * c)) by ring,
        Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
      exact ih h
    · have hkn : k = n := by omega
      subst hkn
      rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (limbSum_lt _ _), zero_add,
        Nat.mod_eq_of_lt (u64_lt _)]

theorem window_digit (E w q r : Nat) (hw : w = 16 * q + r) (hr : r < 16) :
    (E / 2^(64*q) % 2^64) / 2^(4*r) % 16 = E / 2^(4*w) % 16 := by
  rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _
      (by rw [show 2^64 = 2^(4*r) * 16 * 2^(60 - 4*r) by
            rw [show (16:Nat) = 2^4 from rfl, ← pow_add, ← pow_add]; congr 1; omega]
          exact Dvd.intro _ rfl),
    Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, ← pow_add]
  congr 3; omega

theorem pow_loop1_spec {N : Std.Usize} (i : Std.Usize) (hi : i = 16#usize)
    (exponent p : Array Std.U64 N) (inv : Std.U64) (one r2 pm2 : Array Std.U64 N)
    (sg : safegcd.SignedModulus 5#usize)
    (hv : Valid ⟨p, inv, one, r2, pm2, sg⟩) (A : Nat) (table : Array (Array Std.U64 N) 16#usize)
    (ht : ∀ k < 16, val (table.val.getD k one) = A^k * R N % val p)
    (acc : Array Std.U64 N) (window : Std.Usize) (hw : window.val ≤ 16 * N.val)
    (hacc : val acc = A^(val exponent / 2^(4*window.val)) * R N % val p) :
    mont.pow_loop1 i exponent p inv one r2 pm2 sg table acc window ⦃ r =>
      val r = A^(val exponent) * R N % val p ⦄ := by
  subst hi
  have hN128 := hv.hN128
  unfold mont.pow_loop1
  apply loop.spec_decr_nat (fun (y : Array Std.U64 N × Std.Usize) => y.2.val)
    (fun y => y.2.val ≤ 16 * N.val ∧
      val y.1 = A^(val exponent / 2^(4*y.2.val)) * R N % val p)
  · rintro ⟨acc, window⟩ ⟨hw, hacc⟩
    simp only at hw hacc ⊢
    unfold mont.pow_loop1.body
    split
    · step as ⟨w1, hw1⟩
      step with pow_squarings_spec p inv one r2 pm2 sg hv acc _ 0#usize (by simp)
        (by
          rw [show (0#usize).val = 0 by simp, pow_zero, pow_one]; exact hacc) as ⟨sq, hsq⟩
      step as ⟨i2, hi2⟩
      rw [window_bits_eq]
      step as ⟨shift, hshift⟩
      step as ⟨i3, hi3⟩
      have hi3N : i3.val < N.val := by
        rw [hi3]; omega
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      step as ⟨i6, hi6⟩
      step as ⟨digit, hdigit⟩
      have hd : digit.val = val exponent / 2^(4*w1.val) % 16 := by
        have h4 : i4.val = val exponent / 2^(64*i3.val) % 2^64 := by
          rw [hi4, getElem_eq_getD _ _ (by simp; omega)]
          exact (limbSum_limb _ _ _ hi3N).symm
        rw [hdigit, UScalar.cast_val_eq, hi6, UScalar.val_and,
          show (15#u64).val = 2^4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, hi5, hshift,
          Nat.shiftRight_eq_div_pow, h4]
        have hlt : (val exponent / 2^(64*i3.val) % 2^64) / 2^(4*i2.val) % 2^4 < 16 :=
          Nat.mod_lt _ (by norm_num)
        rw [Nat.mod_eq_of_lt (by cases System.Platform.numBits_eq <;> simp [*] <;> omega)]
        exact window_digit _ _ _ _ (by rw [hi2, hi3]; omega) (by rw [hi2]; omega)
      have hdlt : digit.val < 16 := by rw [hd]; exact Nat.mod_lt _ (by norm_num)
      step as ⟨entry, hentry⟩
      have hentry' : val entry = A^digit.val * R N % val p := by
        rw [hentry, getElem_eq_getD' _ _ one (by simp; omega)]
        exact ht _ hdlt
      step with mul_repr ⟨p, inv, one, r2, pm2, sg⟩ hv sq entry _ _ hsq hentry' as ⟨acc3, hacc3⟩
      have hsplit : 2^(4*window.val) = 2^(4*w1.val) * 16 := by
        rw [show (16:Nat) = 2^4 from rfl, ← pow_add]; congr 1; omega
      have hexp : val exponent / 2^(4*window.val) * 2^4 + val exponent / 2^(4*w1.val) % 16
          = val exponent / 2^(4*w1.val) := by
        rw [hsplit, ← Nat.div_div_eq_div_mul]
        have := Nat.div_add_mod (val exponent / 2^(4*w1.val)) 16
        omega
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hacc3, hd, ← pow_mul, ← pow_add, hexp]
    · have : window.val = 0 := by scalar_tac
      rw [WP.spec_ok]
      rw [this] at hacc
      simpa using hacc
  · exact ⟨hw, hacc⟩

/-- `pow`: the Montgomery form of `A^e` from that of `A`, for the exponent's value `e`. -/
@[step] theorem pow_spec {N : Std.Usize} (base exponent : Array Std.U64 N)
    (m : modulus.Modulus N) (hv : Valid m) (A : Nat) (hA : val base = A * R N % val m.p) :
    mont.pow base exponent m ⦃ r => val r = A^(val exponent) * R N % val m.p ⦄ := by
  have hN128 := hv.hN128
  unfold mont.pow
  step with pow_loop0_spec base m.p m.inv m.one m.r2 m.p_minus_2 m.safegcd hv A hA
    (Array.repeat 16#usize m.one) 1#usize (by simp) (by simp) (by
      intro k hk
      have : k = 0 := by scalar_tac
      subst this
      simp [List.getD_eq_getElem?_getD, hv.hone]) as ⟨table, ht⟩
  step with windows_per_limb_spec as ⟨wpl, hwpl⟩
  have hwpl' : wpl = 16#usize := UScalar.eq_of_val_eq (by rw [hwpl]; simp)
  subst hwpl'
  step as ⟨w, hw⟩
  apply pow_loop1_spec 16#usize rfl exponent m.p m.inv m.one m.r2 m.p_minus_2 m.safegcd hv A table ht
    m.one w (by scalar_tac)
  rw [hw, hv.hone]
  have hE := val_lt exponent
  have : val exponent / 2^(4 * (N.val * 16)) = 0 := by
    apply Nat.div_eq_of_lt
    rwa [show 4 * (N.val * 16) = 64 * N.val by ring]
  rw [this, pow_zero, one_mul]

end ecc_field
