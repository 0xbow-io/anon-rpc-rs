/-
The encodings of `src/field/radix51.rs` and `src/field.rs`, proven on the extracted code:
`from_bytes` reads the low 255 bits of 32 little-endian octets (RFC 7748 §5), `to_bytes` writes
the canonical value in `[0, p)`, and `words`, `bits` and `from_words` move the canonical value
to four 64-bit words and back.
-/
import Ecc25519.Proofs.Radix51

open Aeneas Aeneas.Std Result

namespace ecc_25519

open Ecc25519

/-! ## Little-endian digits -/

/-- The little-endian fold `leNat` is built from. -/
abbrev leStep (x : Std.U8) (acc : Nat) : Nat := x.val + 256 * acc

theorem u8_lt (x : Std.U8) : x.val < 256 := by scalar_tac

theorem foldr_lt (l : List Std.U8) : l.foldr leStep 0 < 256 ^ l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons, List.length_cons, pow_succ, leStep]
    have := u8_lt x
    omega

theorem foldr_byte (l : List Std.U8) (k : Nat) :
    l.foldr leStep 0 / 256 ^ k % 256 = (l.getD k 0#u8).val := by
  induction l generalizing k with
  | nil => simp
  | cons x xs ih =>
    have := u8_lt x
    cases k with
    | zero => simp only [List.foldr_cons, pow_zero, Nat.div_one, List.getD_cons_zero, leStep]; omega
    | succ k =>
      simp only [List.foldr_cons, List.getD_cons_succ, ← ih k, pow_succ', leStep]
      rw [← Nat.div_div_eq_div_mul]
      congr 2
      omega

theorem foldr_of_digits (l : List Std.U8) (N : Nat)
    (h : ∀ k < l.length, (l.getD k 0#u8).val = N / 256 ^ k % 256) :
    l.foldr leStep 0 = N % 256 ^ l.length := by
  induction l generalizing N with
  | nil => simp [Nat.mod_one]
  | cons x xs ih =>
    have h0 := h 0 (by simp)
    have ht := ih (N / 256) (fun k hk => by
      have := h (k + 1) (by simp; omega)
      simpa [pow_succ', ← Nat.div_div_eq_div_mul] using this)
    simp only [List.getD_cons_zero, pow_zero, Nat.div_one] at h0
    simp only [List.foldr_cons, List.length_cons, ht, pow_succ', Nat.mod_mul, leStep, h0]

theorem leNat_eq_foldr {n : Std.Usize} (b : Array Std.U8 n) : leNat b = b.val.foldr leStep 0 := rfl

theorem leNat_lt32 (b : Array Std.U8 32#usize) : leNat b < 2^256 := by
  have := foldr_lt b.val
  rw [show b.val.length = 32 from b.property] at this
  rw [leNat_eq_foldr]; simpa using this

theorem leNat_byte {n : Std.Usize} (b : Array Std.U8 n) (k : Nat) :
    leNat b / 2 ^ (8 * k) % 256 = (b.val.getD k 0#u8).val := by
  rw [leNat_eq_foldr, ← foldr_byte, pow_mul]; norm_num

theorem leNat_of_bytes {n : Std.Usize} (b : Array Std.U8 n) (N : Nat) (hN : N < 2 ^ (8 * n.val))
    (h : ∀ k < n.val, (b.val.getD k 0#u8).val = N / 2 ^ (8 * k) % 256) : leNat b = N := by
  rw [leNat_eq_foldr, foldr_of_digits b.val N (fun k hk => by
    rw [h k (by simpa using hk), pow_mul]; norm_num)]
  rw [show b.val.length = n.val from b.property, Nat.mod_eq_of_lt (by rw [pow_mul] at hN; simpa using hN)]

/-! ## Disjoint bits -/

theorem or_disjoint (v x k : Nat) (hv : v < 2 ^ k) : v ||| x * 2 ^ k = v + x * 2 ^ k := by
  rw [Nat.lor_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hv, Nat.shiftLeft_eq]
  ring

theorem window_step (L a i b : Nat) (hb : L / 2 ^ (8 * (a + i)) % 256 = b) :
    L / 2 ^ (8 * a) % 2 ^ (8 * (i + 1)) = L / 2 ^ (8 * a) % 2 ^ (8 * i) + b * 2 ^ (8 * i) := by
  rw [show 8 * (i + 1) = 8 * i + 8 by ring, pow_add, Nat.mod_mul, Nat.div_div_eq_div_mul, ← pow_add,
    show 8 * a + 8 * i = 8 * (a + i) by ring, show (2:Nat) ^ 8 = 256 by norm_num, hb]
  ring

theorem byte_shift_lt (b i : Nat) (hb : b < 256) (hi : i < 8) : b * 2 ^ (8 * i) < 2 ^ 64 := by
  have h1 : 2 ^ (8 * i) ≤ 2 ^ 56 := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc b * 2 ^ (8 * i) < 256 * 2 ^ 56 := Nat.mul_lt_mul_of_lt_of_le hb h1 (by norm_num)
    _ = 2 ^ 64 := by norm_num

theorem getD_index {α : Type} {n : Std.Usize} (b : Array α n) (k : Nat) (d : α) (hk : k < n.val) :
    b.val[k]'(by rw [b.property]; exact hk) = b.val.getD k d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < b.val.length by
    rw [b.property]; exact hk)]

/-! ## `from_bytes` -/

theorem load8_loop_spec (bytes : Array Std.U8 32#usize) (at' : Std.Usize) (hat : at'.val ≤ 24)
    (value : Std.U64) (i : Std.Usize) (hi : i.val ≤ 8)
    (hv : value.val = leNat bytes / 2 ^ (8 * at'.val) % 2 ^ (8 * i.val)) :
    field.radix51.load8_loop bytes at' value i ⦃ v =>
      v.val = leNat bytes / 2 ^ (8 * at'.val) % 2 ^ 64 ⦄ := by
  unfold field.radix51.load8_loop
  apply loop.spec_decr_nat (fun (x : Std.U64 × Std.Usize) => 8 - x.2.val)
    (fun x => x.2.val ≤ 8 ∧ x.1.val = leNat bytes / 2 ^ (8 * at'.val) % 2 ^ (8 * x.2.val))
  · rintro ⟨value, i⟩ ⟨hi, hv⟩
    simp only at hi hv ⊢
    unfold field.radix51.load8_loop.body
    split
    · have hi8 : i.val < 8 := by scalar_tac
      step*
      have hidx : i1.val < bytes.val.length := by rw [bytes.property]; scalar_tac
      have e2 : i2 = bytes.val.getD (at'.val + i.val) 0#u8 := by
        rw [i2_post, ← i1_post, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
        rfl
      have hbyte : leNat bytes / 2 ^ (8 * (at'.val + i.val)) % 256 = i2.val := by
        rw [leNat_byte, e2]
      have hb := u8_lt i2
      have h3 : i3.val = i2.val := by rw [i3_post]; simp
      have h5 : i5.val = i2.val * 2 ^ (8 * i.val) := by
        rw [i5_post, h3, i4_post, Nat.shiftLeft_eq, u64_size_eq]
        exact Nat.mod_eq_of_lt (byte_shift_lt _ _ hb hi8)
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [value1_post, UScalar.val_or, h5, hv, or_disjoint _ _ _ (Nat.mod_lt _ (by positivity)),
        i6_post, window_step _ _ _ _ hbyte]
    · simp only [WP.spec_ok]
      have : i.val = 8 := by scalar_tac
      rw [hv, this]
  · exact ⟨hi, hv⟩

@[step] theorem load8_spec (bytes : Array Std.U8 32#usize) (at' : Std.Usize) (hat : at'.val ≤ 24) :
    field.radix51.load8 bytes at' ⦃ v => v.val = leNat bytes / 2 ^ (8 * at'.val) % 2 ^ 64 ⦄ := by
  unfold field.radix51.load8
  exact load8_loop_spec bytes at' hat _ _ (by simp) (by simp [Nat.mod_one])

theorem window51 (x s : Nat) (hs : s + 51 ≤ 64) : x % 2 ^ 64 / 2 ^ s % 2 ^ 51 = x / 2 ^ s % 2 ^ 51 := by
  rw [show (2:Nat) ^ 64 = 2 ^ s * 2 ^ (64 - s) by rw [← pow_add]; congr 1; omega,
    Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))

theorem digits51 (V : Nat) : V % 2 ^ 51 + 2 ^ 51 * (V / 2 ^ 51 % 2 ^ 51) +
    2 ^ 102 * (V / 2 ^ 102 % 2 ^ 51) + 2 ^ 153 * (V / 2 ^ 153 % 2 ^ 51) +
    2 ^ 204 * (V / 2 ^ 204 % 2 ^ 51) = V % 2 ^ 255 := by
  have m : ∀ a : Nat, V % 2 ^ (a + 51) = V % 2 ^ a + 2 ^ a * (V / 2 ^ a % 2 ^ 51) := fun a => by
    rw [pow_add, Nat.mod_mul]
  have e1 := m 51; have e2 := m 102; have e3 := m 153; have e4 := m 204
  norm_num at e1 e2 e3 e4
  omega

theorem shr_val (x : Std.U64) (k : Nat) (y : Std.U64) (hy : y.val = x.val >>> k) :
    y.val = x.val / 2 ^ k := by rw [hy, Nat.shiftRight_eq_div_pow]

/-- `from_bytes`: the value of the octets below `2^255`, in limbs below `2^51`. -/
theorem fe_from_bytes_spec (b : Array Std.U8 32#usize) :
    field.radix51.FieldElement.from_bytes b ⦃ a =>
      Bounded (2 ^ 51) a ∧ Repr a ((leNat b % 2 ^ 255 : Nat) : F) ⦄ := by
  unfold field.radix51.FieldElement.from_bytes
  step*
  subst i1_post
  simp only [UScalar.val_and, mask51_val] at *
  simp only [Nat.shiftRight_eq_div_pow, land_mask51, Nat.reduceMul, Nat.reducePow, Nat.reduceSub, Nat.div_one] at *
  refine ⟨?_, ?_⟩
  · rw [bounded_make5]; omega
  · unfold Ecc25519.Repr
    rw [val51_make5]
    congr 1
    omega

/-! ## `to_bytes` -/

/-- The value of four little-endian 64-bit words. -/
def val64 (w : Array Std.U64 4#usize) : Nat :=
  (w.val.getD 0 0#u64).val + 2 ^ 64 * (w.val.getD 1 0#u64).val +
    2 ^ 128 * (w.val.getD 2 0#u64).val + 2 ^ 192 * (w.val.getD 3 0#u64).val

theorem val64_make4 (w0 w1 w2 w3 : Std.U64) :
    val64 (Array.make 4#usize [w0, w1, w2, w3]) =
      w0.val + 2 ^ 64 * w1.val + 2 ^ 128 * w2.val + 2 ^ 192 * w3.val := rfl

@[step] theorem octet_spec (w : Std.U64) (k : Std.Usize) (hk : k.val < 8) :
    field.radix51.octet w k ⦃ b => b.val = w.val / 2 ^ (8 * k.val) % 256 ⦄ := by
  unfold field.radix51.octet
  step*

theorem byte_of_words (w0 w1 w2 w3 : Std.U64) (k : Nat) (hk : k < 32) :
    ([w0, w1, w2, w3].getD (k / 8) 0#u64).val / 2 ^ (8 * (k % 8)) % 256 =
      (w0.val + 2 ^ 64 * w1.val + 2 ^ 128 * w2.val + 2 ^ 192 * w3.val) / 2 ^ (8 * k) % 256 := by
  have := u64_lt w0; have := u64_lt w1; have := u64_lt w2; have := u64_lt w3
  interval_cases k <;> simp <;> omega

theorem to_bytes_loop_spec (w : Array Std.U64 4#usize) (out : Array Std.U8 32#usize)
    (i : Std.Usize) (hi : i.val ≤ 32)
    (hinv : ∀ k < i.val, (out.val.getD k 0#u8).val = val64 w / 2 ^ (8 * k) % 256) :
    field.radix51.FieldElement.to_bytes_loop w out i ⦃ o =>
      ∀ k < 32, (o.val.getD k 0#u8).val = val64 w / 2 ^ (8 * k) % 256 ⦄ := by
  unfold field.radix51.FieldElement.to_bytes_loop
  apply loop.spec_decr_nat (fun (x : Array Std.U8 32#usize × Std.Usize) => 32 - x.2.val)
    (fun x => x.2.val ≤ 32 ∧
      ∀ k < x.2.val, (x.1.val.getD k 0#u8).val = val64 w / 2 ^ (8 * k) % 256)
  · rintro ⟨out, i⟩ ⟨hi, hinv⟩
    simp only at hi hinv ⊢
    unfold field.radix51.FieldElement.to_bytes_loop.body
    rw [show field.FIELD_BYTES = 32#usize by unfold field.FIELD_BYTES; rfl]
    split
    · have hi32 : i.val < 32 := by scalar_tac
      step*
      obtain ⟨w0, w1, w2, w3, rfl⟩ : ∃ w0 w1 w2 w3, w = Array.make 4#usize [w0, w1, w2, w3] := by
        have hl : w.val.length = 4 := w.property
        rcases hv : w.val with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, l⟩⟩⟩⟩⟩ <;> simp_all
        exact ⟨w0, w1, w2, w3, Aeneas.Std.Array.ext _ _ (by simp [hv])⟩
      have hlen : i.val < out.val.length := by rw [out.property]; exact hi32
      refine ⟨by scalar_tac, fun k hk => ?_, by scalar_tac⟩
      rw [a_post, Array.set_val_eq, getD_set _ _ _ _ _ hlen]
      by_cases hki : k = i.val
      · subst hki
        simp only [ite_true]
        have e2 : i2 = [w0, w1, w2, w3].getD i1.val 0#u64 := by
          have h4 : i1.val < [w0, w1, w2, w3].length := by simp; scalar_tac
          rw [i2_post, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h4]; rfl
        rw [i4_post, e2, i3_post, i1_post, val64_make4, ← byte_of_words _ _ _ _ _ hi32]
      · simp only [hki, ite_false]
        exact hinv k (by scalar_tac)
    · simp only [WP.spec_ok]
      have : i.val = 32 := by scalar_tac
      rw [this] at hinv
      exact hinv
  · exact ⟨hi, hinv⟩

section
variable {α : Type} (x0 x1 x2 x3 x4 v : α)
@[simp] theorem update_make5_0 : Array.update (Array.make 5#usize [x0, x1, x2, x3, x4]) 0#usize v =
    ok (Array.make 5#usize [v, x1, x2, x3, x4]) := rfl
@[simp] theorem update_make5_1 : Array.update (Array.make 5#usize [x0, x1, x2, x3, x4]) 1#usize v =
    ok (Array.make 5#usize [x0, v, x2, x3, x4]) := rfl
@[simp] theorem update_make5_2 : Array.update (Array.make 5#usize [x0, x1, x2, x3, x4]) 2#usize v =
    ok (Array.make 5#usize [x0, x1, v, x3, x4]) := rfl
@[simp] theorem update_make5_3 : Array.update (Array.make 5#usize [x0, x1, x2, x3, x4]) 3#usize v =
    ok (Array.make 5#usize [x0, x1, x2, v, x4]) := rfl
@[simp] theorem update_make5_4 : Array.update (Array.make 5#usize [x0, x1, x2, x3, x4]) 4#usize v =
    ok (Array.make 5#usize [x0, x1, x2, x3, v]) := rfl
end

theorem or_shl (v x : Nat) (k : Nat) (hk : k ≤ 64) (hv : v < 2 ^ k) :
    v ||| (x <<< k) % 2 ^ 64 = v + x % 2 ^ (64 - k) * 2 ^ k := by
  rw [Nat.shiftLeft_eq, show (2:Nat) ^ 64 = 2 ^ (64 - k) * 2 ^ k by rw [← pow_add]; congr 1; omega,
    Nat.mul_mod_mul_right]
  exact or_disjoint _ _ _ hv


theorem carry_top (l0 l1 l2 l3 l4 q q1 q2 q3 q4 : Nat) (hq : q = (l0 + 19) / 2 ^ 51)
    (hq1 : q1 = (l1 + q) / 2 ^ 51) (hq2 : q2 = (l2 + q1) / 2 ^ 51) (hq3 : q3 = (l3 + q2) / 2 ^ 51)
    (hq4 : q4 = (l4 + q3) / 2 ^ 51) :
    q4 = (l0 + 2 ^ 51 * l1 + 2 ^ 102 * l2 + 2 ^ 153 * l3 + 2 ^ 204 * l4 + 19) / 2 ^ 255 := by
  have e : ∀ (A B k : Nat), (B + A / 2 ^ k) / 2 ^ 51 = (A + 2 ^ k * B) / 2 ^ (k + 51) := by
    intro A B k
    rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left A B (by positivity), add_comm]
  subst hq4 hq3 hq2 hq1 hq
  rw [e _ l1 51, e _ l2 (51 + 51), e _ l3 (51 + 51 + 51), e _ l4 (51 + 51 + 51 + 51)]
  ring_nf

theorem carry_low (s l1 l2 l3 l4 c1 c2 c3 c4 r1 r2 r3 r4 : Nat)
    (h1 : c1 = s / 2 ^ 51) (e1 : r1 = l1 + c1) (h2 : c2 = r1 / 2 ^ 51) (e2 : r2 = l2 + c2)
    (h3 : c3 = r2 / 2 ^ 51) (e3 : r3 = l3 + c3) (h4 : c4 = r3 / 2 ^ 51) (e4 : r4 = l4 + c4) :
    s % 2 ^ 51 + 2 ^ 51 * (r1 % 2 ^ 51) + 2 ^ 102 * (r2 % 2 ^ 51) + 2 ^ 153 * (r3 % 2 ^ 51) +
      2 ^ 204 * (r4 % 2 ^ 51) =
      (s + 2 ^ 51 * l1 + 2 ^ 102 * l2 + 2 ^ 153 * l3 + 2 ^ 204 * l4) % 2 ^ 255 := by
  have d0 := Nat.mod_add_div s (2 ^ 51); have d1 := Nat.mod_add_div r1 (2 ^ 51)
  have d2 := Nat.mod_add_div r2 (2 ^ 51); have d3 := Nat.mod_add_div r3 (2 ^ 51)
  have d4 := Nat.mod_add_div r4 (2 ^ 51)
  have m0 := Nat.mod_lt s (show 0 < 2 ^ 51 by positivity)
  have m1 := Nat.mod_lt r1 (show 0 < 2 ^ 51 by positivity)
  have m2 := Nat.mod_lt r2 (show 0 < 2 ^ 51 by positivity)
  have m3 := Nat.mod_lt r3 (show 0 < 2 ^ 51 by positivity)
  have m4 := Nat.mod_lt r4 (show 0 < 2 ^ 51 by positivity)
  subst h1 h2 h3 h4
  have hsum : s + 2 ^ 51 * l1 + 2 ^ 102 * l2 + 2 ^ 153 * l3 + 2 ^ 204 * l4 =
      (s % 2 ^ 51 + 2 ^ 51 * (r1 % 2 ^ 51) + 2 ^ 102 * (r2 % 2 ^ 51) + 2 ^ 153 * (r3 % 2 ^ 51) +
        2 ^ 204 * (r4 % 2 ^ 51)) + 2 ^ 255 * (r4 / 2 ^ 51) := by
    linarith
  rw [hsum, Nat.add_mul_mod_self_left]
  symm; apply Nat.mod_eq_of_lt
  calc _ ≤ (2 ^ 51 - 1) + 2 ^ 51 * (2 ^ 51 - 1) + 2 ^ 102 * (2 ^ 51 - 1) + 2 ^ 153 * (2 ^ 51 - 1) +
        2 ^ 204 * (2 ^ 51 - 1) := by gcongr <;> omega
    _ < 2 ^ 255 := by norm_num

/-- `to_bytes`'s conditional subtraction: with `V < 2p`, `R = V − p q` and `R < p`. -/
theorem canon (V q R : Nat) (hV : V < 2 * p) (hq : q = (V + 19) / 2 ^ 255)
    (hR : R = (V + 19 * q) % 2 ^ 255) : V = R + p * q ∧ R < p := by
  have hp : p = 2 ^ 255 - 19 := rfl
  rw [hp] at hV ⊢
  rcases Nat.lt_or_ge (V + 19) (2 ^ 255) with h | h
  · have : q = 0 := by rw [hq]; exact Nat.div_eq_of_lt h
    subst this; rw [hR, Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]; omega
  · have : q = 1 := by rw [hq]; apply Nat.div_eq_of_lt_le <;> omega
    subst this
    have : (V + 19 * 1) % 2 ^ 255 = V + 19 - 2 ^ 255 := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hR, this]; omega

/-- `to_bytes`: the canonical value, as 32 little-endian octets. -/
theorem fe_to_bytes_spec {a : field.FieldElement} {x : F} (h : Elem a x) :
    field.radix51.FieldElement.to_bytes a ⦃ b => leNat b = x.val ⦄ := by
  obtain ⟨hc, hr⟩ := h
  obtain ⟨a0, a1, a2, a3, a4, rfl⟩ := arr5_cases a
  obtain ⟨ha0, ha1, ha2, ha3, ha4⟩ := carried_make5 hc
  unfold field.radix51.FieldElement.to_bytes
  step with weak_reduce_spec _ as ⟨l, hl0, hl1, hl2, hl3, hl4⟩
  obtain ⟨l0, l1, l2, l3, l4, rfl⟩ := arr5_cases l
  simp only [limb_make5_0, limb_make5_1, limb_make5_2, limb_make5_3, limb_make5_4] at hl0 hl1 hl2 hl3 hl4
  have b0 : l0.val < 2 ^ 51 + 19 := by omega
  have b1 : l1.val < 2 ^ 51 + 1 := by omega
  have b2 : l2.val < 2 ^ 51 + 1 := by omega
  have b3 : l3.val < 2 ^ 51 + 1 := by omega
  have b4 : l4.val < 2 ^ 51 + 1 := by omega
  simp only [index_make5_0, index_make5_1, index_make5_2, index_make5_3, index_make5_4,
    update_make5_0, update_make5_1, update_make5_2, update_make5_3, update_make5_4, bind_ok]
  step*
  subst i17_post
  simp only [UScalar.val_and, UScalar.val_or, Nat.shiftRight_eq_div_pow, u64_size_eq,
    show (2251799813685247#u64).val = 2251799813685247 from rfl, land_mask51] at *
  have h18 : i18.val < 2 ^ 51 := by rw [i18_post]; exact Nat.mod_lt _ (by positivity)
  have h43 : i43.val < 2 ^ 38 := by
    have := Nat.mod_lt i15.val (show 0 < 2 ^ 51 by positivity)
    rw [i43_post, i24_post]; clear * - this; omega
  have h47 : i47.val < 2 ^ 25 := by
    have := Nat.mod_lt i22.val (show 0 < 2 ^ 51 by positivity)
    rw [i47_post, i30_post]; clear * - this; omega
  have h51 : i51.val < 2 ^ 12 := by
    have := Nat.mod_lt i28.val (show 0 < 2 ^ 51 by positivity)
    rw [i51_post, i36_post]; clear * - this; omega
  have w0 : i42.val = i18.val + i24.val % 2 ^ 13 * 2 ^ 51 := by
    rw [i42_post, i41_post, or_shl _ _ 51 (by norm_num) h18]
  have w1 : i46.val = i43.val + i30.val % 2 ^ 26 * 2 ^ 38 := by
    rw [i46_post, i45_post, or_shl _ _ 38 (by norm_num) h43]
  have w2 : i50.val = i47.val + i36.val % 2 ^ 39 * 2 ^ 25 := by
    rw [i50_post, i49_post, or_shl _ _ 25 (by norm_num) h47]
  have w3 : i54.val = i51.val + i38.val % 2 ^ 52 * 2 ^ 12 := by
    rw [i54_post, i53_post, or_shl _ _ 12 (by norm_num) h51]
  have hfold : (val51 (Array.make 5#usize [a0, a1, a2, a3, a4]) : F) =
      val51 (Array.make 5#usize [l0, l1, l2, l3, l4]) :=
    (cast_fold _ _ (a4.val / 2 ^ 51) (by
      have d0 := Nat.mod_add_div a0.val (2 ^ 51); have d1 := Nat.mod_add_div a1.val (2 ^ 51)
      have d2 := Nat.mod_add_div a2.val (2 ^ 51); have d3 := Nat.mod_add_div a3.val (2 ^ 51)
      have d4 := Nat.mod_add_div a4.val (2 ^ 51)
      rw [val51_make5, val51_make5, hl0, hl1, hl2, hl3, hl4]
      linarith)).symm
  have hq4 := carry_top l0.val l1.val l2.val l3.val l4.val q.val q1.val q2.val q3.val q4.val
    (by rw [q_post, i1_post]) (by rw [q1_post, i3_post]) (by rw [q2_post, i5_post])
    (by rw [q3_post, i7_post]) (by rw [q4_post, i9_post])
  have hR := carry_low i11.val l1.val l2.val l3.val l4.val i13.val i20.val i26.val i32.val
    i15.val i22.val i28.val i34.val i13_post i15_post i20_post i22_post i26_post i28_post i32_post
    i34_post
  rw [← i18_post, ← i24_post, ← i30_post, ← i36_post, ← i38_post, i11_post, i10_post] at hR
  have hV : val51 (Array.make 5#usize [l0, l1, l2, l3, l4]) < 2 * p := by
    rw [val51_make5]; unfold p; clear * - b0 b1 b2 b3 b4; omega
  have key := canon _ q4.val
    (i18.val + 2 ^ 51 * i24.val + 2 ^ 102 * i30.val + 2 ^ 153 * i36.val + 2 ^ 204 * i38.val) hV
    (by rw [val51_make5]; exact hq4) (by rw [hR, val51_make5]; congr 1; ring)
  have hwords : i42.val + 2 ^ 64 * i46.val + 2 ^ 128 * i50.val + 2 ^ 192 * i54.val =
      i18.val + 2 ^ 51 * i24.val + 2 ^ 102 * i30.val + 2 ^ 153 * i36.val + 2 ^ 204 * i38.val := by
    have h24 : i24.val < 2 ^ 51 := by rw [i24_post]; exact Nat.mod_lt _ (by positivity)
    have h30 : i30.val < 2 ^ 51 := by rw [i30_post]; exact Nat.mod_lt _ (by positivity)
    have h36 : i36.val < 2 ^ 51 := by rw [i36_post]; exact Nat.mod_lt _ (by positivity)
    have h38 : i38.val < 2 ^ 51 := by rw [i38_post]; exact Nat.mod_lt _ (by positivity)
    rw [w0, w1, w2, w3, i43_post, i47_post, i51_post]
    clear * - h24 h30 h36 h38
    omega
  rw [← hwords] at key
  apply WP.spec_mono (to_bytes_loop_spec _ _ 0#usize (by simp) (by simp))
  intro o ho
  have hb : val64 (Array.make 4#usize [i42, i46, i50, i54] (by simp)) < 2 ^ (8 * (32#usize).val) := by
    rw [val64_make4]
    have t0 := u64_lt i42; have t1 := u64_lt i46; have t2 := u64_lt i50; have t3 := u64_lt i54
    clear * - t0 t1 t2 t3; simp only [show (32#usize).val = 32 from rfl]; omega
  unfold Ecc25519.Repr at hr
  rw [leNat_of_bytes o _ hb (fun k hk => ho k hk), val64_make4, ← hr, hfold, ZMod.val_natCast, key.1, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt key.2]

end ecc_25519
