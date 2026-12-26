/-
`src/integer.rs` against RFC 8017 section 4: leading zeros, the order on big-endian integers, and
the conversions between octet strings and 64-bit limbs.
-/
import RsaVerify.Proofs.Basic
import EccField.Proofs.Bytes

open Aeneas Aeneas.Std Result
open rsa_verify
open ecc_field (val limbSum)

namespace RsaVerify

theorem word_octets_eq : integer.WORD_OCTETS = 8#usize := by unfold integer.WORD_OCTETS; rfl

theorem getElem!_eq_zero_iff (x : Std.U8) : x = 0#u8 ↔ x.val = 0 := by
  constructor
  · intro h; simp [h]
  · intro h; apply UScalar.eq_of_val_eq; simp [h]

/-! ## Leading zeros -/

/-- A byte list without leading zeros. -/
def Trimmed (l : List Std.U8) : Prop := 0 < l.length → (l[0]!).val ≠ 0

/-- `strip_leading_zeros` drops exactly the leading zeros, so it keeps the integer. -/
theorem strip_leading_zeros_spec (bytes : Slice Std.U8) :
    integer.strip_leading_zeros bytes ⦃ r =>
      osn r.val = osn bytes.val ∧ Trimmed r.val ∧ r.length ≤ bytes.length ⦄ := by
  unfold integer.strip_leading_zeros integer.strip_leading_zeros_loop
  have hloop : loop (fun start => integer.strip_leading_zeros_loop.body bytes start) 0#usize
      ⦃ s => s.val ≤ bytes.length ∧ osn (bytes.val.drop s.val) = osn bytes.val ∧
        (s.val < bytes.length → (bytes.val[s.val]!).val ≠ 0) ⦄ := by
    apply loop.spec_decr_nat (fun (s : Std.Usize) => bytes.length - s.val)
      (fun s => s.val ≤ bytes.length ∧ osn (bytes.val.drop s.val) = osn bytes.val)
    · rintro s ⟨hs, ho⟩
      unfold integer.strip_leading_zeros_loop.body
      simp only
      split
      · rename_i hlt
        have hlt' : s.val < bytes.val.length := by scalar_tac
        step as ⟨x, hx⟩
        split
        · rename_i hz
          step as ⟨s1, hs1⟩
          refine ⟨by scalar_tac, ?_, by scalar_tac⟩
          have h0 : (bytes.val[s.val]).val = 0 := by rw [← hx, hz]; rfl
          rw [← ho, List.drop_eq_getElem_cons hlt', osn, hs1, h0, Nat.zero_mul, Nat.zero_add]
        · rename_i hz
          simp only [WP.spec_ok]
          refine ⟨hs, ho, fun _ => ?_⟩
          rw [getElem!_pos bytes.val _ hlt', ← hx]
          exact fun h => hz ((getElem!_eq_zero_iff x).mpr h)
      · rename_i hge
        simp only [WP.spec_ok]
        exact ⟨hs, ho, fun h => by scalar_tac⟩
    · exact ⟨by simp, by simp⟩
  step with hloop as ⟨s, hs, ho, hn⟩
  step as ⟨r, hr⟩
  have hl : r.length = bytes.length - s.val := by
    rw [Slice.length, hr, List.length_drop, Slice.length]
  refine ⟨by rw [hr, ho], fun hp => ?_, by omega⟩
  have hsl : s.val < bytes.length := by
    change 0 < r.length at hp
    omega
  have hsl' : s.val < bytes.val.length := hsl
  rw [hr, getElem!_pos _ _ (by rw [List.length_drop]; omega), List.getElem_drop]
  have := hn hsl
  rw [getElem!_pos (bytes.val) s.val hsl'] at this
  simpa using this

/-! ## Order -/

theorem osn_lt_of_length {a b : List Std.U8} (h : a.length < b.length) (hb : Trimmed b) :
    osn a < osn b := by
  have ha := osn_lt a
  cases b with
  | nil => simp at h
  | cons x t =>
    have hx : x.val ≠ 0 := by simpa using hb (by simp)
    have hle : 256 ^ a.length ≤ 256 ^ t.length :=
      Nat.pow_le_pow_right (by norm_num) (by simpa using Nat.le_of_lt_succ h)
    have : 256 ^ t.length ≤ x.val * 256 ^ t.length := Nat.le_mul_of_pos_left _ (by omega)
    rw [osn]
    omega

/-- After a common prefix, the first differing octet decides the order. -/
theorem osn_lt_of_prefix {a b : List Std.U8} (hl : a.length = b.length) (i : Nat)
    (hi : i < a.length) (hp : a.take i = b.take i) (hne : a[i]! ≠ b[i]!) :
    osn a < osn b ↔ (a[i]!).val < (b[i]!).val := by
  have hb : i < b.length := by omega
  have ea : osn a = osn (a.take i) * 256 ^ (a.length - i) +
      ((a[i]!).val * 256 ^ (a.length - i - 1) + osn (a.drop (i + 1))) := by
    conv_lhs => rw [← List.take_append_drop i a, osn_append, List.drop_eq_getElem_cons hi, osn]
    rw [getElem!_pos a _ hi, List.length_drop, List.length_cons, List.length_drop]
    have e1 : a.length - i = a.length - (i + 1) + 1 := by omega
    rw [e1, Nat.add_sub_cancel]
  have eb : osn b = osn (a.take i) * 256 ^ (a.length - i) +
      ((b[i]!).val * 256 ^ (a.length - i - 1) + osn (b.drop (i + 1))) := by
    conv_lhs => rw [← List.take_append_drop i b, osn_append, List.drop_eq_getElem_cons hb, osn]
    rw [getElem!_pos b _ hb, List.length_drop, List.length_cons, List.length_drop, hp, hl]
    have e1 : b.length - i = b.length - (i + 1) + 1 := by omega
    rw [e1, Nat.add_sub_cancel]
  have la := osn_lt (a.drop (i + 1))
  have lb := osn_lt (b.drop (i + 1))
  rw [List.length_drop, show a.length - (i + 1) = a.length - i - 1 by omega] at la
  rw [List.length_drop, show b.length - (i + 1) = a.length - i - 1 by omega] at lb
  have hv : (a[i]!).val ≠ (b[i]!).val := fun h => hne (UScalar.eq_of_val_eq h)
  rw [ea, eb]
  constructor
  · intro h
    by_contra hc
    have : (b[i]!).val + 1 ≤ (a[i]!).val := by omega
    have := Nat.mul_le_mul_right (256 ^ (a.length - i - 1)) this
    rw [Nat.add_mul] at this
    omega
  · intro h
    have := Nat.mul_le_mul_right (256 ^ (a.length - i - 1)) (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at this
    omega

theorem less_than_loop_spec (a b : Slice Std.U8) (hl : a.length = b.length) :
    integer.less_than_loop a b 0#usize ⦃ r => r = decide (osn a.val < osn b.val) ⦄ := by
  have hl' : a.val.length = b.val.length := hl
  unfold integer.less_than_loop
  apply loop.spec_decr_nat (fun (i : Std.Usize) => a.length - i.val)
    (fun i => i.val ≤ a.length ∧ a.val.take i.val = b.val.take i.val)
  · rintro i ⟨hi, hp⟩
    unfold integer.less_than_loop.body
    simp only
    split
    · rename_i hlt
      have ha : i.val < a.val.length := by scalar_tac
      have hb : i.val < b.val.length := by omega
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      have hx' : a.val[i.val]! = x := by rw [getElem!_pos a.val _ ha, hx]
      have hy' : b.val[i.val]! = y := by rw [getElem!_pos b.val _ hb, hy]
      split
      · rename_i hne
        have hne' : x ≠ y := by simpa using hne
        simp only [WP.spec_ok]
        have := osn_lt_of_prefix hl' i.val ha hp (by rw [hx', hy']; exact hne')
        rw [hx', hy'] at this
        rw [decide_eq_decide, this]
        exact UScalar.lt_equiv x y
      · rename_i heq
        have heq' : x = y := UScalar.eq_of_val_eq (by simpa using heq)
        step as ⟨i1, hi1⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hi1, List.take_add_one, List.take_add_one, hp, List.getElem?_eq_getElem ha,
          List.getElem?_eq_getElem hb, ← hx, ← hy, heq']
    · rename_i hge
      simp only [WP.spec_ok]
      have hi' : i.val = a.val.length := by scalar_tac
      rw [hi', List.take_length, hl', List.take_length] at hp
      simp [hp]
  · exact ⟨by simp, by simp⟩

/-- `less_than` is the order of the integers, for octets without leading zeros. -/
theorem less_than_spec (a b : Slice Std.U8) (ha : Trimmed a.val) (hb : Trimmed b.val) :
    integer.less_than a b ⦃ r => r = decide (osn a.val < osn b.val) ⦄ := by
  unfold integer.less_than
  simp only
  split
  · rename_i hne
    have hne' : a.val.length ≠ b.val.length := by
      intro h
      have : Slice.len a = Slice.len b := UScalar.eq_of_val_eq (by simpa using h)
      simp [this] at hne
    simp only [WP.spec_ok]
    rw [decide_eq_decide, UScalar.lt_equiv]
    simp only [Slice.len_val, Slice.length]
    constructor
    · exact fun h => osn_lt_of_length h hb
    · intro h
      by_contra hc
      have := osn_lt_of_length (show b.val.length < a.val.length by omega) ha
      omega
  · rename_i heq
    apply less_than_loop_spec
    simpa using heq

/-! ## OS2IP into limbs -/

theorem pow_split (i : Nat) : 2 ^ (64 * (i / 8)) * 2 ^ (8 * (i % 8)) = 256 ^ i := by
  rw [← pow_add, show 64 * (i / 8) + 8 * (i % 8) = 8 * i by omega, pow_mul]
  norm_num

/-- One octet more: the value of the low `i + 1` octets from the value of the low `i`. -/
theorem mod_pow_succ (n i : Nat) :
    n % 256 ^ (i + 1) = n % 256 ^ i + 256 ^ i * (n / 256 ^ i % 256) := by
  rw [pow_succ, Nat.mod_mul]

/-- Setting octet `i % 8` of limb `i / 8`, above a value of `i` octets. -/
theorem or_octet {M : Std.Usize} (out : Array Std.U64 M) (i : Nat) (hi : i < 8 * M.val)
    (hv : val out < 256 ^ i) (o : Nat) (ho : o < 256) (old nw : Std.U64)
    (hold : old = out.val.getD (i / 8) 0#u64)
    (hnw : nw.val = old.val ||| (o <<< (8 * (i % 8))) % 2 ^ 64) :
    ecc_field.limbSum (out.val.set (i / 8) nw) M.val = val out + 256 ^ i * o := by
  have hq : i / 8 < M.val := by omega
  have hset := ecc_field.limbSum_set_any out.val (i / 8) M.val nw hq (by simpa using hq)
  rw [← hold] at hset
  have hold' : old.val < 2 ^ (8 * (i % 8)) := by
    by_contra hc
    have h1 := Nat.mul_le_mul_right (2 ^ (64 * (i / 8))) (Nat.le_of_not_lt hc)
    rw [Nat.mul_comm (2 ^ (8 * (i % 8))), pow_split] at h1
    have h2 : old.val * 2 ^ (64 * (i / 8)) ≤ val out := by
      have := ecc_field.limbSum_limb out.val (i / 8) M.val hq
      rw [← hold, ecc_field.limbSum_eq_val] at this
      calc old.val * 2 ^ (64 * (i / 8))
          ≤ val out / 2 ^ (64 * (i / 8)) * 2 ^ (64 * (i / 8)) :=
            Nat.mul_le_mul_right _ (by rw [← this]; exact Nat.mod_le _ _)
        _ ≤ val out := Nat.div_mul_le_self _ _
    omega
  have hshift : o <<< (8 * (i % 8)) < 2 ^ 64 := by
    rw [Nat.shiftLeft_eq]
    calc o * 2 ^ (8 * (i % 8)) < 2 ^ 8 * 2 ^ (8 * (i % 8)) :=
          Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = 2 ^ (8 + 8 * (i % 8)) := by rw [← pow_add]
      _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hor : nw.val = old.val + 2 ^ (8 * (i % 8)) * o := by
    rw [hnw, Nat.mod_eq_of_lt hshift, Nat.shiftLeft_eq, Nat.mul_comm o, Nat.or_comm,
      ← Nat.two_pow_add_eq_or_of_lt hold', Nat.add_comm]
  have hp := pow_split i
  rw [hor, Nat.add_mul] at hset
  have : 2 ^ (8 * (i % 8)) * o * 2 ^ (64 * (i / 8)) = 256 ^ i * o := by rw [← hp]; ring
  rw [this] at hset
  change _ = limbSum out.val M.val + _
  omega

/-- `os2ip` is OS2IP into little-endian limbs. -/
theorem os2ip_spec {M : Std.Usize} (bytes : Slice Std.U8) (hM : 8 * M.val ≤ Usize.max)
    (hb : bytes.length ≤ 8 * M.val) :
    integer.os2ip M bytes ⦃ r => val r = osn bytes.val ⦄ := by
  unfold integer.os2ip
  rw [word_octets_eq]
  step as ⟨w, hw⟩
  step
  unfold integer.os2ip_loop
  apply loop.spec_decr_nat (fun (p : Array Std.U64 M × Std.Usize) => bytes.length - p.2.val)
    (fun p => p.2.val ≤ bytes.length ∧ val p.1 = osn bytes.val % 256 ^ p.2.val)
  · rintro ⟨out, i⟩ ⟨hi, hv⟩
    simp only at hi hv ⊢
    unfold integer.os2ip_loop.body
    simp only
    split
    · rename_i hlt
      have hlt' : i.val < bytes.val.length := by scalar_tac
      rw [word_octets_eq]
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      step as ⟨o, ho⟩
      step with ecc_field.from_u8_spec o as ⟨o64, ho64⟩
      step as ⟨i6, hi6⟩
      step as ⟨i7, hi7⟩
      step as ⟨sh, hsh, _⟩
      step as ⟨q, hq⟩
      step as ⟨old, hold⟩
      step as ⟨nw, hnw⟩
      step as ⟨out', hout'⟩
      step as ⟨i1, hi1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      have hd := osn_digit bytes.val i.val hlt'
      have hix : bytes.val[bytes.val.length - 1 - i.val]! = o := by
        rw [getElem!_pos bytes.val _ (by omega), ho]
        congr 1
        scalar_tac
      rw [hix] at hd
      have hout : val out' = limbSum (out.val.set (i.val / 8) nw) M.val := by
        rw [val, hout', Array.set_val_eq, hq]
      rw [hout, or_octet out i.val (by scalar_tac) (by rw [hv]; exact Nat.mod_lt _ (by positivity))
        o.val (u8_lt o) old nw ?_ ?_, hi1, mod_pow_succ, hd, hv]
      · rw [hold, ecc_field.getElem_eq_getD, hq]
      · rw [hnw, UScalar.val_or, hsh, ho64, hi7, hi6]
        simp [U64.size, U64.numBits]
    · rename_i hge
      simp only [WP.spec_ok]
      have : i.val = bytes.val.length := by scalar_tac
      rw [hv, this, Nat.mod_eq_of_lt (osn_lt _)]
  · refine ⟨by simp, ?_⟩
    simp [ecc_field.val_repeat_zero, Nat.mod_one]

/-! ## I2OSP from limbs -/

/-- Octets that are the low base-256 digits of `V` encode `V` modulo `256^len`. -/
theorem osn_of_digits (V : Nat) (l : List Std.U8)
    (h : ∀ j < l.length, (l[l.length - 1 - j]!).val = V / 256 ^ j % 256) :
    osn l = V % 256 ^ l.length := by
  induction l with
  | nil => simp [osn, Nat.mod_one]
  | cons a t ih =>
    have ha := h t.length (by simp)
    have ht := ih (fun j hj => by
      rw [← h j (by simp; omega)]
      rw [List.length_cons, show t.length + 1 - 1 - j = t.length - 1 - j + 1 by omega,
        List.getElem!_cons_succ])
    rw [List.length_cons, show t.length + 1 - 1 - t.length = 0 by omega] at ha
    rw [osn, ht, List.length_cons, mod_pow_succ, ← ha, List.getElem!_cons_zero]
    ring

theorem low_octet (x : Std.U64) :
    (((core.num.U64.to_le_bytes x).val)[0]!).val = x.val % 256 := by
  have h : ((core.num.U64.to_le_bytes x).val)[0]! = ⟨x.bv.setWidth 8⟩ := by
    simp [core.num.U64.to_le_bytes, BitVec.toLEBytes]
  rw [h]
  change (x.bv.setWidth 8).toNat = x.bv.toNat % 256
  rw [BitVec.toNat_setWidth]

/-- `octet value i` is base-256 digit `i` of the limbs' value. -/
theorem octet_spec {M : Std.Usize} (value : Array Std.U64 M) (i : Std.Usize)
    (hM : 8 * M.val ≤ Usize.max) :
    integer.octet value i ⦃ r => r.val = val value / 256 ^ i.val % 256 ⦄ := by
  unfold integer.octet
  rw [word_octets_eq]
  step as ⟨w, hw⟩
  split
  · rename_i hge
    have hge' : 8 * M.val ≤ i.val := by scalar_tac
    have hlt : val value < 256 ^ i.val := by
      refine lt_of_lt_of_le (ecc_field.val_lt value) ?_
      rw [show 64 * M.val = 8 * (8 * M.val) by ring, pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) hge'
    simp [Nat.div_eq_of_lt hlt]
  · rename_i hlt
    have hlt' : i.val < 8 * M.val := by scalar_tac
    step as ⟨q, hq⟩
    step as ⟨limb, hlimb⟩
    step as ⟨r, hr⟩
    step as ⟨s, hs⟩
    step as ⟨x, hx, _⟩
    simp only [lift, bind_ok]
    have h8 : (core.num.U64.to_le_bytes x).val.length = 8 := (core.num.U64.to_le_bytes x).property
    step as ⟨y, hy⟩
    have hy' : y = (core.num.U64.to_le_bytes x).val[0]! := by
      rw [hy, getElem!_pos _ _ (by omega)]
    rw [hy', low_octet, hx, hlimb, ecc_field.getElem_eq_getD,
      Nat.shiftRight_eq_div_pow, hs, hr, hq]
    have := ecc_field.limbSum_limb value.val (i.val / 8) M.val (by omega)
    rw [← this, ecc_field.limbSum_eq_val, ← pow_split i.val, ← Nat.div_div_eq_div_mul]
    generalize val value / 2 ^ (64 * (i.val / 8)) = X
    have hk : i.val % 8 < 8 := Nat.mod_lt _ (by norm_num)
    rw [show (2 : Nat) ^ 64 = 2 ^ (8 * (i.val % 8)) * (256 * 2 ^ (56 - 8 * (i.val % 8))) by
        rw [show (256 : Nat) = 2 ^ 8 by norm_num, ← pow_add, ← pow_add]; congr 1; omega,
      Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]

theorem i2osp_loop0_spec {M : Std.Usize} (value : Array Std.U64 M) (out : Slice Std.U8)
    (hM : 8 * M.val ≤ Usize.max) :
    integer.i2osp_loop0 value out (Slice.len out) 0#usize ⦃ r =>
      r.length = out.length ∧ osn r.val = val value % 256 ^ out.length ⦄ := by
  unfold integer.i2osp_loop0
  apply loop.spec_decr_nat (fun (p : Slice Std.U8 × Std.Usize) => out.length - p.2.val)
    (fun p => p.2.val ≤ out.length ∧ p.1.length = out.length ∧
      ∀ j < p.2.val, (p.1.val[out.length - 1 - j]!).val = val value / 256 ^ j % 256)
  · rintro ⟨o, i⟩ ⟨hi, hl, hd⟩
    simp only at hi hl hd ⊢
    unfold integer.i2osp_loop0.body
    split
    · rename_i hlt
      have hlt' : i.val < out.length := by scalar_tac
      step with octet_spec value i hM as ⟨x, hx⟩
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      step as ⟨s, hs⟩
      step as ⟨i1, hi1⟩
      have hb' : b.val = out.length - 1 - i.val := by scalar_tac
      have hol : o.val.length = out.length := hl
      refine ⟨by scalar_tac, by rw [hs]; simpa using hl, fun j hj => ?_, by scalar_tac⟩
      rw [hs, Slice.set_val_eq, hb']
      by_cases hji : j = i.val
      · rw [hji, Sha2Hmac.Mgf1P.get_set _ _ _ _ (by omega), ite_eq_left rfl, hx]
      · rw [Sha2Hmac.Mgf1P.get_set _ _ _ _ (by omega), ite_eq_right (by omega)]
        exact hd j (by omega)
    · rename_i hge
      have hge' : i.val = out.length := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨hl, ?_⟩
      have hol : o.val.length = out.length := hl
      rw [← hol]
      apply osn_of_digits
      intro j hj
      rw [hol]
      exact hd j (by omega)
  · exact ⟨by simp, rfl, by simp⟩

theorem i2osp_loop1_spec {M : Std.Usize} (value : Array Std.U64 M) (len : Std.Usize)
    (hM : 8 * M.val ≤ Usize.max) :
    integer.i2osp_loop1 value len ⦃ r => r = decide (val value < 256 ^ len.val) ⦄ := by
  unfold integer.i2osp_loop1
  apply loop.spec_decr_nat (fun (rest : Std.Usize) => 8 * M.val - rest.val)
    (fun rest => len.val ≤ rest.val ∧ val value % 256 ^ rest.val = val value % 256 ^ len.val)
  · rintro rest ⟨hi, hd⟩
    unfold integer.i2osp_loop1.body
    rw [word_octets_eq]
    step as ⟨w, hw⟩
    split
    · rename_i hlt
      have hlt' : rest.val < 8 * M.val := by scalar_tac
      step with octet_spec value rest hM as ⟨x, hx⟩
      split
      · rename_i hne
        have hne' : x.val ≠ 0 := by simpa using hne
        simp only [WP.spec_ok]
        have : ¬ val value < 256 ^ len.val := by
          intro hc
          apply hne'
          rw [hx, Nat.div_eq_of_lt (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num) hi))]
        simp [this]
      · rename_i heq
        have heq' : x.val = 0 := by simpa using heq
        step as ⟨r1, hr1⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hr1, mod_pow_succ, ← hx, heq', hd]
        simp
    · rename_i hge
      have hge' : 8 * M.val ≤ rest.val := by scalar_tac
      simp only [WP.spec_ok]
      have hlt : val value < 256 ^ rest.val := by
        refine lt_of_lt_of_le (ecc_field.val_lt value) ?_
        rw [show 64 * M.val = 8 * (8 * M.val) by ring, pow_mul]
        exact Nat.pow_le_pow_right (by norm_num) hge'
      rw [Nat.mod_eq_of_lt hlt] at hd
      have : val value < 256 ^ len.val := by rw [hd]; exact Nat.mod_lt _ (by positivity)
      simp [this]
  · exact ⟨le_refl _, rfl⟩

/-- `i2osp` writes the low octets of the value, most significant first, and reports whether the
value fits them. -/
theorem i2osp_spec {M : Std.Usize} (value : Array Std.U64 M) (out : Slice Std.U8)
    (hM : 8 * M.val ≤ Usize.max) :
    integer.i2osp value out ⦃ b r => r.length = out.length ∧
      osn r.val = val value % 256 ^ out.length ∧ b = decide (val value < 256 ^ out.length) ⦄ := by
  unfold integer.i2osp
  simp only
  step with i2osp_loop0_spec value out hM as ⟨r, hl, hr⟩
  step with i2osp_loop1_spec value (Slice.len out) hM as ⟨b, hb⟩
  exact ⟨hl, hr, by simpa using hb⟩

end RsaVerify
