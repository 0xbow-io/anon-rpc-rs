/-
Ack lateness: a stamp is a fragment id whose set field has the top bit set and carries the send
time in milliseconds modulo 2^31, and whose position octet carries the planned delay in 2 ms
units, capped at 255. `since` reads the time back and subtracts the delay.
-/
import AnonRpcNym.Proofs.Fragment
open Aeneas Aeneas.Std Result

namespace AnonRpcNym.Lateness
open anon_rpc_nym AnonRpcNym.Proofs AnonRpcNym.Fragment

theorem and_pow31 (x : Nat) : x &&& 2 ^ 31 = (x / 2 ^ 31 % 2) * 2 ^ 31 := by
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ 31) with h | h <;> rw [h] <;>
    apply Nat.eq_of_testBit_eq <;> intro j <;>
    simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_mul, Nat.one_mul, Nat.zero_testBit] <;>
    by_cases hj : j = 31 <;> simp [hj, Nat.testBit_eq_decide_div_mod_eq] <;> omega

theorem or_pow31 (c : Nat) (h : c < 2 ^ 31) : 2 ^ 31 ||| c = 2 ^ 31 + c := by
  rw [show (2 : Nat) ^ 31 = 1 <<< 31 from rfl, ← Nat.shiftLeft_add_eq_or_of_lt h]

@[step] theorem stamp_const_spec : lateness.STAMP ⦃ s => s.val = 2 ^ 31 ⦄ := by
  unfold lateness.STAMP
  step*

@[step] theorem delay_unit_spec : lateness.DELAY_UNIT ⦃ s => s.val = 2000000 ⦄ := by
  unfold lateness.DELAY_UNIT lateness.MILLI
  step*

@[step] theorem try_from_u64_u32_spec (i : Std.U64) (h : i.val < 2 ^ 32) :
    U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from i
      ⦃ r => ∃ x : Std.U32, r = .Ok x ∧ x.val = i.val ⦄ := by
  unfold U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from core.num.tryFromUScalar
  rw [if_pos (by scalar_tac)]
  simp only [WP.spec_ok]
  refine ⟨_, rfl, ?_⟩
  simp only [UScalar.cast_val_eq, UScalarTy.numBits]
  omega

/-- The clock: milliseconds modulo 2^31. -/
@[step] theorem clock_spec (now : Std.U64) :
    lateness.clock now ⦃ c => c.val = now.val / 1000000 % 2 ^ 31 ⦄ := by
  unfold lateness.clock lateness.MILLI
  step*
  simp only [lift, Std.bind_ok]
  have hc := core.convert.num.FromU64U32.from_val_eq i1
  step*
  subst r_post
  simp only [core.result.Result.unwrap_or, r_post1, millis_post, hc, i1_post, i_post]

/-- The octets of a stamp: the set field `2^31 + ms` big-endian, then the delay in 2 ms units
capped at 255. -/
def stampBytes (now delay : Nat) : List Nat :=
  let s := 2 ^ 31 + now / 1000000 % 2 ^ 31
  [s / 2 ^ 24, s / 2 ^ 16 % 256, s / 2 ^ 8 % 256, s % 256, min (delay / 2000000) 255]

@[step] theorem try_from_u8_capped (i : Std.U64) :
    U8.Insts.CoreConvertTryFromU64TryFromIntError.try_from i
      ⦃ r => (r.unwrap_or core.num.U8.MAX).val = min i.val 255 ⦄ := by
  unfold U8.Insts.CoreConvertTryFromU64TryFromIntError.try_from core.num.tryFromUScalar
  by_cases hi : i.val ≤ UScalar.max .U8
  · rw [if_pos hi]
    simp only [WP.spec_ok, core.result.Result.unwrap_or, UScalar.cast_val_eq, UScalarTy.numBits]
    have : UScalar.max .U8 = 255 := by simp [UScalar.max, U8.max_eq]
    omega
  · rw [if_neg hi]
    simp only [WP.spec_ok, core.result.Result.unwrap_or]
    have : UScalar.max .U8 = 255 := by simp [UScalar.max, U8.max_eq]
    have : core.num.U8.MAX.val = 255 := rfl
    omega

theorem u32_be_get (x : Std.U32) (a : Array Std.U8 4#usize) (ha : a.val = (core.num.U32.to_be_bytes x).val)
    (i : Nat) (hi : i < 4) : ((a.val)[i]'(by rw [ha]; simp; omega)).val = x.val / 256 ^ (3 - i) % 256 := by
  rw [← u32_to_be_get x i hi, ← getElem!_pos]
  simp only [ha]

theorem stamp_spec (now delay : Std.U64) :
    lateness.stamp now delay ⦃ id => id.val.map (·.val) = stampBytes now.val delay.val ⦄ := by
  unfold lateness.stamp
  have hl : ∀ x : Std.U32, (core.num.U32.to_be_bytes x).val.length = 4 := by simp
  step*
  have ha : a.val = (core.num.U32.to_be_bytes i2).val := by
    rw [a_post]; simp [core.num.U32.to_be_bytes, Array.from_val]
  have hs : i2.val = 2 ^ 31 + now.val / 1000000 % 2 ^ 31 := by
    rw [i2_post, UScalar.val_or, i1_post, i_post, or_pow31 _ (Nat.mod_lt _ (by decide))]
  have hm : (Array.make 5#usize [a1, b, c, d, delay1]).val = [a1, b, c, d, delay1] := rfl
  rw [hm]
  simp only [List.map_cons, List.map_nil, stampBytes, a1_post, b_post, c_post, d_post,
    u32_be_get i2 a ha 0 (by omega), u32_be_get i2 a ha 1 (by omega), u32_be_get i2 a ha 2 (by omega),
    u32_be_get i2 a ha 3 (by omega), hs]
  simp only [List.cons.injEq, and_true]
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  rw [delay1_post, r_post, i4_post, i3_post]

/-- What `since` reads from the octets of an id: none unless the set field's top bit is set, and
otherwise the milliseconds since the stamp, modulo 2^31, in nanoseconds, less the delay. -/
def sinceOf (sent delay later : Nat) : Option Nat :=
  if sent < 2 ^ 31 then none
  else some ((later / 1000000 % 2 ^ 31 + 2 ^ 31 - sent % 2 ^ 31) % 2 ^ 31 * 1000000 - delay * 2000000)

def sinceSpec (id : List Nat) (later : Nat) : Option Nat :=
  sinceOf (id[0]! * 2 ^ 24 + id[1]! * 2 ^ 16 + id[2]! * 2 ^ 8 + id[3]!) id[4]! later

theorem since_spec (id : Array Std.U8 5#usize) (later : Std.U64) :
    lateness.since id later ⦃ r => r.map (·.val) = sinceSpec (id.val.map (·.val)) later.val ⦄ := by
  unfold lateness.since
  have hl : id.val.length = 5 := by simp
  have hget : ∀ j (h : j < 5), (id.val.map (·.val))[j]! = (id.val[j]'(by omega)).val := fun j h => by
    rw [getElem!_pos _ j (by simp; omega), List.getElem_map]
  simp only [show ∀ x, lift (core.num.U32.from_be_bytes x) = ok (core.num.U32.from_be_bytes x) from
    fun _ => rfl, Std.bind_ok]
  have hs : sinceSpec (id.val.map (·.val)) later.val =
      sinceOf ((id.val[0]'(by omega)).val * 2 ^ 24 + (id.val[1]'(by omega)).val * 2 ^ 16 +
        (id.val[2]'(by omega)).val * 2 ^ 8 + (id.val[3]'(by omega)).val)
        (id.val[4]'(by omega)).val later.val := by
    simp only [sinceSpec, hget 0 (by omega), hget 1 (by omega), hget 2 (by omega),
      hget 3 (by omega), hget 4 (by omega)]
  rw [hs]
  step*
  all_goals
    have hsv := u32_from_be_val a b c d
    rw [← a_post, ← b_post, ← c_post, ← d_post, ← delay_post, ← hsv]
    generalize core.num.U32.from_be_bytes (Array.make 4#usize [a, b, c, d] (by simp)) = S at *
    have hS : S.val < 2 ^ 32 := by scalar_tac
    rw [UScalar.val_and, i_post, and_pow31] at i1_post
  · have h0 : i1.val = 0 := by rw [‹i1 = 0#u32›]; rfl
    simp only [sinceOf, Option.map_none]
    rw [if_pos (by omega)]
  · have h0 : i1.val ≠ 0 := fun h => ‹¬i1 = 0#u32› (UScalar.eq_of_val_eq (by rw [h]; rfl))
    simp only [lift, Std.bind_ok, lateness.MILLI]
    have h6 := core.convert.num.FromU64U32.from_val_eq took
    have h7 := core.convert.num.FromU64U8.from_val_eq delay
    have h3 : i3.val = 2 ^ 31 - 1 := by
      rw [i3_post]
      show (~~~i.bv).toNat = _
      rw [BitVec.toNat_not]
      show 2 ^ 32 - 1 - i.val = _
      rw [i_post]
      norm_num
    rw [UScalar.val_and, h3, Nat.and_two_pow_sub_one_eq_mod] at i4_post
    have h5 : i5.val = (i2.val + (2 ^ 32 - i4.val)) % 2 ^ 32 := by
      rw [i5_post, core.num.U32.wrapping_sub_val_eq, UScalar.size_def]; rfl
    step*
    simp only [Option.map_some, sinceOf]
    rw [if_neg (by omega)]
    simp only [Option.some.injEq]
    have hsat : ∀ x y : Std.U64, (core.num.U64.saturating_sub x y).val = x.val - y.val := by
      intro x y
      show (BitVec.ofNat 64 (Max.max 0 (x.val - y.val))).toNat = _
      rw [BitVec.toNat_ofNat]
      have : x.val < 2 ^ 64 := by scalar_tac
      omega
    rw [hsat, took1_post, i9_post, h6, h7, i8_post, took_post, h5, i4_post, i2_post, i_post]
    omega

/-- An id whose set field lacks the stamp bit (first octet below 128) gives none. -/
theorem since_none (id : Array Std.U8 5#usize) (later : Std.U64)
    (h : (id.val.map (·.val))[0]! < 128) : lateness.since id later = ok none := by
  obtain ⟨r, hr, hP⟩ := exists_of_spec (since_spec id later)
  rw [hr]
  have hb : ∀ j : Nat, (id.val.map (·.val))[j]! < 256 := by
    intro j
    rw [List.getElem!_eq_getElem?_getD]
    cases hj : (id.val.map (·.val))[j]? with
    | none => simp
    | some x =>
      obtain ⟨k, hk, rfl⟩ := List.getElem?_eq_some_iff.mp hj
      simp only [List.getElem_map, Option.getD_some]
      scalar_tac
  have h1 := hb 1
  have h2 := hb 2
  have h3 := hb 3
  have : sinceSpec (id.val.map (·.val)) later.val = none := by
    simp only [sinceSpec, sinceOf]
    rw [if_pos (by omega)]
  rw [this] at hP
  cases r with
  | none => rfl
  | some x => simp at hP

/-- A stamp read back while `later` is no earlier than `now` and less than 2^31 ms after it gives
the whole milliseconds elapsed, in nanoseconds, less the stamped delay rounded down to 2 ms and
capped at 510 ms, saturating at zero. -/
theorem since_stamp (now delay later : Std.U64) (hle : now.val ≤ later.val)
    (hwin : later.val / 1000000 - now.val / 1000000 < 2 ^ 31) :
    (do let id ← lateness.stamp now delay; lateness.since id later) =
      ok (some (Std.U64.ofNatCore ((later.val / 1000000 - now.val / 1000000) * 1000000 -
        min (delay.val / 2000000) 255 * 2000000) (by
          have : later.val < 2 ^ 64 := by scalar_tac
          have : (2 : Nat) ^ UScalarTy.U64.numBits = 2 ^ 64 := rfl
          omega))) := by
  obtain ⟨id, hid, hP⟩ := exists_of_spec (stamp_spec now delay)
  obtain ⟨r, hr, hQ⟩ := exists_of_spec (since_spec id later)
  simp only [hid, hr, bind_tc_ok, Std.bind_ok]
  rw [hP] at hQ
  have hN : now.val / 1000000 ≤ later.val / 1000000 := Nat.div_le_div_right hle
  have : sinceSpec (stampBytes now.val delay.val) later.val =
      some ((later.val / 1000000 - now.val / 1000000) * 1000000 -
        min (delay.val / 2000000) 255 * 2000000) := by
    simp only [sinceSpec, stampBytes, sinceOf, List.getElem!_cons_zero, List.getElem!_cons_succ]
    rw [if_neg (by omega)]
    simp only [Option.some.injEq]
    omega
  rw [this] at hQ
  cases r with
  | none => simp at hQ
  | some x =>
    simp only [Option.map_some, Option.some.injEq] at hQ
    congr 2
    apply UScalar.eq_of_val_eq
    rw [hQ, U64.ofNatCore_val_eq]

/-- The rounding of `since_stamp`: the elapsed part is within one millisecond of `later - now`,
and below the 510 ms cap the delay part is within 2 ms of `delay`. -/
theorem since_stamp_rounding (now delay later : Nat) (hle : now ≤ later) :
    later - now < (later / 1000000 - now / 1000000) * 1000000 + 1000000 ∧
    (later / 1000000 - now / 1000000) * 1000000 < later - now + 1000000 ∧
    (delay < 512000000 → min (delay / 2000000) 255 * 2000000 ≤ delay ∧
      delay < min (delay / 2000000) 255 * 2000000 + 2000000) := by
  omega

end AnonRpcNym.Lateness
