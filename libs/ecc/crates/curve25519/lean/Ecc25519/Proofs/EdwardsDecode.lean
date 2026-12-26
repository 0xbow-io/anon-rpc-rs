/-
Point decoding in `src/edwards.rs` on the 64-bit backend against RFC 8032 §5.1.3:
`decompress` with `strict` set is the specification's `decodePoint?`, and without it
`decodePointLenient?`, the decoding Stellar's verifier applies. The square root differs from
the specification's only in which square root of `−1` it multiplies by, and the parity fix-up
that follows makes the two agree.
-/
import Ecc25519.Proofs.EdwardsSpec

open Aeneas Aeneas.Std Result

namespace ecc_25519

open Ecc25519 Ecc25519.Edwards Ecc.Spec

theorem d_spec : edwards.D ⦃ r => Elem r dE ⦄ := by
  unfold edwards.D
  apply WP.spec_mono (fe_from_bytes_spec _)
  rintro r ⟨hb, hr⟩
  refine ⟨bounded_carried hb, ?_⟩
  unfold Ecc25519.Repr at hr ⊢
  rw [hr]
  have e : leNat (Array.make 32#usize [
      163#u8, 120#u8, 89#u8, 19#u8, 202#u8, 77#u8, 235#u8, 117#u8, 171#u8,
      216#u8, 65#u8, 65#u8, 77#u8, 10#u8, 112#u8, 0#u8, 152#u8, 232#u8, 121#u8,
      119#u8, 121#u8, 64#u8, 199#u8, 140#u8, 115#u8, 254#u8, 111#u8, 43#u8,
      238#u8, 108#u8, 3#u8, 82#u8] (by simp)) % 2 ^ 255 = Ecc.Spec.Ed25519.d := by
    decide +kernel
  rw [e]
  rfl

/-! ## The square roots of `−1` and the parity fix-up -/

/-- The specification's square root of `−1`, `2^((p − 1)/4)`: `2` is not a square modulo `p`
(`p ≡ 5 mod 8`), so `2^((p − 1)/2) = −1` by Euler's criterion. -/
theorem two_quarter_sq : ((2 : F) ^ ((p - 1) / 4)) ^ 2 = -1 := by
  have h : 2 ^ (p / 2) % p = p - 1 := by
    rw [← powMod_eq p 255 _ _ (by unfold p; norm_num)]
    decide +kernel
  rw [← pow_mul, show (p - 1) / 4 * 2 = p / 2 by unfold p; norm_num,
    show (2 : F) = ((2 : Nat) : F) by norm_num, ← Nat.cast_pow, ← ZMod.natCast_mod, h,
    Nat.cast_sub (by unfold p; norm_num), ZMod.natCast_self, Nat.cast_one, zero_sub]

theorem sq_eq_neg_one {s t : F} (hs : s ^ 2 = -1) (ht : t ^ 2 = -1) : t = s ∨ t = -s := by
  have h : (t - s) * (t + s) = 0 := by linear_combination ht - hs
  rcases mul_eq_zero.mp h with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h)

theorem neg_parity {b : F} (hb : b ≠ 0) : (-b).val % 2 ≠ b.val % 2 := by
  rw [ZMod.neg_val]
  simp only [hb, ↓reduceIte]
  have := ZMod.val_lt b
  have hb0 : b.val ≠ 0 := fun h => hb ((ZMod.val_eq_zero b).mp h)
  have hp : p % 2 = 1 := by unfold p; norm_num
  omega

/-- The parity fix-up of RFC 8032 §5.1.3 step 4 gives one answer for either root. -/
theorem fix_eq {a b : F} (h : a = b ∨ a = -b) (s : Nat) (hs : s ≤ 1) :
    (if a.val % 2 = s then a else -a) = (if b.val % 2 = s then b else -b) := by
  rcases h with rfl | rfl
  · rfl
  · by_cases hb : b = 0
    · subst hb; simp
    · have := neg_parity hb
      have h1 := Nat.mod_lt b.val (show 2 > 0 by norm_num)
      have h2 := Nat.mod_lt (-b).val (show 2 > 0 by norm_num)
      split_ifs <;> first | omega | simp

/-- The x-coordinate after the fix-up: `r` or `−r`, whichever has parity `s`. -/
def fixX (r : F) (s : Nat) : F := if r.val % 2 = s then r else -r

/-- The root `sqrt_ratio` returns for `u/v`. -/
def rootOf (u v : F) : F := if v * cand u v ^ 2 = -u then cand u v * (sqrtM1 : F) else cand u v

theorem rootOf_sq {u v : F} (h : v * cand u v ^ 2 = u ∨ v * cand u v ^ 2 = -u) :
    v * rootOf u v ^ 2 = u := by
  unfold rootOf
  split_ifs with hm
  · rw [mul_pow, sqrtM1_sq]; linear_combination -hm
  · rcases h with h | h
    · exact h
    · exact absurd h hm

/-- The y-coordinate `u = y² − 1` and `v = d y² + 1` of RFC 8032 §5.1.3 step 2. -/
def uOf (y : F) : F := y * y - 1

def vOf (y : F) : F := dE * (y * y) + 1

theorem onE_of_root {y x : F} (h : vOf y * x ^ 2 = uOf y) : OnE dE ⟨x, y⟩ := by
  unfold OnE
  unfold vOf uOf at h
  simp only
  linear_combination -h

theorem onE_fix {y : F} (h : vOf y * cand (uOf y) (vOf y) ^ 2 = uOf y ∨
    vOf y * cand (uOf y) (vOf y) ^ 2 = -uOf y) (s : Nat) :
    OnE dE ⟨fixX (rootOf (uOf y) (vOf y)) s, y⟩ := by
  apply onE_of_root
  have hr := rootOf_sq h
  unfold fixX
  split_ifs
  · exact hr
  · rw [neg_sq]; exact hr

/-! ## The extracted code -/

theorem same_octets_loop_spec (a b : Array Std.U8 32#usize) (diff : Std.U8) (i : Std.Usize)
    (hi : i.val ≤ 32)
    (hinv : diff.val = 0 ↔ ∀ k < i.val, a.val.getD k 0#u8 = b.val.getD k 0#u8) :
    edwards.same_octets_loop a b diff i ⦃ d =>
      (d.val = 0 ↔ ∀ k < 32, a.val.getD k 0#u8 = b.val.getD k 0#u8) ⦄ := by
  unfold edwards.same_octets_loop
  apply loop.spec_decr_nat (fun (x : Std.U8 × Std.Usize) => 32 - x.2.val)
    (fun x => x.2.val ≤ 32 ∧
      (x.1.val = 0 ↔ ∀ k < x.2.val, a.val.getD k 0#u8 = b.val.getD k 0#u8))
  · rintro ⟨diff, i⟩ ⟨hi, hinv⟩
    simp only at hi hinv ⊢
    unfold edwards.same_octets_loop.body
    rw [field_bytes_eq]
    split
    · have hi32 : i.val < 32 := by scalar_tac
      simp only [lift, bind_ok]
      step*
      have ha : i1 = a.val.getD i.val 0#u8 := by
        rw [i1_post, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (show i.val < a.val.length by rw [a.property]; exact hi32)]; rfl
      have hb : i2 = b.val.getD i.val 0#u8 := by
        rw [i2_post, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (show i.val < b.val.length by rw [b.property]; exact hi32)]; rfl
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [UScalar.val_or, UScalar.val_xor, Nat.or_eq_zero_iff, hinv, nat_xor_eq_zero]
      constructor
      · rintro ⟨h1, h2⟩ k hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp (show k < i.val + 1 by scalar_tac) with hk' | hk'
        · exact h1 k hk'
        · subst hk'; rw [← ha, ← hb]; exact UScalar.eq_of_val_eq h2
      · intro h
        refine ⟨fun k hk => h k (by scalar_tac), ?_⟩
        rw [ha, hb, h i.val (by scalar_tac)]
    · simp only [WP.spec_ok]
      have : i.val = 32 := by scalar_tac
      rw [this] at hinv
      exact hinv
  · exact ⟨hi, hinv⟩

theorem same_octets_spec (a b : Array Std.U8 32#usize) :
    edwards.same_octets a b ⦃ r => (r = true ↔ leNat a = leNat b) ⦄ := by
  unfold edwards.same_octets
  step with same_octets_loop_spec a b 0#u8 0#usize (by simp) (by simp) as ⟨d, hd⟩
  simp only [WP.spec_ok, decide_eq_true_iff]
  rw [← bytes_eq_iff, ← hd]
  exact ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩

/-- The fix-up and the point `decompress` returns once it has a root. -/
def decodeTail (root y : field.FieldElement) (sign : Std.U8) :
    Result (Option edwards.EdwardsPoint) := do
  let c1 ← field.FieldElement.is_negative root
  let i2 ← _root_.ct_choice.choice.Choice.mask c1
  let i3 ← lift (i2 &&& 1#u64)
  let i4 ← lift (UScalar.cast .U8 i3)
  let i5 ← lift (sign ^^^ i4)
  let i6 ← lift (core.convert.num.FromU64U8.from i5)
  let flip ← _root_.ct_choice.choice.Choice.from_bit i6
  let fe2 ← field.FieldElement.neg root
  let x ← field.radix51.FieldElement.select root fe2 flip
  let fe3 ← field.radix51.FieldElement.mul x y
  ok (some { x, y, z := field.radix51.FieldElement.ONE, t := fe3 })

theorem tail_spec {root y : field.FieldElement} {r Y : F} (hr : Elem root r) (hy : Elem y Y)
    (sign : Std.U8) (hs : sign.val ≤ 1) (hP : OnE dE ⟨fixX r sign.val, Y⟩) :
    decodeTail root y sign ⦃ o => ∃ q, o = some q ∧ PtRepr q ⟨fixX r sign.val, Y⟩ ⦄ := by
  unfold decodeTail
  step with fe_is_negative hr as ⟨c, hc⟩
  step with ch_mask_spec as ⟨m, hm⟩
  simp only [lift, bind_ok]
  have hbit : (m &&& 1#u64).val = r.val % 2 := by
    rw [UScalar.val_and, hm]
    rcases mask_cases hc.1 with h0 | h1
    · rw [h0]
      have : ¬ r.val % 2 = 1 := fun h => (hc.2.mpr h) h0
      simp; omega
    · rw [h1]
      have : r.val % 2 = 1 := hc.2.mp (by rw [h1]; norm_num)
      rw [this]; decide
  have hc8 : (UScalar.cast UScalarTy.U8 (m &&& 1#u64)).val = r.val % 2 := by
    rw [UScalar.cast_val_eq, show UScalarTy.U8.numBits = 8 from rfl, hbit]
    exact Nat.mod_eq_of_lt (by omega)
  have hx : (core.convert.num.FromU64U8.from (sign ^^^ UScalar.cast UScalarTy.U8 (m &&& 1#u64))).val
      = sign.val ^^^ (r.val % 2) := by
    rw [core.convert.num.FromU64U8.from_val_eq, UScalar.val_xor, hc8]
  have hx1 : sign.val ^^^ (r.val % 2) ≤ 1 := by
    rcases (by omega : sign.val = 0 ∨ sign.val = 1) with h | h <;>
      rcases (by omega : r.val % 2 = 0 ∨ r.val % 2 = 1) with h' | h' <;> rw [h, h'] <;> decide
  step with ch_from_bit_spec _ (by rw [hx]; exact hx1) as ⟨flip, hflip⟩
  step with fe_neg hr as ⟨nr, hnr⟩
  step with fe_select_spec root nr flip hflip.1 as ⟨x, hxs⟩
  have hX : Elem x (fixX r sign.val) := by
    rw [hxs]
    unfold fixX
    have hf : flip.val ≠ 0 ↔ sign.val ≠ r.val % 2 := by
      rw [hflip.2, hx]
      rcases (by omega : sign.val = 0 ∨ sign.val = 1) with h | h <;>
        rcases (by omega : r.val % 2 = 0 ∨ r.val % 2 = 1) with h' | h' <;> rw [h, h'] <;> decide
    by_cases h : r.val % 2 = sign.val
    · have h0 : flip.val = 0 := by by_contra h'; exact (hf.mp h') h.symm
      simp only [h, h0, ↓reduceIte]; exact hr
    · have h0 : flip.val ≠ 0 := hf.mpr (Ne.symm h)
      simp only [h, h0, ↓reduceIte]; exact hnr
  step with fe_mul hX hy as ⟨t, ht⟩
  refine ⟨_, rfl, hP, 1, one_ne_zero, ?_, ?_, one_elem, ?_⟩
  · simpa using hX
  · simpa using hy
  · simpa using ht

/-- The canonical y-coordinate, `y` reduced modulo `p`, as `from_bytes` reads it. -/
def yOf (b : Array Std.U8 32#usize) : F := ((leNat b % 2 ^ 255 : Nat) : F)

/-- The sign bit `x_0`, bit 255. -/
def signOf (b : Array Std.U8 32#usize) : Nat := leNat b / 2 ^ 255

/-- The square-root check of RFC 8032 §5.1.3 step 2 passes for `u/v`. -/
def HasRoot (y : F) : Prop :=
  vOf y * cand (uOf y) (vOf y) ^ 2 = uOf y ∨ vOf y * cand (uOf y) (vOf y) ^ 2 = -uOf y

/-- When `decompress` refuses `b`. -/
def Rejects (b : Array Std.U8 32#usize) (strict : Bool) : Prop :=
  (strict = true ∧ ¬ leNat b % 2 ^ 255 < p) ∨ ¬ HasRoot (yOf b) ∨
    (strict = true ∧ rootOf (uOf (yOf b)) (vOf (yOf b)) = 0 ∧ signOf b = 1)

/-- The point `decompress` returns when it accepts `b`. -/
def decoded (b : Array Std.U8 32#usize) : Pt :=
  ⟨fixX (rootOf (uOf (yOf b)) (vOf (yOf b))) (signOf b), yOf b⟩

theorem sign_spec (b : Array Std.U8 32#usize) (i : Std.U8) (hi : i = b.val.getD 31 0#u8) :
    i.val / 2 ^ 7 = signOf b := by
  have h := leNat_byte b 31
  have hl := scalar.leNat_lt b
  rw [← hi] at h
  unfold signOf
  simp only [show (32#usize).val = 32 from rfl] at hl
  omega

/-- `decompress`: the point of RFC 8032 §5.1.3's decoding, with `strict` adding its canonical
`y < p` check and its refusal of `x = 0` with sign bit 1. -/
theorem decompress_spec (bytes : Array Std.U8 32#usize) (strict : Bool) :
    edwards.EdwardsPoint.decompress bytes strict ⦃ o =>
      (Rejects bytes strict → o = none) ∧
      (¬ Rejects bytes strict → ∃ q, o = some q ∧ PtRepr q (decoded bytes)) ⦄ := by
  unfold edwards.EdwardsPoint.decompress
  step with fe_from_bytes_spec bytes as ⟨y, hyb, hyr⟩
  have hy : Elem y (yOf bytes) := ⟨bounded_carried hyb, hyr⟩
  rw [field_bytes_eq]
  step as ⟨i, hi⟩
  have hi31 : i.val = 31 := by scalar_tac
  step as ⟨i1, hi1⟩
  have hb31 : i1 = bytes.val.getD 31 0#u8 := by
    rw [hi1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [bytes.property]; decide)]
    simp [hi31]
  step as ⟨sign, hsign⟩
  have hs : sign.val = signOf bytes := by
    rw [← sign_spec bytes i1 hb31, hsign, Nat.shiftRight_eq_div_pow]
  have hs1 : sign.val ≤ 1 := by have := u8_lt i1; rw [hsign, Nat.shiftRight_eq_div_pow]; omega
  cases strict
  · simp only [Bool.false_eq_true, ↓reduceIte]
    step with fe_square hy as ⟨yy, hyy⟩
    step with fe_sub hyy one_elem as ⟨u, hu⟩
    step with d_spec as ⟨dd, hdd⟩
    step with fe_mul hdd hyy as ⟨fe1, hfe1⟩
    step with fe_add hfe1 one_elem as ⟨v, hv⟩
    have hu' : Elem u (uOf (yOf bytes)) := hu
    have hv' : Elem v (vOf (yOf bytes)) := hv
    step with sqrt_ratio_spec u v hu' hv' as ⟨root, isq, hroot, hisq⟩
    have hroot' : Elem root (rootOf (uOf (yOf bytes)) (vOf (yOf bytes))) := hroot
    step with ch_to_bool_spec hisq as ⟨bq, hbq⟩
    split
    · next hb =>
      have hR : HasRoot (yOf bytes) := hbq.mp hb
      apply WP.spec_mono (tail_spec hroot' hy sign hs1 (onE_fix hR sign.val))
      rintro o ⟨q, hq, hpr⟩
      rw [hs] at hpr
      refine ⟨fun h => absurd h ?_, fun _ => ⟨q, hq, hpr⟩⟩
      rintro (⟨h, -⟩ | h | ⟨h, -⟩)
      · exact Bool.false_ne_true h
      · exact h hR
      · exact Bool.false_ne_true h
    · next hb =>
      simp only [WP.spec_ok]
      refine ⟨fun _ => trivial, fun h => absurd (Or.inr (Or.inl fun hR => hb (hbq.mpr hR))) h⟩
  · simp only [↓reduceIte, lift, bind_ok]
    step as ⟨i2, hi2⟩
    step as ⟨bytes1, hbytes1⟩
    step with fe_to_bytes_spec hy as ⟨a, ha⟩
    step with same_octets_spec as ⟨bo, hbo⟩
    have hD := scalar.digitSum_lt (b := 256) (f := fun j => (bytes.val.getD j 0#u8).val)
      (fun j => by have := (bytes.val.getD j 0#u8).hBounds; scalar_tac) 31
    have hb2 : i2 = bytes.val.getD 31 0#u8 := by
      rw [hi2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [bytes.property]; decide)]
      simp [hi31]
    have h1 : leNat bytes1 = leNat bytes % 2 ^ 255 := by
      rw [hbytes1, leNat_set_top _ _ hi31, leNat_top bytes, UScalar.val_and,
        show (127#u8).val = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, hb2]
      have : (256 : Nat) ^ 31 = 2 ^ 248 := by norm_num
      have := u8_lt (bytes.val.getD 31 0#u8)
      omega
    have ha' : leNat a = leNat bytes % 2 ^ 255 % p := by
      rw [ha, yOf, ZMod.val_natCast]
    have hcan : bo = true ↔ leNat bytes % 2 ^ 255 < p := by
      rw [hbo, ha', h1]
      constructor
      · intro he; rw [← he]; exact Nat.mod_lt _ (by unfold p; norm_num)
      · exact Nat.mod_eq_of_lt
    split
    · next hbt =>
      have hcanon := hcan.mp hbt
      step with fe_square hy as ⟨yy, hyy⟩
      step with fe_sub hyy one_elem as ⟨u, hu⟩
      step with d_spec as ⟨dd, hdd⟩
      step with fe_mul hdd hyy as ⟨fe1, hfe1⟩
      step with fe_add hfe1 one_elem as ⟨v, hv⟩
      have hu' : Elem u (uOf (yOf bytes)) := hu
      have hv' : Elem v (vOf (yOf bytes)) := hv
      step with sqrt_ratio_spec u v hu' hv' as ⟨root, isq, hroot, hisq⟩
      have hroot' : Elem root (rootOf (uOf (yOf bytes)) (vOf (yOf bytes))) := hroot
      step with ch_to_bool_spec hisq as ⟨bq, hbq⟩
      split
      · next hb =>
        have hR : HasRoot (yOf bytes) := hbq.mp hb
        step with fe_is_zero hroot' as ⟨cz, hcz⟩
        step with ch_to_bool_spec hcz as ⟨bz, hbz⟩
        split
        · next hz =>
          have hr0 := hbz.mp hz
          split
          · next hsg =>
            have h1 : signOf bytes = 1 := by rw [← hs, hsg]; rfl
            simp only [WP.spec_ok]
            exact ⟨fun _ => trivial, fun h => absurd (Or.inr (Or.inr ⟨rfl, hr0, h1⟩)) h⟩
          · next hsg =>
            have h1 : signOf bytes ≠ 1 := by
              rw [← hs]; intro h; exact hsg (UScalar.eq_of_val_eq h)
            have ht := tail_spec hroot' hy sign hs1 (onE_fix hR sign.val)
            simp only [decodeTail, lift, bind_ok] at ht
            apply WP.spec_mono ht
            rintro o ⟨q, hq, hpr⟩
            rw [hs] at hpr
            refine ⟨fun h => absurd h ?_, fun _ => ⟨q, hq, hpr⟩⟩
            rintro (⟨-, h⟩ | h | ⟨-, -, h⟩)
            · exact h hcanon
            · exact h hR
            · exact h1 h
        · next hz =>
          have hr0 : rootOf (uOf (yOf bytes)) (vOf (yOf bytes)) ≠ 0 := fun h => hz (hbz.mpr h)
          have ht := tail_spec hroot' hy sign hs1 (onE_fix hR sign.val)
          simp only [decodeTail, lift, bind_ok] at ht
          apply WP.spec_mono ht
          rintro o ⟨q, hq, hpr⟩
          rw [hs] at hpr
          refine ⟨fun h => absurd h ?_, fun _ => ⟨q, hq, hpr⟩⟩
          rintro (⟨-, h⟩ | h | ⟨-, h, -⟩)
          · exact h hcanon
          · exact h hR
          · exact hr0 h
      · next hb =>
        simp only [WP.spec_ok]
        refine ⟨fun _ => trivial, fun h => absurd (Or.inr (Or.inl fun hR => hb (hbq.mpr hR))) h⟩
    · next hbt =>
      simp only [WP.spec_ok]
      refine ⟨fun _ => trivial, fun h => absurd (Or.inl ⟨rfl, fun hc => hbt (hcan.mpr hc)⟩) h⟩

/-! ## Against the specification's decoding -/

section Spec

variable (a b : Ed25519.F)

theorem zE_mul : Ecc25519.toZ (a * b : Ed25519.F) = Ecc25519.toZ a * Ecc25519.toZ b :=
  Ladder.zOf_mul a b
theorem zE_add : Ecc25519.toZ (a + b : Ed25519.F) = Ecc25519.toZ a + Ecc25519.toZ b :=
  Ladder.zOf_add a b
theorem zE_sub : Ecc25519.toZ (a - b : Ed25519.F) = Ecc25519.toZ a - Ecc25519.toZ b :=
  Ladder.zOf_sub a b
theorem zE_neg : Ecc25519.toZ (-a : Ed25519.F) = -Ecc25519.toZ a := Ladder.zOf_neg a
theorem zE_one : Ecc25519.toZ (1 : Ed25519.F) = 1 := Ladder.zOf_one
theorem zE_ofNat (n : Nat) : Ecc25519.toZ (Fp.ofNat n : Ed25519.F) = (n : F) := Ladder.zOf_ofNat n
theorem zE_lit (n : Nat) : Ecc25519.toZ (OfNat.ofNat n : Ed25519.F) = (n : F) :=
  Ladder.zOf_ofNat n
theorem zE_pow (e : Nat) : Ecc25519.toZ (Fp.pow a e : Ed25519.F) = Ecc25519.toZ a ^ e :=
  Ladder.zOf_pow a e
theorem zE_eq_iff : a = b ↔ Ecc25519.toZ a = Ecc25519.toZ b :=
  ⟨fun h => by rw [h], fun h => Ladder.zOf_injective (p := p) h⟩

end Spec

theorem leInteger_octets (b : Array Std.U8 32#usize) : Ed25519.leInteger (octets b) = leNat b := by
  show leU (b.val.map w8) = _
  rw [leU_map, leNat_eq]

theorem octets_length (b : Array Std.U8 32#usize) : (octets b).length = 32 := by
  simp [octets]

/-- RFC 8032 §5.1.3 step 2's `recoverX`: no root exactly when `sqrt_ratio`'s check fails, and
otherwise `sqrt_ratio`'s root up to sign. -/
theorem recoverX_spec (y : Ed25519.F) :
    (Ed25519.recoverX y = none ↔ ¬ HasRoot (Ecc25519.toZ y)) ∧
    ∀ x, Ed25519.recoverX y = some x →
      Ecc25519.toZ x = rootOf (uOf (Ecc25519.toZ y)) (vOf (Ecc25519.toZ y)) ∨
      Ecc25519.toZ x = -rootOf (uOf (Ecc25519.toZ y)) (vOf (Ecc25519.toZ y)) := by
  have hu : Ecc25519.toZ (y * y - 1 : Ed25519.F) = uOf (Ecc25519.toZ y) := by
    rw [zE_sub, zE_mul, zE_one]; rfl
  have hv : Ecc25519.toZ (Fp.ofNat Ed25519.curve.d * y * y + 1 : Ed25519.F) =
      vOf (Ecc25519.toZ y) := by
    rw [zE_add, zE_mul, zE_mul, zE_ofNat, zE_one, show Ed25519.curve.d = Ed25519.d from rfl]
    unfold vOf dE; ring
  have hw : ∀ u v : Ed25519.F, Ecc25519.toZ (u * v * v * v *
      Fp.pow (u * v * v * v * v * v * v * v) ((Ed25519.p - 5) / 8) : Ed25519.F) =
      cand (Ecc25519.toZ u) (Ecc25519.toZ v) := by
    intro u v
    rw [zE_mul, zE_pow]
    simp only [zE_mul]
    unfold cand
    rw [show (Ed25519.p - 5) / 8 = (p - 5) / 8 from rfl]
    ring
  have h2pow : Ecc25519.toZ (Fp.pow 2 ((Ed25519.p - 1) / 4) : Ed25519.F) = 2 ^ ((p - 1) / 4) := by
    rw [zE_pow, zE_lit]
    rfl
  have hU0 : ∀ {U V : F}, U = -U → cand U V = 0 := by
    intro U V h
    have : U = 0 := by
      have h2U : (2 : F) * U = 0 := by linear_combination h
      exact (mul_eq_zero.mp h2U).resolve_left two_ne_zero_F
    unfold cand; rw [this]; simp
  unfold Ed25519.recoverX
  dsimp only
  split_ifs with h1 h2
  · rw [zE_eq_iff, zE_mul, zE_mul, hw, hv, hu] at h1
    refine ⟨⟨fun h => absurd h (by simp), fun h => absurd (Or.inl (by rw [sq, ← mul_assoc]; exact h1)) h⟩, ?_⟩
    rintro x hx
    cases hx
    left
    rw [hw, ← hu, ← hv]
    unfold rootOf
    split_ifs with hm
    · rw [hu, hv] at hm ⊢
      have : uOf (Ecc25519.toZ y) = -uOf (Ecc25519.toZ y) := by
        rw [← hm, sq, ← mul_assoc]; exact h1.symm
      rw [hU0 this]; simp
    · rfl
  · rw [zE_eq_iff, zE_mul, zE_mul, hw, hv, zE_neg, hu] at h2
    refine ⟨⟨fun h => absurd h (by simp), fun h => absurd (Or.inr (by rw [sq, ← mul_assoc]; exact h2)) h⟩, ?_⟩
    rintro x hx
    cases hx
    rw [zE_mul, hw, h2pow, hu, hv]
    unfold rootOf
    rw [if_pos (by rw [sq, ← mul_assoc]; exact h2)]
    rcases sq_eq_neg_one sqrtM1_sq two_quarter_sq with h | h
    · left; rw [h]
    · right; rw [h]; ring
  · rw [zE_eq_iff, zE_mul, zE_mul, hw, hv, hu] at h1
    rw [zE_eq_iff, zE_mul, zE_mul, hw, hv, zE_neg, hu] at h2
    refine ⟨⟨fun _ => ?_, fun _ => rfl⟩, fun x hx => absurd hx (by simp)⟩
    rintro (h | h)
    · exact h1 (by linear_combination h)
    · exact h2 (by linear_combination h)

theorem signOf_le (b : Array Std.U8 32#usize) : signOf b ≤ 1 := by
  have := scalar.leNat_lt b
  simp only [show (32#usize).val = 32 from rfl] at this
  unfold signOf; omega

/-- The fixed-up coordinate of the specification's decoding is `decompress`'s. -/
theorem fix_toZ {x : Ed25519.F} {r : F} (hpm : Ecc25519.toZ x = r ∨ Ecc25519.toZ x = -r) (s : Nat)
    (hs : s ≤ 1) : Ecc25519.toZ (if x.val % 2 = s then x else -x : Ed25519.F) = fixX r s := by
  have hv : (Ecc25519.toZ x).val = x.val := val_toZ x
  have hf := fix_eq hpm s hs
  unfold fixX
  rw [← hf, hv]
  split_ifs
  · rfl
  · exact zE_neg x

theorem root_zero {x : Ed25519.F} {r : F} (hpm : Ecc25519.toZ x = r ∨ Ecc25519.toZ x = -r) :
    x.val = 0 ↔ r = 0 := by
  have hv : (Ecc25519.toZ x).val = x.val := val_toZ x
  rw [← hv, ZMod.val_eq_zero]
  rcases hpm with h | h <;> rw [h]
  exact neg_eq_zero

end ecc_25519
