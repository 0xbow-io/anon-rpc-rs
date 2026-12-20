/-
`path::weights` (`src/path/weights.rs`) against torspec's weighting (`Spec.Weights`).

`weight_spec`: a relay's weight is `⌊bw * K / 2^shift⌋`, where `bw` is the relay's bandwidth
under the directory's bandwidth function (`bwOf`), `K` is the weight its kind gives the role, and
the kind is the slot the relay's Guard, Exit and V2Dir flags select (`classIndex`).

With the kinds arranged as `Weights::new` arranges them (`Arranged`):
- `weight_plain`: a relay without V2Dir weighs exactly `⌊weighted * S / 2^shift⌋`, the
  specification's weighted bandwidth times the common factor `S / 2^shift`, rounded down. The
  factor is the same for every relay, so it changes no draw probability
  (`Spec.drawProbability_smul`).
- `weight_dir`: a relay with V2Dir weighs within `1 + bw / 2^shift` below that value, provided the
  position weight times the `BEGIN_DIR` weight fits in 32 bits.
- `scaled_wraps`: past 32 bits `KindWeights::scaled` wraps, so the bound fails there.

`bits_upper_spec` gives the bit length behind the shift, and `Spec.shift_keeps_total` shows that
the shift keeps the sum of every relay's weight within 64 bits.

`Weights::new`, `lookup`, `kind` and `pick_bandwidth_fn` iterate over slices and are not
extracted; `Arranged` states what `new` builds.
-/
import AnonRpcTor.Funs
import AnonRpcTor.Spec.Weights
import AnonRpcTor.Proofs.Octets

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Proofs

open AnonRpcTor.Spec

theorem scaled_spec (k : path.weights.KindWeights) (f s : Std.U32) :
    path.weights.KindWeights.scaled k f s ⦃ r =>
      r.guard.val = k.guard.val * f.val % 2 ^ 32 / max s.val 1 ∧
      r.middle.val = k.middle.val * f.val % 2 ^ 32 / max s.val 1 ∧
      r.exit.val = k.exit.val * f.val % 2 ^ 32 / max s.val 1 ∧
      r.dir.val = k.dir.val * f.val % 2 ^ 32 / max s.val 1 ⦄ := by
  unfold path.weights.KindWeights.scaled
  step*
  simp_all [U32.size_def, U32.numBits, max_comm]

/-- A relay's bandwidth under the code's bandwidth function. -/
def bwOf : path.weights.BandwidthFn → path.relay.Relay → Nat
  | .Uniform, _ => 1
  | .IncludeUnmeasured, r => r.bandwidth.value.val
  | .MeasuredOnly, r => if r.bandwidth.measured then r.bandwidth.value.val else 0

/-- The weight a kind gives a role. -/
def roleWeight (k : path.weights.KindWeights) : path.weights.WeightRole → Nat
  | .Guard => k.guard.val
  | .Middle | .HsIntro | .HsRend => k.middle.val
  | .Exit => k.exit.val
  | .BeginDir => k.dir.val
  | .Unweighted => 1

/-- The kind a relay's Guard (bit 2), Exit (bit 3) and V2Dir (bit 4) flags select. -/
def classIndex (flags : Std.U16) : Nat :=
  (flags.val.testBit 2).toNat + 2 * (flags.val.testBit 3).toNat + 4 * (flags.val.testBit 4).toNat

@[step] theorem for_role_spec (k : path.weights.KindWeights) (role : path.weights.WeightRole) :
    path.weights.KindWeights.for_role k role ⦃ r => r.val = roleWeight k role ⦄ := by
  unfold path.weights.KindWeights.for_role
  cases role <;> simp [roleWeight]

@[step] theorem apply_spec (f : path.weights.BandwidthFn) (relay : path.relay.Relay) :
    path.weights.apply f relay ⦃ r => r.val = bwOf f relay ⦄ := by
  unfold path.weights.apply
  cases f <;> simp [bwOf]
  split <;> simp_all

@[step] theorem guard_spec : path.relay.Flags.GUARD ⦃ f => f.val = 2 ^ 2 ⦄ := by
  unfold path.relay.Flags.GUARD
  step*

@[step] theorem exit_spec : path.relay.Flags.EXIT ⦃ f => f.val = 2 ^ 3 ⦄ := by
  unfold path.relay.Flags.EXIT
  step*

@[step] theorem v2dir_spec : path.relay.Flags.V2DIR ⦃ f => f.val = 2 ^ 4 ⦄ := by
  unfold path.relay.Flags.V2DIR
  step*

@[step] theorem has_spec (flags : Std.U16) (k : Nat) (flag : Std.U16)
    (hf : flag.val = 2 ^ k) :
    path.relay.Flags.has flags flag ⦃ b => b = flags.val.testBit k ⦄ := by
  unfold path.relay.Flags.has
  have h : (flags &&& flag = flag) ↔ flags.val.testBit k = true := by
    rw [UScalar.eq_equiv, UScalar.val_and, hf, Nat.and_two_pow]
    cases flags.val.testBit k <;> simp
  simp only [lift, bind_ok, WP.spec_ok]
  by_cases hb : flags.val.testBit k = true <;> simp_all

theorem weight_spec (w : path.weights.Weights) (relay : path.relay.Relay)
    (role : path.weights.WeightRole) (hs : w.shift.val < 64) :
    path.weights.Weights.weight w relay role ⦃ r =>
      r.val = bwOf w.bandwidth_fn relay * roleWeight (w.kinds.val.getD (classIndex relay.flags) ⟨0#u32, 0#u32, 0#u32, 0#u32⟩) role /
        2 ^ w.shift.val ⦄ := by
  unfold path.weights.Weights.weight
  simp only [lift, bind_ok]
  have hbits := System.Platform.numBits_eq
  step*
  all_goals try (simp only [IScalar.val]; cases hbits <;> simp_all)
  have hsize : 8 < Usize.size := by scalar_tac
  have hidx : (core.convert.num.FromUsizeBool.from b ||| i4 ||| i8).val =
      classIndex relay.flags := by
    simp only [UScalar.val_or, i4_post, i8_post, classIndex, b_post, b1_post, b2_post]
    cases (↑relay.flags : Nat).testBit 2 <;> cases (↑relay.flags : Nat).testBit 3 <;>
      cases (↑relay.flags : Nat).testBit 4 <;>
      simp [core.convert.num.FromUsizeBool.from, Nat.mod_eq_of_lt (show 2 < Usize.size by omega),
        Nat.mod_eq_of_lt (show 4 < Usize.size by omega)]
  simp only [core.slice.Slice.get,
    core.slice.index.Usize.get, bind_ok, core.option.OptionShared0T.copied]
  step*
  rw [r_post, product_post, Nat.shiftRight_eq_div_pow, core.convert.num.FromU64U32.from_val_eq,
    core.convert.num.FromU64U32.from_val_eq, i9_post, i11_post, Slice.getElem?_Usize_eq, hidx]
  simp [Array.to_slice, core.option.Option.unwrap_or]
  split <;> simp_all

/-- The position a role weighs as; `Unweighted` has none. -/
def rolePosition : path.weights.WeightRole → Option Position
  | .Guard => some .guard
  | .Middle | .HsIntro | .HsRend => some .middle
  | .Exit => some .exit
  | .BeginDir => some .beginDir
  | .Unweighted => none

/-- A kind's weight for a position. -/
def kindField (k : path.weights.KindWeights) : Position → Nat
  | .guard => k.guard.val
  | .middle => k.middle.val
  | .exit => k.exit.val
  | .beginDir => k.dir.val

/-- The kind slot of a flag class: Guard is bit 0 and Exit bit 1, as the code indexes kinds. -/
def classSlot : FlagClass → Nat
  | .plain => 0
  | .guard => 1
  | .exit => 2
  | .both => 3

/-- The empty kind the code falls back to. -/
def noKind : path.weights.KindWeights := ⟨0#u32, 0#u32, 0#u32, 0#u32⟩

/-- The kinds as `Weights::new` arranges them from a weight valuation `wt` and scale `S`: slot
`c` holds the position weights of class `c`, and slot `c + 4` the same scaled by the class's
`BEGIN_DIR` weight, `wt(...) * wt(...b)` modulo `2^32` over `max S 1` (`scaled_spec`). -/
structure Arranged (wt : Option String → Nat) (S : Nat) (w : path.weights.Weights) : Prop where
  plain : ∀ cls pos, kindField (w.kinds.val.getD (classSlot cls) noKind) pos =
    wt (weightName pos cls)
  dir : ∀ cls pos, kindField (w.kinds.val.getD (classSlot cls + 4) noKind) pos =
    wt (weightName pos cls) * wt (some (dirWeightName cls)) % 2 ^ 32 / max S 1

theorem roleWeight_eq (k : path.weights.KindWeights) (role : path.weights.WeightRole)
    (pos : Position) (h : rolePosition role = some pos) : roleWeight k role = kindField k pos := by
  cases role <;> simp [rolePosition] at h <;> subst h <;> rfl

theorem classIndex_eq (flags : Std.U16) :
    classIndex flags = classSlot (flagClass (flags.val.testBit 2) (flags.val.testBit 3)) +
      4 * (flags.val.testBit 4).toNat := by
  unfold classIndex
  cases flags.val.testBit 2 <;> cases flags.val.testBit 3 <;> simp [flagClass, classSlot]

/-- A relay without `V2Dir` weighs `⌊bw * W(position, class) / 2^shift⌋`, which is the
specification's weighted bandwidth times `S / 2^shift`, rounded down. -/
theorem weight_plain (wt : Option String → Nat) (S : Nat) (hS : 0 < S)
    (w : path.weights.Weights) (hw : Arranged wt S w) (relay : path.relay.Relay)
    (role : path.weights.WeightRole) (pos : Position) (hpos : rolePosition role = some pos)
    (hs : w.shift.val < 64) (hdir : relay.flags.val.testBit 4 = false) :
    path.weights.Weights.weight w relay role ⦃ r =>
      r.val = bwOf w.bandwidth_fn relay *
        wt (weightName pos (flagClass (relay.flags.val.testBit 2) (relay.flags.val.testBit 3))) /
          2 ^ w.shift.val ∧
      r.val = ⌊weighted wt S (bwOf w.bandwidth_fn relay) pos
        (flagClass (relay.flags.val.testBit 2) (relay.flags.val.testBit 3)) false * S /
          2 ^ w.shift.val⌋₊ ⦄ := by
  apply WP.spec_mono (weight_spec w relay role hs)
  intro r hr
  rw [roleWeight_eq _ _ _ hpos, classIndex_eq, hdir] at hr
  simp only [Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at hr
  have hp := hw.plain (flagClass (relay.flags.val.testBit 2) (relay.flags.val.testBit 3)) pos
  rw [noKind] at hp
  rw [hp] at hr
  refine ⟨hr, ?_⟩
  rw [hr, weighted]
  have hSq : (S : ℚ) ≠ 0 := by exact_mod_cast hS.ne'
  simp only [Bool.false_eq_true, ite_false, mul_one]
  rw [div_mul_cancel₀ _ hSq, ← Nat.floor_div_eq_div (K := ℚ)]
  push_cast
  rfl

/-- A relay with `V2Dir` weighs `⌊bw * ⌊W * Wb / S⌋ / 2^shift⌋`. While `W * Wb` fits in 32 bits,
that is the specification's weighted bandwidth times `S / 2^shift`, less under `1 + bw / 2^shift`.
-/
theorem weight_dir (wt : Option String → Nat) (S : Nat) (hS : 0 < S)
    (w : path.weights.Weights) (hw : Arranged wt S w) (relay : path.relay.Relay)
    (role : path.weights.WeightRole) (pos : Position) (hpos : rolePosition role = some pos)
    (hs : w.shift.val < 64) (hdir : relay.flags.val.testBit 4 = true)
    (hfit : wt (weightName pos (flagClass (relay.flags.val.testBit 2) (relay.flags.val.testBit 3)))
      * wt (some (dirWeightName (flagClass (relay.flags.val.testBit 2)
        (relay.flags.val.testBit 3)))) < 2 ^ 32) :
    path.weights.Weights.weight w relay role ⦃ r =>
      let exact := weighted wt S (bwOf w.bandwidth_fn relay) pos
        (flagClass (relay.flags.val.testBit 2) (relay.flags.val.testBit 3)) true * S /
          2 ^ w.shift.val
      (r.val : ℚ) ≤ exact ∧
      exact < r.val + 1 + (bwOf w.bandwidth_fn relay : ℚ) / 2 ^ w.shift.val ⦄ := by
  apply WP.spec_mono (weight_spec w relay role hs)
  intro r hr
  rw [roleWeight_eq _ _ _ hpos, classIndex_eq, hdir] at hr
  simp only [Bool.toNat_true, Nat.mul_one] at hr
  set cls := flagClass (relay.flags.val.testBit 2) (relay.flags.val.testBit 3)
  have hp := hw.dir cls pos
  rw [noKind] at hp
  rw [hp, Nat.mod_eq_of_lt hfit, Nat.max_eq_left hS] at hr
  set bw := bwOf w.bandwidth_fn relay
  set W := wt (weightName pos cls)
  set Wb := wt (some (dirWeightName cls))
  set D : Nat := 2 ^ w.shift.val
  have hD : (0 : ℚ) < D := by positivity
  have hSq : (0 : ℚ) < S := by exact_mod_cast hS
  have hq1 : ((W * Wb / S : Nat) : ℚ) * S ≤ (W * Wb : Nat) := by
    exact_mod_cast Nat.div_mul_le_self _ _
  have hq2 : ((W * Wb : Nat) : ℚ) < ((W * Wb / S : Nat) + 1 : ℚ) * S := by
    have := Nat.lt_div_mul_add (a := W * Wb) hS
    have : W * Wb < (W * Wb / S + 1) * S := by rw [Nat.add_mul, Nat.one_mul]; exact this
    exact_mod_cast this
  have hr1 : ((r.val : Nat) : ℚ) * D ≤ ((bw * (W * Wb / S) : Nat) : ℚ) := by
    rw [hr]; exact_mod_cast Nat.div_mul_le_self _ _
  have hr2 : ((bw * (W * Wb / S) : Nat) : ℚ) < ((r.val : Nat) + 1 : ℚ) * D := by
    rw [hr]
    have := Nat.lt_div_mul_add (a := bw * (W * Wb / S)) (show 0 < D by positivity)
    have : bw * (W * Wb / S) < (bw * (W * Wb / S) / D + 1) * D := by
      rw [Nat.add_mul, Nat.one_mul]; exact this
    exact_mod_cast this
  have hexact : weighted wt S bw pos cls true * S / D = (bw : ℚ) * W * Wb / S / D := by
    simp only [weighted, ite_true]
    field_simp
    all_goals rfl
  have hDq : ((D : ℕ) : ℚ) = (2 : ℚ) ^ w.shift.val := by simp only [D]; push_cast; rfl
  intro exact
  simp only [exact]
  rw [← hDq, hexact]
  push_cast at hq1 hq2 hr1 hr2
  set q : ℚ := ((W * Wb / S : Nat) : ℚ)
  have hbw : (0 : ℚ) ≤ bw := by positivity
  constructor
  · rw [le_div_iff₀ hD, le_div_iff₀ hSq]
    calc (r.val : ℚ) * D * S ≤ bw * q * S := by nlinarith
      _ ≤ bw * W * Wb := by nlinarith
  · rw [div_lt_iff₀ hD, div_lt_iff₀ hSq]
    calc (bw : ℚ) * W * Wb ≤ bw * ((q + 1) * S) := by nlinarith
      _ = (bw * q + bw) * S := by ring
      _ < ((r.val + 1) * D + bw) * S := by nlinarith
      _ = (r.val + 1 + bw / D) * D * S := by field_simp

/-- `scaled` multiplies in 32 bits and wraps: weights 65536 and `Wxb` 65536 over a scale of 10000
give 0, where the specification's `⌊65536 * 65536 / 10000⌋` is 429496. -/
theorem scaled_wraps :
    path.weights.KindWeights.scaled ⟨65536#u32, 65536#u32, 65536#u32, 65536#u32⟩ 65536#u32
      10000#u32 ⦃ r => r.guard.val = 0 ∧ 65536 * 65536 / 10000 = 429496 ⦄ := by
  apply WP.spec_mono (scaled_spec _ _ _)
  intro r hr
  refine ⟨?_, by norm_num⟩
  rw [hr.1]
  simp

theorem leading_zeros_val (v : Std.U64) :
    (core.num.U64.leading_zeros v).val = if v.val = 0 then 64 else 64 - Nat.log 2 v.val - 1 := by
  have hvb : v.val = v.bv.toNat := rfl
  have hl : (core.num.U64.leading_zeros v).val = BitVec.leadingZeros v.bv % 2 ^ 32 := by
    show (BitVec.ofNat 32 (BitVec.leadingZeros v.bv)).toNat = _
    rw [BitVec.toNat_ofNat]
  rw [hl, BitVec.leadingZeros]
  by_cases h0 : v.bv = 0
  · have : v.val = 0 := by rw [hvb, h0]; rfl
    simp [h0, this]
  · have : v.val ≠ 0 := fun e => h0 (BitVec.eq_of_toNat_eq (by rw [← hvb, e]; rfl))
    simp only [h0, this, ↓reduceIte, ← hvb]
    omega

/-- `bits_upper` is the bit length: zero for zero, else one more than the base-2 logarithm, so
the value is below `2 ^ bits_upper`. -/
theorem bits_upper_spec (v : Std.U64) :
    path.weights.bits_upper v ⦃ n => n.val = (if v.val = 0 then 0 else Nat.log 2 v.val + 1) ∧
      v.val < 2 ^ n.val ⦄ := by
  unfold path.weights.bits_upper
  have hi := leading_zeros_val v
  have hv : v.val < 2 ^ 64 := v.hBounds
  have h64 : (64#u32 : Std.U32).val = 64 := rfl
  simp only [lift, bind_ok]
  step*
  · rw [hi, h64]; split <;> omega
  · rw [hi] at n_post
    by_cases h0 : v.val = 0
    · simp only [h0, ↓reduceIte] at n_post ⊢
      refine ⟨by omega, ?_⟩
      positivity
    · simp only [h0, ↓reduceIte] at n_post ⊢
      have hlog : Nat.log 2 v.val < 64 := Nat.log_lt_of_lt_pow h0 hv
      have hn' : n.val = Nat.log 2 v.val + 1 := by rw [n_post]; omega
      exact ⟨hn', hn' ▸ Nat.lt_pow_succ_log_self (by norm_num) _⟩

end AnonRpcTor.Proofs
