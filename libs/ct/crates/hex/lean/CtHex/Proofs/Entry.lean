/-
Every public function, proven on the extracted code for every input: each returns (no panic, no
overflow, no undefined behavior) the answer its documentation promises, in the terms of the
alphabet in `hexValue` and `hexDigit`. `encode_spec` and the constant-time theorems have one
hypothesis: the slice they index by words spans at most half of `usize::MAX` octets, `isize::MAX`,
as every Rust slice does. It keeps the index arithmetic from overflowing.
-/
import CtHex.Proofs.Text
import Ct.Proofs.Choice

open Aeneas Aeneas.Std Result

namespace ct_hex

/-- Whether an alphabet holds `A` to `F`. -/
def Alphabet.upper : Alphabet → Bool
  | .Either => true
  | .Lower => false

/-- Whether a case writes `A` to `F`. -/
def Case.upper : Case → Bool
  | .Lower => false
  | .Upper => true

@[step] theorem fold_spec (a : Alphabet) : a.fold ⦃ f => f.val = foldMask a.upper ⦄ := by
  cases a <;> simp [Alphabet.fold, Alphabet.upper, foldMask, WP.spec_ok]

@[step] theorem upper_mask_spec (a : Alphabet) :
    a.upper_mask ⦃ u => u.val = upperMask16 a.upper ⦄ := by
  cases a <;> simp [Alphabet.upper_mask, Alphabet.upper, upperMask16, U16.rMax, WP.spec_ok]

@[step] theorem ct_upper_mask_spec (a : Alphabet) :
    a.ct_upper_mask ⦃ u => u.val = upperMask a.upper ⦄ := by
  cases a <;> simp [Alphabet.ct_upper_mask, Alphabet.upper, upperMask, U32.rMax, WP.spec_ok]

@[step] theorem is_upper_spec (c : Case) : c.is_upper ⦃ b => b = c.upper ⦄ := by
  cases c <;> simp [Case.is_upper, Case.upper, WP.spec_ok]

/-- Every octet of `ds` is a digit of the alphabet. -/
def AllDigits (a : Alphabet) (ds : List Std.U8) : Prop := ∀ j < ds.length, InAlphabet a.upper ds j

/-- `i` is the position of the first octet of `ds` outside the alphabet. -/
def FirstInvalid (a : Alphabet) (ds : List Std.U8) (i : Nat) : Prop :=
  i < ds.length ∧ ¬ InAlphabet a.upper ds i ∧ ∀ j < i, InAlphabet a.upper ds j

/-- The low octet of a word below 256 is the word. -/
theorem low_byte (v : Std.U16) (h : v.val < 256) :
    (v.bv.toLEBytes[0]'(by simp [BitVec.toLEBytes_length])).toNat = v.val := by
  unfold BitVec.toLEBytes
  simp only [List.getElem_cons_zero, Nat.ofNat_pos, ↓reduceIte, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt h

/-- `nibble_in`: the digit's value in the alphabet, and `None` for any other octet. -/
@[step] theorem nibble_in_spec (d : Std.U8) (a : Alphabet) :
    nibble_in d a ⦃ r => r.map (·.val) = hexValue a.upper d.val ⦄ := by
  unfold nibble_in
  step as ⟨u, hu⟩
  step as ⟨v, hv⟩
  have hw := pub_digit_word a.upper d
  rw [← hu, ← hv] at hw
  unfold PubDigitWord at hw
  split
  · rename_i hlt
    have hlt' : v.val < 16 := by scalar_tac
    step as ⟨bytes, hbytes⟩
    step as ⟨low, hlow⟩
    have hl : low.val = v.val := by
      have h := low_byte v (by omega)
      rw [hlow]
      simp only [hbytes, List.getElem_map]
      exact h
    split at hw
    · rename_i n hn
      simp [hn, hl, hw]
    · omega
  · rename_i hge
    have hge' : 16 ≤ v.val := by scalar_tac
    rw [WP.spec_ok]
    split at hw
    · rename_i n hn
      have := hexValue_lt _ _ _ hn
      omega
    · rename_i hn; simp [hn]

/-- `nibble`: the value of a digit of either case. -/
theorem nibble_spec (d : Std.U8) : nibble d ⦃ r => r.map (·.val) = hexValue true d.val ⦄ :=
  nibble_in_spec d .Either

/-- `digit`: the digit of the low four bits. -/
theorem digit_spec (n : Std.U8) (c : Case) :
    digit n c ⦃ d => d.val = hexDigit c.upper (n.val % 16) ⦄ := by
  unfold digit
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨b, hb⟩
  have h15 : i.val = n.val % 16 := by
    rw [hi, UScalar.val_and]; exact and_15 _
  have hi1' : i1.val = n.val % 16 := by
    rw [hi1, UScalar.cast_val_eq, h15, UScalarTy.U16_numBits_eq]
    exact Nat.mod_eq_of_lt (by omega)
  step with digit_of_spec i1 b (by omega) as ⟨d, hd⟩
  rw [hd, hb, hi1']

/-- `is_hex`: whether every octet is a digit of the alphabet. -/
theorem is_hex_spec (ds : Slice Std.U8) (a : Alphabet) :
    is_hex ds a ⦃ r => r = true ↔ AllDigits a ds.val ⦄ := by
  unfold is_hex
  step as ⟨f, hf⟩
  apply WP.spec_bind (scan_correct ds a.upper f hf)
  intro r ⟨_, hr⟩
  rw [WP.spec_ok, decide_eq_true_iff]
  have : r = 0#u8 ↔ r.val = 0 := by constructor <;> intro h <;> scalar_tac
  rw [this, hr]
  rfl

/-- `first_outside`: the position of the first octet outside the alphabet, or the length. -/
theorem first_outside_spec (ds : Slice Std.U8) (a : Alphabet) (u : Std.U16)
    (hu : u.val = upperMask16 a.upper) :
    kernel.first_outside ds u ⦃ i =>
      FirstInvalid a ds.val i.val ∨ (i.val = ds.length ∧ AllDigits a ds.val) ⦄ := by
  unfold kernel.first_outside kernel.first_outside_loop
  apply loop.spec_decr_nat
    (fun (p : Std.Usize) => ds.length - p.val)
    (fun p => p.val ≤ ds.length ∧ ∀ j < p.val, InAlphabet a.upper ds.val j)
  · rintro idx ⟨hidx, hk⟩
    unfold kernel.first_outside_loop.body
    dsimp only
    split
    · rename_i hlt
      have hlt' : idx.val < ds.val.length := by scalar_tac
      step as ⟨d, hd⟩
      step as ⟨v, hv⟩
      have hd' : d = ds.val[idx.val]! := by rw [hd, getElem!_pos ds.val _ hlt']
      have hw := pub_digit_word a.upper d
      rw [← hu, ← hv] at hw
      unfold PubDigitWord at hw
      split
      · rename_i hge
        have hge' : 256 ≤ v.val := by simp only [kernel.INVALID] at hge; scalar_tac
        rw [WP.spec_ok]
        left
        refine ⟨hlt', ?_, hk⟩
        unfold InAlphabet
        rw [← hd']
        split at hw
        · rename_i n hn; have := hexValue_lt _ _ _ hn; omega
        · rename_i hn; simp [hn]
      · rename_i hge
        have hge' : v.val < 256 := by simp only [kernel.INVALID] at hge; scalar_tac
        step as ⟨idx1, hidx1⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : j < idx.val + 1) with h | rfl
        · exact hk j h
        · unfold InAlphabet
          rw [← hd']
          split at hw
          · rename_i n hn; simp [hn]
          · omega
    · rename_i hge
      rw [WP.spec_ok]
      right
      have he : idx.val = ds.length := by scalar_tac
      exact ⟨he, fun j hj => hk j (by rw [he]; exact hj)⟩
  · exact ⟨by simp, fun j hj => by simp at hj⟩

/-- `first_invalid` names the first octet outside the alphabet of an input that has one. -/
theorem first_invalid_spec (ds : Slice Std.U8) (a : Alphabet) (h : ¬ AllDigits a ds.val) :
    first_invalid ds a ⦃ e => ∃ i, e = .InvalidDigit i ∧ FirstInvalid a ds.val i.val ⦄ := by
  unfold first_invalid
  step as ⟨u, hu⟩
  apply WP.spec_bind (first_outside_spec ds a u hu)
  rintro i (hi | ⟨_, hi⟩)
  · have := hi.1
    step*
  · exact absurd hi h

/-- The error of two lengths that don't fit: an odd number of digits first. -/
def pairsError (digits bytes : Nat) : Option Error :=
  if digits % 2 = 1 then some .OddLength
  else if digits ≠ 2 * bytes then some .Length
  else none

theorem check_pairs_eq (digits bytes : Std.Usize) :
    check_pairs digits bytes ⦃ r =>
      r = match pairsError digits.val bytes.val with | some e => .Err e | none => .Ok () ⦄ := by
  apply WP.spec_mono (check_pairs_spec digits bytes)
  rintro r ⟨h1, h2, h3⟩
  unfold pairsError
  split_ifs with ho hl
  · exact h2.mpr ho
  · rcases h3 with h | h | h
    · exact absurd (h1.mp h) hl
    · exact absurd (h2.mp h) ho
    · exact h
  · exact h1.mpr (not_not.mp hl)

/-- What a decode of `ds` into `out` returns. Lengths that don't fit are refused and leave `out`.
Digits of the alphabet give their bytes. Any other input is refused with the position of its first
octet outside the alphabet, and `out` is zeroed. -/
def DecodeResult (a : Alphabet) (ds out : List Std.U8) (r : core.result.Result Unit Error)
    (o : List Std.U8) : Prop :=
  match pairsError ds.length out.length with
  | some e => r = .Err e ∧ o = out
  | none => o.length = out.length ∧
      ((AllDigits a ds ∧ r = .Ok () ∧ Decodes a.upper ds o) ∨
       ∃ i, FirstInvalid a ds i.val ∧ r = .Err (.InvalidDigit i) ∧
        o = List.replicate out.length 0#u8)

theorem fill_zero_spec (s : Slice Std.U8) :
    core.slice.Slice.fill core.clone.CloneU8 s 0#u8 ⦃ r => r.val = List.replicate s.length 0#u8 ⦄ := by
  apply WP.spec_mono (core.slice.Slice.fill.spec core.clone.CloneU8 s 0#u8 (by simp [WP.spec_ok]))
  rintro r ⟨_, h⟩
  exact h

/-- The error branch every decode ends in: the output zeroed and the first bad digit named. -/
theorem refuse_spec (ds o : Slice Std.U8) (a : Alphabet) (hnot : ¬ AllDigits a ds.val) :
    (do
      let out ← core.slice.Slice.fill core.clone.CloneU8 o 0#u8
      let e ← first_invalid ds a
      ok ((core.result.Result.Err e : core.result.Result Unit Error), out)) ⦃ r =>
      ∃ i, FirstInvalid a ds.val i.val ∧ r.1 = .Err (.InvalidDigit i) ∧
        r.2.val = List.replicate o.length 0#u8 ⦄ := by
  apply WP.spec_bind (fill_zero_spec o)
  intro o' ho'
  apply WP.spec_bind (first_invalid_spec ds a hnot)
  rintro e ⟨i, rfl, hi⟩
  exact (WP.spec_ok _).mpr ⟨i, hi, rfl, ho'⟩

/-- `decode_to_slice`. -/
theorem decode_to_slice_spec (ds out : Slice Std.U8) (a : Alphabet) :
    decode_to_slice ds out a ⦃ r => DecodeResult a ds.val out.val r.1 r.2.val ⦄ := by
  unfold decode_to_slice
  dsimp only
  apply WP.spec_bind (check_pairs_eq (Slice.len ds) (Slice.len out))
  rintro r hr
  simp only [Slice.len_val] at hr
  unfold DecodeResult
  cases he : pairsError ds.val.length out.val.length with
  | some e =>
    simp only [Slice.length, he] at hr
    subst hr
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok]
  | none =>
    simp only [Slice.length, he] at hr
    subst hr
    have hlen : ds.length = 2 * out.length := by
      unfold pairsError at he
      split_ifs at he with h1 h2
      simpa [Slice.length] using h2
    simp only [core.result.Result.Insts.CoreOpsTry.branch]
    step as ⟨f, hf⟩
    apply WP.spec_bind (decode_pairs_correct ds out a.upper f hf hlen)
    rintro ⟨fl, o⟩ ⟨hl, _, hz, hd⟩
    simp only at hl hz hd
    show (if fl = 0#u8 then _ else _) ⦃ _ ⦄
    split
    · rename_i h0
      have hall := hz.mp (by rw [h0]; rfl)
      exact (WP.spec_ok _).mpr ⟨hl, .inl ⟨hall, rfl, hd hall⟩⟩
    · rename_i h0
      have hnot : ¬ AllDigits a ds.val := fun h => h0 (by have := hz.mpr h; scalar_tac)
      apply WP.spec_mono (refuse_spec ds o a hnot)
      rintro ⟨r, o'⟩ ⟨i, hi, hr, ho'⟩
      simp only at hr ho'
      have ho'' : o'.val = List.replicate out.val.length 0#u8 := by rw [ho', hl]
      exact ⟨by rw [ho'', List.length_replicate], .inr ⟨i, hi, hr, ho''⟩⟩

/-- The rest of a block after a step that returns `x`. -/
theorem ok_bind {α β : Type} (x : α) {f : α → Result β} {p : WP.Post β} (h : f x ⦃ p ⦄) :
    (do let y ← ok x; f y) ⦃ p ⦄ :=
  WP.spec_bind (Pₘ := (· = x)) ((WP.spec_ok x).mpr rfl) (fun _ hy => hy ▸ h)

/-- `?` on a value goes on with it. -/
theorem branch_ok {T E β : Type} (v : T)
    {f : core.ops.control_flow.ControlFlow (core.result.Result Never E) T → Result β}
    {p : WP.Post β} (h : f (.Continue v) ⦃ p ⦄) :
    (do let y ← core.result.Result.Insts.CoreOpsTry.branch (.Ok v); f y) ⦃ p ⦄ := ok_bind _ h

/-- `?` on an error returns it. -/
theorem branch_err {T E β : Type} (e : E)
    {f : core.ops.control_flow.ControlFlow (core.result.Result Never E) T → Result β}
    {p : WP.Post β} (h : f (.Break (.Err e)) ⦃ p ⦄) :
    (do let y ← core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result T E)
        f y) ⦃ p ⦄ := ok_bind _ h

/-- The error `?` returns, under the identity conversion. -/
theorem residual_err (T : Type) {E β : Type} (e : E) {f : core.result.Result T E → Result β}
    {p : WP.Post β} (h : f (.Err e) ⦃ p ⦄) :
    (do let y ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
          (core.convert.FromSame E) (.Err e)
        f y) ⦃ p ⦄ := by
  have hr : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame E) (.Err e) = ok (.Err e) := by
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rw [hr]
  exact ok_bind _ h

theorem residual_ok_err (T : Type) {E : Type} (e : E) {p : WP.Post (core.result.Result T E)}
    (h : p (.Err e)) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame E) (.Err e) ⦃ p ⦄ := by
  simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok]
    using h

/-- The digits with the leading `0` an odd count of them is read with. -/
def padded (ds : List Std.U8) : List Std.U8 := if ds.length % 2 = 1 then 48#u8 :: ds else ds

/-- What a padded decode returns: `DecodeResult` for the padded digits, where a count that does not
fit is one error and a position counts in the digits given. -/
def PaddedResult (a : Alphabet) (ds out : List Std.U8) (r : core.result.Result Unit Error)
    (o : List Std.U8) : Prop :=
  if out.length ≠ (ds.length + 1) / 2 then r = .Err .Length ∧ o = out
  else o.length = out.length ∧
    ((AllDigits a ds ∧ r = .Ok () ∧ Decodes a.upper (padded ds) o) ∨
     ∃ i, FirstInvalid a ds i.val ∧ r = .Err (.InvalidDigit i) ∧
      o = List.replicate out.length 0#u8)

theorem all_digits_cons (a : Alphabet) (d : Std.U8) (ds : List Std.U8) :
    AllDigits a (d :: ds) ↔ (hexValue a.upper d.val).isSome ∧ AllDigits a ds := by
  unfold AllDigits InAlphabet
  constructor
  · intro h
    refine ⟨by simpa using h 0 (by simp), fun j hj => ?_⟩
    simpa using h (j + 1) (by simpa using hj)
  · rintro ⟨h0, h⟩ j hj
    cases j with
    | zero => simpa using h0
    | succ j => simpa using h j (by simpa using hj)

/-- A lone digit `d` under a leading `0`, then whole pairs. -/
theorem decodes_lead (upper : Bool) (d b : Std.U8) (n : Nat) (ds bytes : List Std.U8)
    (hd : hexValue upper d.val = some n) (hb : b.val = n) (h : Decodes upper ds bytes) :
    Decodes upper (48#u8 :: d :: ds) (b :: bytes) := by
  have hn := hexValue_lt _ _ _ hd
  intro k hk
  cases k with
  | zero =>
    simp only [Nat.mul_zero, List.getElem!_cons_zero, Nat.zero_add, List.getElem!_cons_succ, hb, hd]
    refine ⟨?_, ?_⟩
    · rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by omega)]
      rfl
    · rw [and_15, Nat.mod_eq_of_lt hn]
  | succ k =>
    have := h k (by simpa using hk)
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
    simpa using this

/-- The odd digit: its value leads the output, and the rest of the digits are pairs. -/
theorem lead_spec (first pairs out : Slice Std.U8) (f d : Std.U8) (hfirst : first.val = [d])
    (hol : 1 ≤ out.length) :
    (do
      let ((lead, rest1), split_at_mut_back) ← core.slice.Slice.split_at_mut out 1#usize
      let i5 ← Slice.index_usize first 0#usize
      let i6 ← kernel.accepted_value i5
      let (_, index_mut_back) ← Slice.index_mut_usize lead 0#usize
      let i7 ← kernel.outside i5 f
      ok (i7, pairs, rest1, fun s => split_at_mut_back (index_mut_back i6, s)))
    ⦃ (r : Std.U8 × Slice Std.U8 × Slice Std.U8 × (Slice Std.U8 → Slice Std.U8)) =>
      r.1.val = obNat d.val f.val ∧ r.2.1 = pairs ∧ r.2.2.1.length = out.length - 1 ∧
      ∀ s : Slice Std.U8, s.length = out.length - 1 →
        ∃ b : Std.U8, b.val = avNat d.val ∧ (r.2.2.2 s).val = b :: s.val ⦄ := by
  apply WP.spec_bind (core.slice.Slice.split_at_mut.spec out 1#usize (by simpa using hol))
  rintro ⟨⟨lead, rest⟩, back⟩ ⟨hleadl, hrestl, _, _, hback⟩
  simp only at hleadl hrestl hback
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  step as ⟨x, leadBack, _, hlead⟩
  step as ⟨i7, hi7⟩
  have hd : i5 = d := by rw [hi5]; simp [hfirst]
  subst hd hlead
  refine ⟨hi7, hrestl, fun s hs => ⟨i6, hi6, ?_⟩⟩
  rw [(hback _ s (by simpa using hleadl) hs).1]
  obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp (show lead.val.length = 1 from hleadl)
  simp [hc]

/-- `decode_padded_to_slice`. -/
theorem decode_padded_to_slice_spec (ds out : Slice Std.U8) (a : Alphabet) :
    decode_padded_to_slice ds out a ⦃ r => PaddedResult a ds.val out.val r.1 r.2.val ⦄ := by
  unfold decode_padded_to_slice PaddedResult core.num.Usize.div_ceil
  dsimp only
  apply WP.spec_bind (UScalar.div_ceil.spec (Slice.len ds) 2#usize (by simp))
  intro half hhalf
  rw [Nat.ceilDiv_eq_add_pred_div] at hhalf
  simp only [Slice.len_val] at hhalf
  have hhalf' : half.val = (ds.val.length + 1) / 2 := by
    rw [hhalf]; simp [Slice.length]
  split
  · rename_i hne
    have hne' : out.val.length ≠ (ds.val.length + 1) / 2 := by
      rw [← hhalf']; intro h; simp at hne; apply hne; scalar_tac
    simp [hne', WP.spec_ok]
  · rename_i hne
    have he' : out.val.length = (ds.val.length + 1) / 2 := by
      rw [← hhalf']; simp at hne; rw [← hne]
    simp only [he', ne_eq, not_true_eq_false, ↓reduceIte]
    step as ⟨f, hf⟩
    step as ⟨i4, hi4⟩
    split
    · rename_i hodd
      have hodd' : ds.val.length % 2 = 1 := by
        have : i4.val = 1 := by rw [hodd]; rfl
        simpa [hi4, Slice.length] using this
      obtain ⟨d, tl, hds⟩ : ∃ d tl, ds.val = d :: tl := by
        cases h : ds.val with
        | nil => simp [h] at hodd'
        | cons d tl => exact ⟨d, tl, rfl⟩
      have htl : tl.length + 1 = ds.val.length := by simp [hds]
      have hol : 1 ≤ out.length := by simp only [Slice.length]; omega
      step as ⟨first, _, _, hfirst, hpairs⟩
      obtain ⟨first, pairs⟩ := first
      simp only [hds, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
        at hfirst hpairs
      apply WP.spec_bind (lead_spec first pairs out f d hfirst hol)
      rintro ⟨head, pairs', rest, back⟩ ⟨hhead, hp, hrl, hback⟩
      simp only at hhead hp hrl hback
      subst hp
      have hpl : pairs'.length = tl.length := by simp [Slice.length, hpairs]
      apply WP.spec_bind (decode_pairs_correct pairs' rest a.upper f hf (by
        rw [hpl, hrl]; simp only [Slice.length]; omega))
      rintro ⟨fl, o⟩ ⟨hl, hle, hz, hd⟩
      simp only at hl hle hz hd
      obtain ⟨b, hb, hbo⟩ := hback o (by rw [hl, hrl])
      have hall : AllDigits a ds.val ↔ head ||| fl = 0#u8 := by
        have hob := ob_table a.upper d.val d.hBounds
        rw [← hf, ← hhead] at hob
        have hor : (head ||| fl = 0#u8) ↔ (head.val = 0 ∧ fl.val = 0) := by
          rw [← Nat.or_eq_zero_iff, ← UScalar.val_or]
          constructor
          · intro h; rw [h]; rfl
          · intro h; exact UScalar.eq_of_val_eq h
        rw [hor, hz, hds, all_digits_cons, hpl, hpairs, hob]
        unfold AllDigits
        refine and_congr ?_ Iff.rfl
        split_ifs with h
        · exact ⟨fun _ => rfl, fun _ => h⟩
        · exact ⟨fun h' => absurd h' h, fun h' => absurd h' (by decide)⟩
      have hbol : (back o).val.length = (ds.val.length + 1) / 2 := by
        rw [hbo, ← he']
        simp only [List.length_cons]
        have : o.val.length = out.val.length - 1 := by rw [← hrl, ← hl]
        simp only [Slice.length] at hol
        omega
      refine ok_bind (head ||| fl) ?_
      split
      · rename_i h0
        have hds' := hall.mpr h0
        refine (WP.spec_ok _).mpr ⟨hbol, .inl ⟨hds', rfl, ?_⟩⟩
        rw [hds, all_digits_cons] at hds'
        obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hds'.1
        have hdec := hd (by rw [hpl, hpairs]; exact hds'.2)
        rw [hpairs] at hdec
        simp only [padded, hbo, hds]
        have : (d :: tl).length % 2 = 1 := by rw [← hds]; exact hodd'
        simp only [this, ↓reduceIte]
        exact decodes_lead a.upper d b n tl o.val hn
          (by rw [hb]; exact av_table a.upper d.val d.hBounds n hn) hdec
      · rename_i h0
        apply WP.spec_mono (refuse_spec ds (back o) a fun h => h0 (hall.mp h))
        rintro ⟨r, o'⟩ ⟨i, hi, hr, ho'⟩
        simp only at hr ho'
        rw [show (back o).length = (ds.val.length + 1) / 2 from hbol] at ho'
        exact ⟨by rw [ho', List.length_replicate], .inr ⟨i, hi, hr, ho'⟩⟩
    · rename_i hodd
      have hodd' : ds.val.length % 2 = 0 := by
        have : i4.val ≠ 1 := by intro h; apply hodd; scalar_tac
        simp only [hi4, Slice.len_val, Slice.length] at this
        omega
      refine ok_bind ((0#u8, ds, out, fun s => s) :
        Std.U8 × Slice Std.U8 × Slice Std.U8 × (Slice Std.U8 → Slice Std.U8)) ?_
      apply WP.spec_bind (decode_pairs_correct ds out a.upper f hf (by
        simp only [Slice.length]; omega))
      rintro ⟨fl, o⟩ ⟨hl, _, hz, hd⟩
      have h0l : (0#u8 ||| fl) = fl := by apply UScalar.eq_of_val_eq; simp
      show (do
        let i6 ← ok (0#u8 ||| fl)
        if i6 = 0#u8 then _ else _) ⦃ _ ⦄
      rw [h0l]
      refine ok_bind fl ?_
      split
      · rename_i h0
        have hall := hz.mp (by rw [h0]; rfl)
        exact (WP.spec_ok _).mpr ⟨by rw [← he']; exact hl, .inl ⟨hall, rfl, by
          simpa [padded, hodd'] using hd hall⟩⟩
      · rename_i h0
        have hnot : ¬ AllDigits a ds.val := fun h => h0 (by have := hz.mpr h; scalar_tac)
        apply WP.spec_mono (refuse_spec ds o a hnot)
        rintro ⟨r, o'⟩ ⟨i, hi, hr, ho'⟩
        simp only at hr ho'
        have hol : o.length = (ds.val.length + 1) / 2 := by rw [hl]; exact he'
        rw [hol] at ho'
        exact ⟨by rw [ho', List.length_replicate], .inr ⟨i, hi, hr, ho'⟩⟩

/-- What a decode that returns its bytes returns for `ds` as `n` bytes: the bytes of digits of the
alphabet, or the error of lengths that don't fit or of the first octet outside the alphabet. -/
def DecodeValue (a : Alphabet) (ds : List Std.U8) (n : Nat) :
    core.result.Result (List Std.U8) Error → Prop
  | .Ok bytes => ds.length = 2 * n ∧ bytes.length = n ∧ AllDigits a ds ∧ Decodes a.upper ds bytes
  | .Err e => pairsError ds.length n = some e ∨
      (ds.length = 2 * n ∧ ∃ i, e = .InvalidDigit i ∧ FirstInvalid a ds i.val)

theorem pairsError_none (n m : Nat) (h : pairsError n m = none) : n = 2 * m := by
  unfold pairsError at h
  split_ifs at h with h1 h2
  exact not_not.mp h2

/-- The two outcomes of `decode_to_slice`, as a decode that returns its bytes reads them. -/
theorem decode_value (a : Alphabet) (ds out o : List Std.U8) (r : core.result.Result Unit Error)
    (h : DecodeResult a ds out r o) :
    DecodeValue a ds out.length
      (match r with
      | .Ok _ => .Ok o
      | .Err e => .Err e) := by
  unfold DecodeResult at h
  cases hp : pairsError ds.length out.length with
  | some e =>
    simp only [hp] at h
    obtain ⟨rfl, _⟩ := h
    exact .inl hp
  | none =>
    simp only [hp] at h
    have hl := pairsError_none _ _ hp
    rcases h with ⟨hol, ⟨hall, rfl, hd⟩ | ⟨i, hi, rfl, _⟩⟩
    · exact ⟨hl, hol, hall, hd⟩
    · exact .inr ⟨hl, i, rfl, hi⟩

/-- `decode_array`. -/
theorem decode_array_spec (N : Std.Usize) (ds : Slice Std.U8) (a : Alphabet) :
    decode_array N ds a ⦃ r =>
      match r with
      | .Ok v => DecodeValue a ds.val N.val (.Ok v.val)
      | .Err e => DecodeValue a ds.val N.val (.Err e) ⦄ := by
  unfold decode_array
  dsimp only
  apply WP.spec_bind ((WP.spec_ok (p := (· = Array.to_slice_mut (Array.repeat N 0#u8))) _).mpr rfl)
  rintro _ rfl
  apply WP.spec_bind (decode_to_slice_spec ds (Array.to_slice (Array.repeat N 0#u8)) a)
  rintro ⟨r, s⟩ hr
  have hv := decode_value _ _ _ _ _ hr
  have hN : (Array.to_slice (Array.repeat N 0#u8)).val.length = N.val := by simp
  simp only [hN] at hv
  cases r with
  | Ok u =>
    have hs : (Array.from_slice (Array.repeat N 0#u8) s).val = s.val := by
      simp [Array.from_slice, hv.2.1]
    refine branch_ok u ((WP.spec_ok _).mpr ?_)
    show DecodeValue a ds.val N.val (.Ok (Array.from_slice (Array.repeat N 0#u8) s).val)
    rw [hs]
    exact hv
  | Err e => exact branch_err e (residual_ok_err _ e hv)

/-- `decode`: every even count of digits fits, so `Length` never comes back. -/
theorem decode_spec (ds : Slice Std.U8) (a : Alphabet) :
    decode ds a ⦃ r =>
      match r with
      | .Ok v => DecodeValue a ds.val (ds.length / 2) (.Ok v.val)
      | .Err e => DecodeValue a ds.val (ds.length / 2) (.Err e) ⦄ := by
  unfold decode
  dsimp only
  step as ⟨i1, hi1⟩
  split
  · rename_i hodd
    have : ds.val.length % 2 = 1 := by
      have : i1.val = 1 := by rw [hodd]; rfl
      simpa [hi1, Slice.length] using this
    rw [WP.spec_ok]
    left
    simp [pairsError, this]
  · rename_i hodd
    step as ⟨i3, hi3⟩
    step as ⟨v, hv, hvl⟩
    apply WP.spec_bind ((WP.spec_ok (p := (· = alloc.vec.Vec.deref_mut v)) _).mpr rfl)
    rintro _ rfl
    apply WP.spec_bind (decode_to_slice_spec ds v.slice a)
    rintro ⟨r, s⟩ hr
    have hv' := decode_value _ _ _ _ _ hr
    have hN : v.slice.val.length = ds.length / 2 := by
      have : v.slice.val.length = i3.val := hvl
      rw [this, hi3]; simp
    simp only [hN] at hv'
    cases r with
    | Ok u => exact branch_ok u ((WP.spec_ok _).mpr hv')
    | Err e => exact branch_err e (residual_ok_err _ e hv')

/-- What an encode into `out` returns: `Length` for any length but two digits per byte, with `out`
left as it was, and otherwise the digits of every byte. -/
def EncodeResult {T : Type} (c : Case) (bytes out : List Std.U8) (value : List Std.U8 → T → Prop)
    (r : core.result.Result T Error) (o : List Std.U8) : Prop :=
  if out.length = 2 * bytes.length then ∃ t, r = .Ok t ∧ value o t ∧ Encodes c.upper bytes o
  else r = .Err .Length ∧ o = out

/-- `encode_to_str`: the text it returns is the digits it wrote. -/
theorem encode_to_str_spec (bytes out : Slice Std.U8) (c : Case) :
    encode_to_str bytes out c ⦃ r =>
      EncodeResult (T := Slice Std.U8) c bytes.val out.val (fun o t => t.val = o) r.1 r.2.val ⦄ := by
  unfold encode_to_str EncodeResult
  dsimp only
  apply WP.spec_bind (check_digits_spec (Slice.len bytes) (Slice.len out))
  rintro r ⟨hok, hr⟩
  simp only [Slice.len_val, Slice.length] at hok
  split_ifs with hlen
  · obtain rfl := hok.mpr hlen
    refine branch_ok () ?_
    dsimp only
    step as ⟨b, hb⟩
    apply WP.spec_bind (encode_pairs_spec bytes out b hlen)
    intro o ho
    apply WP.spec_bind (digits_text_spec b bytes.val o ho)
    rintro s rfl
    exact (WP.spec_ok _).mpr ⟨s, rfl, rfl, hb ▸ ho⟩
  · obtain rfl : r = .Err .Length := hr.resolve_left fun h => hlen (hok.mp h)
    exact branch_err Error.Length (residual_err _ Error.Length
      ((WP.spec_ok _).mpr ⟨rfl, rfl⟩))

/-- `ct_encode_to_slice` writes what `encode_to_str` writes. -/
theorem ct_encode_to_slice_spec (bytes out : Slice Std.U8) (c : Case)
    (hmax : out.length ≤ Usize.max / 2) :
    ct_encode_to_slice bytes out c ⦃ r =>
      EncodeResult c bytes.val out.val (fun _ _ => True) r.1 r.2.val ⦄ := by
  unfold ct_encode_to_slice EncodeResult
  dsimp only
  apply WP.spec_bind (check_digits_spec (Slice.len bytes) (Slice.len out))
  rintro r ⟨hok, hr⟩
  simp only [Slice.len_val, Slice.length] at hok
  split_ifs with hlen
  · obtain rfl := hok.mpr hlen
    refine branch_ok () ?_
    dsimp only
    step as ⟨b, hb⟩
    apply WP.spec_bind (ct_encode_pairs_spec bytes out b hlen hmax)
    intro o ho
    exact (WP.spec_ok _).mpr ⟨(), rfl, hb ▸ ho⟩
  · obtain rfl : r = .Err .Length := hr.resolve_left fun h => hlen (hok.mp h)
    exact branch_err Error.Length (residual_err _ Error.Length
      ((WP.spec_ok _).mpr ⟨rfl, rfl⟩))

/-- `ct_encode_to_str`: the text it returns is the digits `ct_encode_to_slice` wrote. -/
theorem ct_encode_to_str_spec (bytes out : Slice Std.U8) (c : Case)
    (hmax : out.length ≤ Usize.max / 2) :
    ct_encode_to_str bytes out c ⦃ r =>
      EncodeResult (T := Slice Std.U8) c bytes.val out.val (fun o t => t.val = o) r.1 r.2.val ⦄ := by
  unfold ct_encode_to_str
  apply WP.spec_bind (ct_encode_to_slice_spec bytes out c hmax)
  rintro ⟨r, o⟩ h
  unfold EncodeResult at h ⊢
  split_ifs at h ⊢ with hlen
  · obtain ⟨⟨⟩, rfl, _, ho⟩ := h
    refine branch_ok () ?_
    dsimp only
    apply WP.spec_bind (digits_text_spec c.upper bytes.val o ho)
    rintro s rfl
    exact (WP.spec_ok _).mpr ⟨s, rfl, rfl, ho⟩
  · obtain ⟨rfl, ho⟩ := h
    exact branch_err Error.Length (residual_err _ Error.Length
      ((WP.spec_ok _).mpr ⟨rfl, ho⟩))

/-- `encode`: a string whose octets are the digits of every byte. `hfit` holds for every Rust
slice, which spans at most `isize::MAX` octets. -/
theorem encode_spec (bytes : Slice Std.U8) (c : Case) (hfit : 2 * bytes.length ≤ Usize.max) :
    encode bytes c ⦃ s => Encodes c.upper bytes.val (textOctets s) ⦄ := by
  unfold encode
  dsimp only
  have hfit' : (2#usize).val * (Slice.len bytes).val ≤ Usize.max := by simpa using hfit
  step as ⟨n, hn⟩
  step as ⟨v, hv, hvl⟩
  apply WP.spec_bind ((WP.spec_ok (p := (· = alloc.vec.Vec.deref_mut v)) _).mpr rfl)
  rintro _ rfl
  apply WP.spec_bind (is_upper_spec c)
  intro b hb
  have hlen : v.slice.length = 2 * bytes.length := by
    have : v.slice.length = n.val := hvl
    rw [this, hn]; simp
  apply WP.spec_bind (encode_pairs_spec bytes v.slice b hlen)
  intro o ho
  have hvalid := ascii_valid o.val (encodes_ascii b bytes.val o.val ho)
  have htext : alloc.string.String.from_utf8 { v with slice := o } =
      ok (.Ok (.ofByteArray (octets o.val) hvalid)) := by
    unfold alloc.string.String.from_utf8
    exact dite_eq_left (ByteArray.validateUTF8_eq_true_iff.mpr hvalid)
  apply WP.spec_bind (Pₘ := fun t => t = .Ok (.ofByteArray (octets o.val) hvalid))
  · exact htext ▸ (WP.spec_ok _).mpr rfl
  rintro _ rfl
  refine ok_bind true ?_
  apply WP.spec_bind (Pₘ := fun _ => True)
  · simp [massert, WP.spec_ok]
  rintro _ _
  refine (WP.spec_ok (String.ofByteArray (octets o.val) hvalid)).mpr ?_
  rw [textOctets_ofByteArray]
  exact hb ▸ ho

/-- `ct_decode_to_slice`: the lengths of `decode_to_slice`, and otherwise a `Choice` that is true
exactly when every digit is in the alphabet, with the bytes under true and zeros under false. -/
theorem ct_decode_to_slice_spec (ds out : Slice Std.U8) (a : Alphabet)
    (hmax : ds.length ≤ Usize.max / 2) :
    ct_decode_to_slice ds out a ⦃ r =>
      match pairsError ds.length out.length with
      | some e => r.1 = .Err e ∧ r.2 = out
      | none => ∃ c good, r.1 = .Ok c ∧ ct_choice.IsChoice c good ∧
          (good = true ↔ AllDigits a ds.val) ∧ r.2.length = out.length ∧
          if good then Decodes a.upper ds.val r.2.val
          else r.2.val = List.replicate out.length 0#u8 ⦄ := by
  unfold ct_decode_to_slice
  dsimp only
  apply WP.spec_bind (check_pairs_eq (Slice.len ds) (Slice.len out))
  intro r hr
  simp only [Slice.len_val] at hr
  cases he : pairsError ds.length out.length with
  | some e =>
    rw [he] at hr
    subst hr
    exact branch_err e (residual_err _ e ((WP.spec_ok _).mpr ⟨rfl, rfl⟩))
  | none =>
    rw [he] at hr
    subst hr
    have hlen := pairsError_none _ _ he
    refine branch_ok () ?_
    dsimp only
    step as ⟨u, hu⟩
    apply WP.spec_bind (ct_decode_pairs_correct ds out a.upper u hu hlen hmax)
    rintro ⟨fl, o⟩ ⟨hl, hlt, hz, hd⟩
    simp only at hl hlt hz hd
    step as ⟨refused, hrefused⟩
    have hr1 : refused.val ≤ 1 := by
      rw [hrefused, Nat.shiftRight_eq_div_pow]; scalar_tac
    have hgood : refused.val = 0 ↔ AllDigits a ds.val := by rw [hrefused]; exact hz
    refine ok_bind (core.num.U32.wrapping_sub refused 1#u32) ?_
    apply WP.spec_bind (mask_bytes_spec o (core.num.U32.wrapping_sub refused 1#u32))
    rintro o' ⟨hol, ho'⟩
    apply WP.spec_bind (lift_from_u64_u32 refused)
    intro w hw
    apply WP.spec_bind (ct_choice.from_zero_spec w)
    intro c hc
    refine (WP.spec_ok _).mpr ⟨c, _, rfl, hc, ?_, by rw [hol, hl], ?_⟩
    · rw [beq_iff_eq, hw]; exact hgood
    have hkeep : (core.num.U32.wrapping_sub refused 1#u32).val =
        if refused.val = 0 then 4294967295 else 0 := by
      have hs : UScalar.size .U32 = 4294967296 := by simp [u32_size]
      rw [core.num.U32.wrapping_sub_val_eq, hs, show (1#u32).val = 1 from rfl]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr1 with h | h <;> simp [h]
    rw [hkeep] at ho'
    have hlen' : o'.val.length = o.val.length := hol
    split_ifs with hg
    · have h0 : refused.val = 0 := by rw [beq_iff_eq, hw] at hg; exact hg
      rw [h0] at ho'
      have : o'.val = o.val := by
        apply List.ext_getElem hlen'
        intro k h1 h2
        have h3 := ho' k h2
        simp only [↓reduceIte, mask_keep] at h3
        rw [getElem!_pos o'.val k h1, getElem!_pos o.val k h2] at h3
        exact UScalar.eq_of_val_eq h3
      rw [this]
      exact hd (hgood.mp h0)
    · have h0 : refused.val ≠ 0 := by rw [beq_iff_eq, hw] at hg; exact hg
      apply List.ext_getElem
      · rw [List.length_replicate]; exact hlen'.trans hl
      · intro k h1 h2
        have h3 := ho' k (by show k < o.val.length; rw [← hlen']; exact h1)
        simp only [h0, ↓reduceIte, mask_clear] at h3
        rw [getElem!_pos o'.val k h1] at h3
        rw [List.getElem_replicate]
        exact UScalar.eq_of_val_eq h3

end ct_hex
