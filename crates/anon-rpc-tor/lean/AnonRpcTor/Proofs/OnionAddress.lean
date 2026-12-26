import AnonRpcTor.Funs
import AnonRpcTor.Spec.OnionAddress
import AnonRpcTor.Proofs.Octets

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Proofs.OnionAddress

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

open AnonRpcTor.Spec AnonRpcTor.Spec.OnionAddress AnonRpcTor.Proofs

theorem exists_ok_of_spec {α : Type} {x : Result α} {p : α → Prop} (h : x ⦃ p ⦄) :
    ∃ v, x = ok v ∧ p v := by
  cases x <;> simp_all [WP.spec_ok, WP.spec_vis, WP.spec_div]

theorem usize_add_ok (x y : Std.Usize) (h : x.val + y.val ≤ Usize.max) :
    ∃ z : Std.Usize, x + y = ok z ∧ z.val = x.val + y.val :=
  exists_ok_of_spec (Usize.add_spec h)

theorem alphabet_eq : ALPHABET = [97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109,
    110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 50, 51, 52, 53, 54, 55] := by
  decide

set_option maxRecDepth 100000 in
theorem symbol_eq_aux : ∀ c < 256,
    symbol c = if base32Value c < 32 then some (base32Value c) else none := by
  unfold symbol; rw [alphabet_eq]; decide

theorem u64_to_be (x : Std.U64) : nats (core.num.U64.to_be_bytes x).val = beBytes 8 x.val := by
  have hl : (nats (core.num.U64.to_be_bytes x).val).length = 8 := by simp
  have hv : be (nats (core.num.U64.to_be_bytes x).val) = x.val := by
    simp only [nats, core.num.U64.to_be_bytes, Array.from_val]
    rw [List.map_map]
    exact be_toBEBytes (by decide) _
  have := beBytes_be _ (octets_nats (core.num.U64.to_be_bytes x).val)
  rw [hl, hv] at this
  exact this.symm

theorem base32_value_eq (c : Std.U8) :
    onion.address.base32_value c =
      ok (UScalar.ofNatCore (ty := .U8) (base32Value c.val) (by
        have := base32Value_lt c.val; simp only [UScalarTy.numBits]; omega)) := by
  have hc := c.hBounds
  unfold onion.address.base32_value onion.address.BASE32_VALUES onion.address.base32_values
  have hlt : c.val < 256 := by simpa [UScalar.max, UScalarTy.numBits] using hc
  simp only [core.slice.Slice.get, core.slice.index.Usize.get,
    Slice.getElem?_Usize_eq, Array.to_slice, Array.make, lift, bind_ok,
    core.convert.num.FromUsizeU8.from_val_eq, Slice.from_val, Array.from_val, List.getElem?_ofFn,
    core.option.OptionShared0T.copied, hlt, core.option.Option.unwrap_or]
  rfl

@[step] theorem base32_value_spec (c : Std.U8) :
    onion.address.base32_value c ⦃ r => r.val = base32Value c.val ⦄ := by
  rw [base32_value_eq]; simp only [WP.spec_ok]; rfl

@[simp] theorem slice_get_usize {T : Type} (s : Slice T) (i : Std.Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T) s i = ok s.val[i.val]? := rfl

@[simp] theorem copied_eq (o : Option Std.U8) :
    core.option.OptionShared0T.copied core.marker.CopyU8 o = ok o := rfl

theorem base32Value_cases (n : Nat) : base32Value n < 32 ∨ base32Value n = 128 := by
  unfold base32Value; split_ifs <;> omega

theorem base32Value_testBit (n : Nat) : (base32Value n).testBit 7 = decide (32 ≤ base32Value n) := by
  rcases base32Value_cases n with h | h
  · rw [Nat.testBit_lt_two_pow (by omega : base32Value n < 2 ^ 7)]; simp; omega
  · rw [h]; decide

/-- The values of base32 symbols, `128` for a byte outside the alphabet. -/
def charVals (l : List Std.U8) : List Nat := l.map fun c => base32Value c.val

/-- Base-32 digits as a number, most significant first. -/
def horner (l : List Nat) : Nat := l.foldl (fun a v => 32 * a + v) 0

theorem horner_append (l : List Nat) (v : Nat) : horner (l ++ [v]) = 32 * horner l + v := by
  simp [horner, List.foldl_append]

theorem horner_lt (l : List Nat) (h : ∀ v ∈ l, v < 32) : horner l < 32 ^ l.length := by
  induction l using List.reverseRecOn with
  | nil => simp [horner]
  | append_singleton l v ih =>
    rw [horner_append, List.length_append, List.length_singleton, Nat.pow_succ]
    have h1 := ih (fun x hx => h x (List.mem_append_left _ hx))
    have h2 := h v (by simp)
    have : horner l + 1 ≤ 32 ^ l.length := h1
    nlinarith

/-- The invariant of `group_value`'s loop after `k` symbols. -/
def GroupInv (chars : List Std.U8) (value : Std.U64) (flags : Std.U8) (k : Nat) : Prop :=
  k ≤ 8 ∧ flags.val < 256 ∧
    (flags.val.testBit 7 = true ↔ ∃ v ∈ (charVals chars).take k, 32 ≤ v) ∧
    (flags.val.testBit 7 = false → value.val = horner ((charVals chars).take k))

theorem group_value_body_spec (chars : Array Std.U8 8#usize) (value : Std.U64) (flags : Std.U8)
    (at_ : Std.Usize) (h : GroupInv chars.val value flags at_.val) :
    onion.address.group_value_loop.body chars value flags at_ ⦃ r =>
      match r with
      | .done y => GroupInv chars.val y.1 y.2 8
      | .cont x => GroupInv chars.val x.1 x.2.1 x.2.2.val ∧ 8 - x.2.2.val < 8 - at_.val ⦄ := by
  unfold onion.address.group_value_loop.body
  simp only [onion.address.GROUP_CHARS, onion.address.BITS_PER_CHAR,
    slice_get_usize, copied_eq, lift, bind_ok, Array.to_slice, Slice.from_val]
  obtain ⟨hk, hf, hb, hv⟩ := h
  have hl : chars.val.length = 8 := chars.property
  split
  · rename_i hlt
    have hlt' : at_.val < 8 := hlt
    simp only [List.getElem?_eq_getElem (show at_.val < chars.val.length by omega),
      core.option.Option.unwrap_or]
    step*
    have htake : (charVals chars.val).take at1.val =
        (charVals chars.val).take at_.val ++ [base32Value chars.val[at_.val].val] := by
      rw [at1_post, List.take_add_one]
      simp [charVals, List.getElem?_eq_getElem (show at_.val < chars.val.length by omega)]
    have hcv := base32Value_cases chars.val[at_.val].val
    have hct := base32Value_testBit chars.val[at_.val].val
    have hor : (flags ||| char).val.testBit 7 =
        (flags.val.testBit 7 || decide (32 ≤ base32Value chars.val[at_.val].val)) := by
      rw [UScalar.val_or, Nat.testBit_or, char_post, hct]
    refine ⟨⟨by omega, ?_, ?_, ?_⟩, by omega⟩
    · rw [UScalar.val_or]
      exact Nat.or_lt_two_pow (n := 8) (by simpa using hf) (by rw [char_post]; omega)
    · rw [hor, htake]
      constructor
      · intro h'
        rcases Bool.or_eq_true _ _ ▸ h' with h' | h'
        · obtain ⟨v, hv1, hv2⟩ := hb.mp h'
          exact ⟨v, List.mem_append_left _ hv1, hv2⟩
        · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), of_decide_eq_true h'⟩
      · rintro ⟨v, hv1, hv2⟩
        rcases List.mem_append.mp hv1 with hv1 | hv1
        · rw [hb.mpr ⟨v, hv1, hv2⟩]; rfl
        · rw [List.mem_singleton] at hv1; subst hv1; simp [hv2]
    · intro h0
      rw [hor, Bool.or_eq_false_iff] at h0
      obtain ⟨h0a, h0b⟩ := h0
      have hvl : base32Value chars.val[at_.val].val < 32 := by simpa using h0b
      have hval := hv h0a
      have hall : ∀ v ∈ (charVals chars.val).take at_.val, v < 32 := by
        intro v hv'
        by_contra hc
        have := hb.mpr ⟨v, hv', by omega⟩
        rw [h0a] at this; exact absurd this (by decide)
      have hlt := horner_lt _ hall
      have hlen : ((charVals chars.val).take at_.val).length = at_.val := by
        simp [charVals, hl]; omega
      rw [hlen] at hlt
      have h32 : (32 : Nat) ^ at_.val ≤ 32 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
      have hsz : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
      have hi1 : i1.val = 32 * value.val := by
        rw [i1_post, hsz, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
      rw [UScalar.val_or, core.convert.num.FromU64U8.from_val_eq, hi1, char_post, htake,
        horner_append, hval]
      exact (Nat.two_pow_add_eq_or_of_lt (i := 5) hvl _).symm
  · rename_i hlt
    have hlt' : ¬ at_.val < 8 := hlt
    have : at_.val = 8 := by omega
    rw [this] at hb hv
    simp only [WP.spec_ok]
    exact ⟨le_refl _, hf, hb, hv⟩

theorem group_value_spec (chars : Array Std.U8 8#usize) :
    onion.address.group_value chars ⦃ r => GroupInv chars.val r.1 r.2 8 ⦄ := by
  unfold onion.address.group_value onion.address.group_value_loop
  apply loop.spec_decr_nat (fun (x : Std.U64 × Std.U8 × Std.Usize) => 8 - x.2.2.val)
    (fun x => GroupInv chars.val x.1 x.2.1 x.2.2.val)
  · rintro ⟨v, f, a⟩ hinv
    apply WP.spec_mono (group_value_body_spec chars v f a hinv)
    intro r hr
    cases r <;> exact hr
  · refine ⟨by simp, by simp, ?_, ?_⟩
    · simp
    · intro _; simp [horner]

theorem setSlice_five {α : Type} (l s : List α) (i : Nat) (hs : s.length = 5) (hi : i + 5 ≤ l.length) :
    l.setSlice! i s = l.take i ++ s ++ l.drop (i + 5) := by
  simp only [List.setSlice!, hs, show min 5 (l.length - i) = 5 by omega, List.take_of_length_le
    (show s.length ≤ 5 by omega)]

theorem put_group_spec (decoded : Slice Std.U8) (at_ : Std.Usize) (value : Std.U64)
    (h : at_.val + 5 ≤ decoded.length) :
    onion.address.put_group decoded at_ value ⦃ r =>
      r.val = decoded.val.take at_.val ++ (core.num.U64.to_be_bytes value).val.drop 3 ++
        decoded.val.drop (at_.val + 5) ⦄ := by
  have hlen := decoded.property
  obtain ⟨i, hi, hiv⟩ := usize_add_ok at_ 5#usize (by simp [Slice.length] at h; scalar_tac)
  have hb : (core.num.U64.to_be_bytes value).val.length = 8 := (core.num.U64.to_be_bytes value).property
  unfold onion.address.put_group
  simp only [onion.address.GROUP_BYTES, lift, bind_ok, hi, core.slice.Slice.get_mut,
    core.slice.index.SliceIndexRangeUsizeSlice, core.slice.index.SliceIndexRangeUsizeSlice.get_mut,
    core.slice.Slice.split_last_chunk, Array.to_slice, Slice.from_val, Slice.length]
  rw [dite_cond_eq_true (eq_true (show (5#usize : Std.Usize).val ≤ (core.num.U64.to_be_bytes value).val.length by
    simp [hb]))]
  rw [if_pos (show at_ ≤ i ∧ i.val ≤ decoded.val.length by
    constructor <;> simp [UScalar.le_equiv, Slice.length] at * <;> omega)]
  have hsl : (List.slice at_.val (at_.val + 5) decoded.val).length = 5 := by
    rw [List.slice_length]; simp [Slice.length] at h; omega
  have hset := setSlice_five decoded.val ((core.num.U64.to_be_bytes value).val.drop 3) at_.val
    (by simp [hb]) (by simp [Slice.length] at h; omega)
  have hiv' : i.val = at_.val + 5 := by rw [hiv]; rfl
  simp [core.slice.Slice.copy_from_slice, Slice.len, hsl, hb, WP.spec_ok, Array.make, hset, hiv']

theorem usize_mul_ok (x y : Std.Usize) (h : x.val * y.val ≤ Usize.max) :
    ∃ z : Std.Usize, x * y = ok z ∧ z.val = x.val * y.val :=
  exists_ok_of_spec (Usize.mul_spec h)

theorem group_at_spec (label : Slice Std.U8) (g : Std.Usize) (hl : label.length = 56)
    (hg : g.val < 7) :
    onion.address.group_at label g ⦃ r =>
      GroupInv ((label.val.drop (8 * g.val)).take 8) r.1 r.2 8 ⦄ := by
  obtain ⟨i, hi, hiv⟩ := usize_mul_ok g 8#usize (by
    have : (8#usize : Std.Usize).val = 8 := rfl
    rw [this]; scalar_tac)
  have hiv' : i.val = 8 * g.val := by rw [hiv]; simp; omega
  unfold onion.address.group_at
  simp only [onion.address.GROUP_CHARS, hi, bind_ok, core.slice.Slice.get,
    core.slice.index.SliceIndexRangeFromUsizeSlice,
    core.slice.index.SliceIndexRangeFromUsizeSlice.get]
  rw [if_pos (show i.val ≤ label.length by omega)]
  simp only [core.option.Option.unwrap_or_default, bind_ok, core.slice.Slice.split_first_chunk]
  rw [dite_eq_left_of_eq_true (eq_true (show (8#usize : Std.Usize).val ≤ (label.drop i).length by
    simp [Slice.length, Slice.drop] at hl ⊢; omega))]
  simp only [bind_ok]
  apply WP.spec_mono (group_value_spec _)
  intro r hr
  simpa [Array.make, Slice.drop, hiv'] using hr

theorem horner_eq_be32 (l : List Nat) : horner l = be32 l := rfl

theorem beBytes_add (m n v : Nat) : beBytes (m + n) v = beBytes m (v / 256 ^ n) ++ beBytes n v := by
  induction n generalizing v with
  | zero => simp [beBytes]
  | succ n ih =>
    rw [← Nat.add_assoc, beBytes, ih, beBytes, List.append_assoc, Nat.div_div_eq_div_mul,
      Nat.pow_succ, Nat.mul_comm (256 ^ n) 256]

theorem drop3_be (x : Std.U64) :
    nats ((core.num.U64.to_be_bytes x).val.drop 3) = beBytes 5 x.val := by
  have h : nats ((core.num.U64.to_be_bytes x).val.drop 3) =
      (nats (core.num.U64.to_be_bytes x).val).drop 3 := by simp [nats, List.map_drop]
  rw [h, u64_to_be, show 8 = 3 + 5 from rfl, beBytes_add, List.drop_left' (length_beBytes _ _)]

theorem take_app3 {α : Type} (A B C : List α) {m n : Nat} (hA : A.length = m) (hB : B.length = n) :
    (A ++ B ++ C).take (m + n) = A ++ B := by
  subst hA hB
  rw [List.take_append_of_le_length (by simp)]
  exact List.take_of_length_le (by simp)

/-- The octets the first `g` groups of symbol values carry. -/
def decodedPrefix (vs : List Nat) (g : Nat) : List Nat :=
  (List.range g).flatMap fun k => beBytes 5 (be32 (symbols vs k))

theorem decodedPrefix_succ (vs : List Nat) (g : Nat) :
    decodedPrefix vs (g + 1) = decodedPrefix vs g ++ beBytes 5 (be32 (symbols vs g)) := by
  simp [decodedPrefix, List.range_succ, List.flatMap_append]

theorem decodedPrefix_length (vs : List Nat) (g : Nat) : (decodedPrefix vs g).length = 5 * g := by
  induction g with
  | zero => simp [decodedPrefix]
  | succ g ih => rw [decodedPrefix_succ, List.length_append, ih, length_beBytes]; omega

theorem charVals_symbols (label : List Std.U8) (g : Nat) :
    charVals ((label.drop (8 * g)).take 8) = symbols (charVals label) g := by
  simp [charVals, symbols, List.map_take, List.map_drop]

/-- The invariant of `decode_base32`'s loop after `g` groups. -/
def DecodeInv (label : List Std.U8) (decoded : Array Std.U8 35#usize) (flags : Std.U8) (g : Nat) :
    Prop :=
  g ≤ 7 ∧ flags.val < 256 ∧
    (flags.val.testBit 7 = true ↔ ∃ v ∈ (charVals label).take (8 * g), 32 ≤ v) ∧
    (flags.val.testBit 7 = false → (nats decoded.val).take (5 * g) = decodedPrefix (charVals label) g)

theorem decode_base32_body_spec (label : Slice Std.U8) (hl : label.length = 56)
    (decoded : Array Std.U8 35#usize) (flags : Std.U8) (g : Std.Usize)
    (h : DecodeInv label.val decoded flags g.val) :
    onion.address.decode_base32_loop.body label decoded flags g ⦃ r =>
      match r with
      | .done y => DecodeInv label.val y.1 y.2 7
      | .cont x => DecodeInv label.val x.1 x.2.1 x.2.2.val ∧ 7 - x.2.2.val < 7 - g.val ⦄ := by
  obtain ⟨hk, hf, hb, hv⟩ := h
  unfold onion.address.decode_base32_loop.body
  simp only [onion.address.GROUPS, onion.address.ADDRESS_CHARS, onion.address.GROUP_CHARS,
    onion.address.GROUP_BYTES]
  step*
  · have hg7 : g.val < 7 := by simp at *; omega
    step with group_at_spec
    step*
    step with put_group_spec
    step*
    obtain ⟨_, hgf, hgb, hgv⟩ := value_post
    have hll : label.val.length = 56 := hl
    have hdl : decoded.val.length = 35 := decoded.property
    have hcl : (charVals ((label.val.drop (8 * g.val)).take 8)).length = 8 := by
      simp [charVals]; omega
    rw [List.take_of_length_le (by omega)] at hgb hgv
    rw [charVals_symbols] at hgb hgv
    have hs1l : s1.val.length = 35 := by
      rw [s1_post, s_post, i1_post]; simp; omega
    have hback : (to_slice_mut_back s1).val = s1.val := by
      rw [to_slice_mut_back_post, Array.from_slice_val _ _ hs1l]
    have htake : (charVals label.val).take (8 * group1.val) =
        (charVals label.val).take (8 * g.val) ++ symbols (charVals label.val) g.val := by
      rw [group1_post, show 8 * (g.val + 1) = 8 * g.val + 8 by ring, List.take_add]; rfl
    have hor : flags1.val.testBit 7 = (flags.val.testBit 7 || group_flags.val.testBit 7) := by
      rw [flags1_post, UScalar.val_or, Nat.testBit_or]
    refine ⟨⟨by omega, ?_, ?_, ?_⟩, by omega⟩
    · rw [flags1_post, UScalar.val_or]
      exact Nat.or_lt_two_pow (n := 8) hf hgf
    · rw [hor, htake, Bool.or_eq_true, hb, hgb]
      constructor
      · rintro (⟨v, h1, h2⟩ | ⟨v, h1, h2⟩)
        · exact ⟨v, List.mem_append_left _ h1, h2⟩
        · exact ⟨v, List.mem_append_right _ h1, h2⟩
      · rintro ⟨v, h1, h2⟩
        rcases List.mem_append.mp h1 with h1 | h1
        · exact Or.inl ⟨v, h1, h2⟩
        · exact Or.inr ⟨v, h1, h2⟩
    · intro h0
      rw [hor, Bool.or_eq_false_iff] at h0
      rw [hback, s1_post, s_post, i1_post, group1_post, decodedPrefix_succ, ← hv h0.1,
        ← horner_eq_be32, ← hgv h0.2, ← drop3_be]
      simp only [nats, List.map_append]
      have hA : (List.map (·.val) (List.take (g.val * 5) decoded.val)).length = 5 * g.val := by
        simp; omega
      have hB : (List.map (·.val) (List.drop 3 (core.num.U64.to_be_bytes value).val)).length = 5 := by
        simp
      rw [show 5 * (g.val + 1) = 5 * g.val + 5 by ring, take_app3 _ _ _ hA hB,
        show g.val * 5 = 5 * g.val by ring, List.map_take]
  · have : g.val = 7 := by simp at *; omega
    rw [this] at hb hv
    exact ⟨le_refl _, hf, hb, hv⟩

theorem decode_base32_loop_spec (label : Slice Std.U8) (hl : label.length = 56) :
    onion.address.decode_base32_loop label (Array.repeat 35#usize 0#u8) 0#u8 0#usize ⦃ r =>
      DecodeInv label.val r.1 r.2 7 ⦄ := by
  unfold onion.address.decode_base32_loop
  apply loop.spec_decr_nat
    (fun (x : Array Std.U8 35#usize × Std.U8 × Std.Usize) => 7 - x.2.2.val)
    (fun x => DecodeInv label.val x.1 x.2.1 x.2.2.val)
  · rintro ⟨d, f, g⟩ hinv
    apply WP.spec_mono (decode_base32_body_spec label hl d f g hinv)
    intro r hr
    cases r <;> exact hr
  · refine ⟨by simp, by simp, by simp, fun _ => by simp [decodedPrefix]⟩

/-- The invariant of `base32_flags`'s loop after `k` bytes. -/
def FlagsInv (label : List Std.U8) (flags : Std.U8) (k : Nat) : Prop :=
  k ≤ label.length ∧ flags.val < 256 ∧
    (flags.val.testBit 7 = true ↔ ∃ v ∈ (charVals label).take k, 32 ≤ v)

theorem base32_flags_spec (label : Slice Std.U8) :
    onion.address.base32_flags label ⦃ r => FlagsInv label.val r label.length ⦄ := by
  unfold onion.address.base32_flags onion.address.base32_flags_loop
  apply loop.spec_decr_nat (fun (x : Std.U8 × Std.Usize) => label.length - x.2.val)
    (fun x => FlagsInv label.val x.1 x.2.val)
  · rintro ⟨f, k⟩ ⟨hk, hf, hb⟩
    unfold onion.address.base32_flags_loop.body
    simp only [slice_get_usize, copied_eq, lift, bind_ok]
    split
    · rename_i hlt
      have hlt' : k.val < label.val.length := hlt
      simp only [List.getElem?_eq_getElem hlt', core.option.Option.unwrap_or]
      step*
      have htake : (charVals label.val).take at1.val =
          (charVals label.val).take k.val ++ [base32Value label.val[k.val].val] := by
        rw [at1_post, List.take_add_one]
        simp [charVals, List.getElem?_eq_getElem hlt']
      have hcv := base32Value_cases label.val[k.val].val
      have hct := base32Value_testBit label.val[k.val].val
      refine ⟨⟨by simp [Slice.length] at *; omega, ?_, ?_⟩, by simp [Slice.length] at *; omega⟩
      · rw [UScalar.val_or]
        exact Nat.or_lt_two_pow (n := 8) hf (by rw [i2_post]; omega)
      · rw [UScalar.val_or, Nat.testBit_or, i2_post, hct, htake, Bool.or_eq_true, hb]
        constructor
        · rintro (⟨v, h1, h2⟩ | h')
          · exact ⟨v, List.mem_append_left _ h1, h2⟩
          · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), of_decide_eq_true h'⟩
        · rintro ⟨v, h1, h2⟩
          rcases List.mem_append.mp h1 with h1 | h1
          · exact Or.inl ⟨v, h1, h2⟩
          · rw [List.mem_singleton] at h1; subst h1; exact Or.inr (by simpa using h2)
    · rename_i hlt
      have : k.val = label.length := by simp [Slice.length] at *; omega
      simp only [WP.spec_ok]
      rw [this] at hb
      exact ⟨by simp [Slice.length], hf, hb⟩
  · exact ⟨by simp, by simp, by simp⟩

set_option maxRecDepth 10000 in
theorem and128 : ∀ f < 256, (f &&& 128 ≠ 0) = (f.testBit 7 = true) := by decide

theorem and_invalid (f : Std.U8) (hf : f.val < 256) :
    (f &&& onion.address.BASE32_INVALID != 0#u8) = f.val.testBit 7 := by
  have := and128 f.val hf
  simp only [onion.address.BASE32_INVALID]
  apply Bool.eq_iff_iff.mpr
  rw [bne_iff_ne, ne_eq, ← this]
  have e : (f &&& 128#u8 = 0#u8) ↔ (f.val &&& 128 = 0) := by
    constructor
    · intro h; have := congrArg UScalar.val h; rw [UScalar.val_and] at this; exact this
    · intro h; apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; exact h
  rw [e]

/-- `decode_base32`: the bytes the label's 56 symbols carry, or `Base32` for a byte outside the
alphabet, or `Length` for any other length. -/
theorem decode_base32_spec (label : Slice Std.U8) :
    onion.address.decode_base32 label ⦃ r =>
      match r with
      | .Ok a => (∀ v ∈ charVals label.val, v < 32) ∧ label.length = 56 ∧
          nats a.val = decode (charVals label.val)
      | .Err e => e = (if ∃ v ∈ charVals label.val, 32 ≤ v then .Base32 else .Length) ∧
          ((∃ v ∈ charVals label.val, 32 ≤ v) ∨ label.length ≠ 56) ⦄ := by
  unfold onion.address.decode_base32
  simp only [onion.address.ADDRESS_CHARS]
  split
  · rename_i hne
    have hne' : label.length ≠ 56 := by simpa [Slice.len, Slice.length] using hne
    step with base32_flags_spec
    obtain ⟨_, hf, hb⟩ := i1_post
    rw [List.take_of_length_le (by simp [charVals, Slice.length])] at hb
    simp only [lift, bind_ok]
    rw [and_invalid _ hf]
    by_cases h : i1.val.testBit 7 = true
    · simp [h, WP.spec_ok]
      exact ⟨hb.mp h, Or.inl (hb.mp h)⟩
    · simp [h, WP.spec_ok]
      have : ¬ ∃ v ∈ charVals label.val, 32 ≤ v := fun e => h (hb.mpr e)
      exact ⟨fun x hx => by by_contra hc; exact this ⟨x, hx, by omega⟩, Or.inr hne'⟩
  · rename_i heq
    have heq' : label.length = 56 := by simpa [Slice.len, Slice.length] using heq
    step with decode_base32_loop_spec
    obtain ⟨_, hf, hb, hv⟩ := decoded1_post
    rw [List.take_of_length_le (by simp [charVals, Slice.length] at *; omega)] at hb
    simp only [lift, bind_ok]
    rw [and_invalid _ hf]
    by_cases h : flags.val.testBit 7 = true
    · simp [h, WP.spec_ok]
      exact ⟨hb.mp h, Or.inl (hb.mp h)⟩
    · simp only [h, Bool.false_eq_true, ite_false, WP.spec_ok]
      refine ⟨fun x hx => by by_contra hc; exact h (hb.mpr ⟨x, hx, by omega⟩), heq', ?_⟩
      have hd := hv (by simpa using h)
      rw [List.take_of_length_le (by simp [nats])] at hd
      exact hd

/-! ## `parse` -/

theorem suffix_nats : nats (onion.address.SUFFIX : Slice Std.U8).val = [46, 111, 110, 105, 111, 110] := by
  simp only [onion.address.SUFFIX, toStr, Slice.from_val]; decide +kernel

theorem suffix_length : (onion.address.SUFFIX : Slice Std.U8).length = 6 := by
  have := congrArg List.length suffix_nats
  simpa [nats, Slice.length] using this

theorem eq_u8 (x y : Std.U8) : core.cmp.PartialEqU8.eq x y = ok (decide (x = y)) := by
  simp [core.cmp.PartialEqU8]

theorem anyM_eq (x : Std.U8) (l : List Std.U8) :
    List.anyM (core.cmp.PartialEqU8.eq x) l = ok (decide (x ∈ l)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.anyM, eq_u8, bind_ok]
    by_cases h : x = a
    · simp [h]; rfl
    · simp [h, ih]

theorem mapM_symbol (l : List Std.U8) :
    (nats l).mapM symbol = if ∀ v ∈ charVals l, v < 32 then some (charVals l) else none := by
  induction l with
  | nil => simp [charVals]
  | cons a l ih =>
    have ha : a.val < 256 := by have := a.hBounds; simpa [UScalarTy.numBits] using this
    simp only [nats, List.map_cons, List.mapM_cons] at ih ⊢
    rw [symbol_eq_aux a.val ha, ih]
    simp only [charVals, List.map_cons, List.forall_mem_cons]
    by_cases h1 : base32Value a.val < 32
    · by_cases h2 : ∀ c ∈ l, base32Value c.val < 32
      · simp only [h1, ite_true, Option.bind_some, true_and]
        simp only [List.forall_mem_map] at *
        rw [if_pos h2, if_pos h2]; rfl
      · simp [h1, h2]
    · simp [h1]

theorem contains_u8 (s : Slice Std.U8) (x : Std.U8) :
    core.slice.Slice.contains core.cmp.PartialEqU8 s x = ok (decide (x ∈ s.val)) := by
  rw [core.slice.Slice.contains, anyM_eq]

theorem ne_u8 (x y : Std.U8) : core.cmp.PartialEqU8.ne x y = ok (decide (x ≠ y)) := by
  simp [core.cmp.PartialEqU8]

theorem zip_all_eq {α : Type} : ∀ (l m : List α), l.length = m.length →
    ((∀ p ∈ l.zip m, p.1 = p.2) ↔ l = m)
  | [], [], _ => by simp
  | a :: l, b :: m, h => by
    simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp, List.cons.injEq]
    rw [zip_all_eq l m (by simpa using h)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem allM_ok {α : Type} (P : α → Prop) [DecidablePred P] (f : α → Result Bool)
    (hf : ∀ x, f x = ok (decide (P x))) (l : List α) :
    List.allM f l = ok (decide (∀ x ∈ l, P x)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.allM, hf, bind_tc_ok]
    by_cases h : P a
    · simp only [h, decide_true, ite_true, ih, Bool.not_true]
      simp [h]
    · simp only [h, decide_false, Bool.not_false]
      simp [h]; rfl

theorem array_ne_u8 {N : Std.Usize} (a b : Array Std.U8 N) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b = ok (decide (a.val ≠ b.val)) := by
  unfold core.array.equality.PartialEqArray.ne core.array.equality.PartialEqArray.eq
  have hl : a.length = b.length := by simp [Array.length]
  rw [if_pos hl, allM_ok (fun p : Std.U8 × Std.U8 => p.1 = p.2) _ (by
    rintro ⟨x, y⟩; by_cases h : x = y <;> simp [h]), bind_tc_ok]
  have hz := zip_all_eq a.val b.val (by simp)
  by_cases h : a.val = b.val
  · rw [decide_eq_true (hz.mpr h)]; simp [h]
  · have h' : ¬ ∀ p ∈ a.val.zip b.val, p.1 = p.2 := fun e => h (hz.mp e)
    rw [decide_eq_false h']; simp [h]

theorem lower_eq : asciiLower = lower := rfl

theorem eq_ignore_spec (a b : Slice Std.U8) :
    core.slice.ascii.SliceU8.eq_ignore_ascii_case a b =
      ok (decide ((nats a.val).map lower = (nats b.val).map lower)) := by
  simp [core.slice.ascii.SliceU8.eq_ignore_ascii_case, nats, lower_eq, List.map_map]; rfl

theorem mem46 (l : List Std.U8) : (46#u8 ∈ l) ↔ (46 ∈ nats l) := by
  constructor
  · intro h; exact List.mem_map.mpr ⟨_, h, rfl⟩
  · intro h
    obtain ⟨x, hx, hx'⟩ := List.mem_map.mp h
    have : x = 46#u8 := UScalar.eq_of_val_eq (by rw [hx']; rfl)
    rwa [this] at hx

theorem lower_suffix : SUFFIX.map lower = SUFFIX := by decide +kernel

theorem suffix_eq : SUFFIX = [46, 111, 110, 105, 111, 110] := by decide +kernel

@[step] theorem as_bytes_spec (s : Slice Std.U8) : core.str.Str.as_bytes s ⦃ r => r = s ⦄ := by
  exact (WP.spec_ok _).mpr rfl

@[step] theorem str_len_spec (s : Slice Std.U8) : core.str.Str.len s ⦃ r => r.val = s.length ⦄ := by
  simp [core.str.Str.len, WP.spec_ok, Slice.len]

@[step] theorem str_len_spec' (s : Str) :
    core.str.Str.len s ⦃ r => r.val = Slice.length (s : Slice Std.U8) ⦄ := by
  simp [core.str.Str.len, WP.spec_ok, Slice.len]

@[step] theorem as_bytes_spec' (s : Str) : core.str.Str.as_bytes s ⦃ r => r = (s : Slice Std.U8) ⦄ :=
  (WP.spec_ok _).mpr rfl

theorem split_first_one {T : Type} (s : Slice T) (x : T) (h : s.val = [x]) :
    ∃ e : Slice T, core.slice.Slice.split_first s = ok (some (x, e)) ∧ e.val = [] := by
  unfold core.slice.Slice.split_first
  split
  · rename_i h'; rw [h] at h'; cases h'
  · rename_i y rest h'
    rw [h] at h'
    simp only [List.cons.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    exact ⟨_, rfl, rfl⟩

@[step] theorem split_first_chunk_spec {T : Type} (N : Std.Usize) (s : Slice T)
    (h : N.val ≤ s.length) :
    core.slice.Slice.split_first_chunk N s ⦃ r => ∃ p : Array T N × Slice T,
      r = some p ∧ p.1.val = s.val.take N.val ∧ p.2.val = s.val.drop N.val ⦄ := by
  unfold core.slice.Slice.split_first_chunk
  rw [dif_pos h]
  exact (WP.spec_ok _).mpr ⟨_, rfl, by simp [Array.make], by simp⟩

@[step] theorem split_first_one_spec {T : Type} (s : Slice T) (h : s.length = 1) :
    core.slice.Slice.split_first s ⦃ r => ∃ p : T × Slice T,
      r = some p ∧ s.val = [p.1] ∧ p.2.val = [] ⦄ := by
  have hs : ∃ x, s.val = [x] := by
    match hv : s.val with
    | [x] => exact ⟨x, rfl⟩
    | [] => simp [Slice.length, hv] at h
    | _ :: _ :: _ => simp [Slice.length, hv] at h
  obtain ⟨x, hx⟩ := hs
  obtain ⟨e, he, he'⟩ := split_first_one s x hx
  rw [he]
  exact (WP.spec_ok _).mpr ⟨(x, e), rfl, hx, he'⟩

theorem nats_inj {l m : List Std.U8} : nats l = nats m ↔ l = m := by
  constructor
  · intro h
    exact List.map_injective_iff.mpr (fun a b e => UScalar.eq_of_val_eq e) h
  · intro h; rw [h]

/-- `AddressError` as the specification's refusal. -/
def refusalOf : onion.address.AddressError → Refusal
  | .NotOnion => .notOnion
  | .Subdomain => .subdomain
  | .Base32 => .base32
  | .Length => .length
  | .Version v => .version v.val
  | .Checksum => .checksum

/-- `parse` against the specification, given that `checksum` is the specification's. -/
theorem parse_spec_of_checksum
    (hck : ∀ id : Array Std.U8 32#usize, onion.address.OnionAddress.checksum id ⦃ c =>
      nats c.val = checksum (nats id.val) ⦄)
    (host : Slice Std.U8) :
    onion.address.OnionAddress.parse host ⦃ r =>
      match r with
      | .Ok a => parse (nats host.val) = .ok (nats a.identity.val)
      | .Err e => parse (nats host.val) = .error (refusalOf e) ⦄ := by
  unfold onion.address.OnionAddress.parse
  step*
  subst bytes
  rw [suffix_length] at i1_post
  have hl : (nats host.val).length = host.length := by simp [nats]
  cases o with
  | none =>
    have hlt : host.length < 6 := by simp [Slice.len] at o_post; rw [i1_post] at o_post; exact o_post
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq,
      bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, core.convert.FromSame.from, WP.spec_ok, refusalOf]
    unfold parse
    rw [if_pos (Or.inl (by rw [hl, suffix_eq]; simpa using hlt))]
  | some z =>
    obtain ⟨hle, hz, _⟩ := o_post
    simp only [Slice.len] at hle hz
    have hz' : z.val = host.length - 6 := by rw [hz, i1_post]; rfl
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq,
      bind_ok, core.slice.Slice.split_at]
    rw [dite_eq_left_of_eq_true (eq_true (show z.val ≤ host.length by omega))]
    simp only [bind_ok, List.splitAt_eq]
    beta_reduce
    step
    have hr : nats r.val = [46, 111, 110, 105, 111, 110] := by rw [r_post]; exact suffix_nats
    simp only [eq_ignore_spec, bind_tc_eq, bind_ok, Slice.from_val, hr]
    have hsfx : [46, 111, 110, 105, 111, 110].map lower = SUFFIX := by decide +kernel
    have hlen6 : ¬ (nats host.val).length < SUFFIX.length := by
      rw [hl, suffix_eq]; simp [Slice.length] at hle ⊢; rw [i1_post] at hle; simpa using hle
    have hsuf : (nats host.val).drop ((nats host.val).length - SUFFIX.length) =
        nats (host.val.drop z.val) := by
      rw [hl, suffix_eq, hz']; simp [nats, List.map_drop]
    by_cases hc : (nats (host.val.drop z.val)).map lower = SUFFIX
    · rw [hsfx]
      simp only [hc, decide_true, ite_true]
      have hlab : (nats host.val).take ((nats host.val).length - SUFFIX.length) =
          nats (host.val.take z.val) := by
        have e6 : SUFFIX.length = 6 := by rw [suffix_eq]; rfl
        have e : (nats host.val).length - SUFFIX.length = z.val := by
          rw [hl, hz', e6]
        simp only [e, nats, List.map_take]
      have hcond : ¬ ((nats host.val).length < Spec.OnionAddress.SUFFIX.length ∨
          ((nats host.val).drop ((nats host.val).length - Spec.OnionAddress.SUFFIX.length)).map lower ≠
            Spec.OnionAddress.SUFFIX) := by
        rw [hsuf]; exact not_or.mpr ⟨hlen6, not_not.mpr hc⟩
      simp only [contains_u8, Slice.from_val, bind_tc_eq, bind_ok]
      unfold parse
      rw [if_neg hcond]
      simp only [hlab]
      by_cases hd : 46 ∈ nats (host.val.take z.val)
      · simp only [(mem46 _).mpr hd, decide_true, ite_true, WP.spec_ok, refusalOf]
        rw [if_pos hd]
      · have hd' : ¬ 46#u8 ∈ host.val.take z.val := fun h => hd ((mem46 _).mp h)
        simp only [hd, hd', decide_false, Bool.false_eq_true, ite_false, if_false]
        step with decode_base32_spec
        have hnt : List.take z.val (List.map (fun x : Std.U8 => x.val) host.val) =
            nats (host.val.take z.val) := by simp [nats, List.map_take]
        simp only [hnt, mapM_symbol]
        simp only [Slice.from_val] at r1_post
        cases r1 with
        | Err e =>
          obtain ⟨he, hor⟩ := r1_post
          simp only [bind_tc_eq, bind_ok,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame, core.convert.FromSame.from, WP.spec_ok]
          by_cases hv : ∀ v ∈ charVals (host.val.take z.val), v < 32
          · have hne : ¬ ∃ v ∈ charVals (host.val.take z.val), 32 ≤ v := by
              rintro ⟨v, hm, hv'⟩; have := hv v hm; omega
            rw [if_neg hne] at he
            have hlen : (charVals (host.val.take z.val)).length ≠ 56 := by
              simp only [charVals, List.length_map]
              rcases hor with h | h
              · exact absurd h hne
              · simpa [Slice.length] using h
            subst he
            rw [if_pos hv]; simp only [refusalOf]; rw [if_pos hlen]
          · have hex : ∃ v ∈ charVals (host.val.take z.val), 32 ≤ v := by
              simp only [not_forall] at hv
              obtain ⟨v, hm, hv'⟩ := hv; exact ⟨v, hm, by omega⟩
            rw [if_pos hex] at he
            subst he
            rw [if_neg hv]; rfl
        | Ok a =>
          obtain ⟨hv, hlen, ha⟩ := r1_post
          have hlen' : ¬ (charVals (host.val.take z.val)).length ≠ 56 := by
            simp only [charVals, List.length_map, not_not]; simpa [Slice.length] using hlen
          rw [if_pos hv]
          simp only [bind_tc_eq, bind_ok]
          rw [if_neg hlen', ← ha]
          have ha35 : a.val.length = 35 := by simp
          have h3 : (a.val.drop 32).drop 2 = [a.val[34]'(by omega)] := by
            simp only [List.drop_drop]
            rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
          simp only [lift, bind_ok]
          step with split_first_chunk_spec
          · subst o1_post
            simp only [bind_tc_eq, bind_ok]
            obtain ⟨idt, rest⟩ := p
            simp only at o1_post1 o1_post2
            step
            subst r_post
            simp only [bind_tc_eq, bind_ok]
            obtain ⟨ck, ver⟩ := p
            simp only at r_post1 r_post2
            have hver : ver.val = [a.val[34]'(by omega)] := by
              rw [r_post2, o1_post2]; simpa [Array.to_slice] using h3
            have hckv : ck.val = (a.val.drop 32).take 2 := by
              rw [r_post1, o1_post2]; simp [Array.to_slice]
            have hidv : idt.val = a.val.take 32 := by rw [o1_post1]; simp [Array.to_slice]
            clear r_post1 r_post2 o1_post1 o1_post2
            step with split_first_one_spec
            subst r_post
            obtain ⟨x, e⟩ := p
            dsimp only at r_post1 r_post2
            rw [hver, List.cons.injEq] at r_post1
            obtain ⟨hx, -⟩ := r_post1
            subst hx
            step
            have he0 : e.length = 0 := by simp [Slice.length, r_post2]
            rw [if_pos (by rw [r_post]; exact he0)]
            have hVER : onion.address.VERSION = 3#u8 := by unfold onion.address.VERSION; rfl
            have hget : (nats a.val).getD 34 0 = (a.val[34]'(by omega)).val := by
              simp [nats]
            rw [hVER, hget]
            by_cases hv3 : a.val[34]'(by omega) = 3#u8
            · have hv3' : (a.val[34]'(by omega)).val = VERSION := by rw [hv3]; rfl
              simp only [hv3, bne_self_eq_false, Bool.false_eq_true, ite_false]
              rw [if_neg (by simp [VERSION])]
              step with hck as ⟨c, hc⟩
              rw [array_ne_u8]
              simp only [bind_tc_eq, bind_ok]
              have hcks : nats ck.val = (nats a.val |>.drop 32).take 2 := by
                rw [hckv]; simp [nats, List.map_take, List.map_drop]
              have hids : nats idt.val = (nats a.val).take 32 := by
                rw [hidv]; simp [nats, List.map_take]
              rw [← hcks, ← hids, ← hc]
              by_cases hce : ck.val = c.val
              · simp [hce]
              · have hce' : nats ck.val ≠ nats c.val := fun h => hce (nats_inj.mp h)
                rw [if_pos hce']
                simp [hce, refusalOf]
            · have hv3' : (a.val[34]'(by omega)).val ≠ VERSION := by
                intro h; exact hv3 (UScalar.eq_of_val_eq (by rw [h]; rfl))
              simp only [hv3, bne_iff_ne, ne_eq, not_false_eq_true, decide_true, ite_true, WP.spec_ok,
                refusalOf]
              rw [if_pos hv3']
    · rw [hsfx]
      simp only [hc, decide_false, Bool.false_eq_true, ite_false, WP.spec_ok, refusalOf]
      unfold parse
      rw [if_pos (Or.inr (by rw [hsuf]; exact hc))]
