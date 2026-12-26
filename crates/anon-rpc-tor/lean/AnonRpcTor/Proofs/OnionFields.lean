/-
`Outer::fields` (`src/onion/desc.rs`) against rend-spec-v3 section 2.4, the outer document's
fields, with `parse_unsigned` against `Spec.OnionNetdoc.parseUnsigned`. A document `fields`
accepts has `hs-descriptor 3`; a `descriptor-lifetime` argument that is a decimal number of
minutes from 30 to 720; a `descriptor-signing-key-cert` object that is a cert-spec Ed25519 cert
of type `BlindedIdVSigning` (`OnionCertified.certified_ok`), whose signer is the blinded key and
whose certified key is the descriptor signing key; and a `revision-counter` argument that is a
decimal u64. Each field comes from the first item its keyword's section slot holds.
-/
import AnonRpcTor.Proofs.OnionWords
import AnonRpcTor.Proofs.OnionCertified
import AnonRpcTor.Proofs.DirVerify
import AnonRpcTor.Proofs.DirRelay

open Aeneas Aeneas.Std Result anon_rpc_tor anon_rpc_tor.stdModel

namespace AnonRpcTor.Proofs.OnionNetdoc

open AnonRpcTor.Spec AnonRpcTor.Spec.OnionNetdoc
open AnonRpcTor.Spec.Netdoc (ascii asciiBounded)
open AnonRpcTor.Proofs.Lexer (sv)
open AnonRpcTor.Proofs.OnionCertified (bind_ok_inv of_spec certified_ok)

set_option linter.unusedSimpArgs false

/-! ## `parse_unsigned` -/

/-- A decimal's value from `v` on, while it stays below 2^64. -/
def decimalVal (l : List Nat) (v : Nat) : Option Nat :=
  if l.all (fun b => 48 ≤ b && b ≤ 57) ∧ l.foldl (fun v b => 10 * v + (b - 48)) v < 2 ^ 64 then
    some (l.foldl (fun v b => 10 * v + (b - 48)) v)
  else none

theorem foldl_ge (l : List Nat) (v : Nat) : v ≤ l.foldl (fun v b => 10 * v + (b - 48)) v := by
  induction l generalizing v with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have := ih (10 * v + (x - 48))
    omega

theorem decimalVal_nil (v : Nat) (hv : v < 2 ^ 64) : decimalVal [] v = some v := by
  simp [decimalVal]; omega

theorem decimalVal_cons (x : Nat) (l : List Nat) (v : Nat) :
    decimalVal (x :: l) v =
      if 48 ≤ x ∧ x ≤ 57 then
        (if 10 * v + (x - 48) < 2 ^ 64 then decimalVal l (10 * v + (x - 48)) else none)
      else none := by
  have hge := foldl_ge l (10 * v + (x - 48))
  unfold decimalVal
  by_cases hx : 48 ≤ x ∧ x ≤ 57
  · rw [if_pos hx]
    by_cases hb : 10 * v + (x - 48) < 2 ^ 64
    · rw [if_pos hb]
      simp [hx]
    · rw [if_neg hb, if_neg]
      intro hc
      have := hc.2
      simp only [List.foldl_cons] at this
      omega
  · rw [if_neg hx, if_neg]
    intro hc
    have := hc.1
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at this
    exact hx this.1

theorem digits_aux (d : List Nat) :
    (if d ≠ [] ∧ d.all (fun b => 48 ≤ b && b ≤ 57) = true then
      (if d.foldl (fun v b => 10 * v + (b - 48)) 0 < 2 ^ 64 then
        some (d.foldl (fun v b => 10 * v + (b - 48)) 0) else none) else none) =
    (if d = [] then none else decimalVal d 0) := by
  unfold decimalVal
  by_cases hd : d = []
  · simp [hd]
  · rw [if_neg hd]
    by_cases ha : d.all (fun b => 48 ≤ b && b ≤ 57) = true
    · rw [if_pos ⟨hd, ha⟩]
      by_cases hb : d.foldl (fun v b => 10 * v + (b - 48)) 0 < 2 ^ 64
      · rw [if_pos hb, if_pos ⟨ha, hb⟩]
      · rw [if_neg hb, if_neg (fun h => hb h.2)]
    · rw [if_neg (fun h => ha h.2), if_neg (fun h => ha h.1)]

theorem parseUnsigned_digits (t : List Nat) :
    parseUnsigned t = (let d := if t.head? = some 43 then t.drop 1 else t
      if d = [] then none else decimalVal d 0) := by
  unfold parseUnsigned
  exact digits_aux _

theorem wrapping_sub48 (b : Std.U8) :
    (core.num.U8.wrapping_sub b 48#u8).val ≤ 9 ↔ 48 ≤ b.val ∧ b.val ≤ 57 := by
  have hb : b.val < 256 := by scalar_tac
  have : (core.num.U8.wrapping_sub b 48#u8).val = (b.val + 256 - 48) % 256 := by
    simp only [UScalar.val, core.num.U8.wrapping_sub_bv_eq, BitVec.toNat_sub]
    simp
    omega
  rw [this]
  omega

theorem wrapping_sub48_val (b : Std.U8) (h : 48 ≤ b.val) :
    (core.num.U8.wrapping_sub b 48#u8).val = b.val - 48 := by
  have hb : b.val < 256 := by scalar_tac
  simp only [UScalar.val, core.num.U8.wrapping_sub_bv_eq, BitVec.toNat_sub]
  simp
  omega

theorem parse_loop_spec (digits : Slice Std.U8) (value : Std.U64) (at0 : Std.Usize)
    (h : at0.val ≤ digits.val.length) :
    onion.rules.parse_unsigned_loop digits value at0 ⦃ o =>
      o.map (·.val) = decimalVal ((nats digits.val).drop at0.val) value.val ⦄ := by
  have hl : (nats digits.val).length = digits.val.length := by simp [nats]
  unfold onion.rules.parse_unsigned_loop
  apply loop.spec_decr_nat (fun (s : Std.U64 × Std.Usize) => digits.val.length - s.2.val)
    (fun s => s.2.val ≤ digits.val.length ∧
      decimalVal ((nats digits.val).drop at0.val) value.val =
        decimalVal ((nats digits.val).drop s.2.val) s.1.val)
  · rintro ⟨v, a⟩ ⟨h1, h2⟩
    dsimp only at h1 h2
    have hv : v.val < 2 ^ 64 := by scalar_tac
    unfold onion.rules.parse_unsigned_loop.body
    dsimp only
    split
    · rename_i hge
      have hge' : digits.val.length ≤ a.val := by
        have := Slice.len_val digits; simp only [Slice.length] at this; scalar_tac
      rw [WP.spec_ok]
      rw [h2, List.drop_eq_nil_of_le (by omega), decimalVal_nil _ hv]
      rfl
    · rename_i hlt
      have hlt' : a.val < digits.val.length := by
        have := Slice.len_val digits; simp only [Slice.length] at this; scalar_tac
      rw [byte_at_lt digits a hlt', bind_ok]
      simp only [lift, bind_ok]
      have hcons : (nats digits.val).drop a.val =
          (digits.val[a.val]).val :: (nats digits.val).drop (a.val + 1) := by
        rw [← nats_getElem _ _ hlt']
        exact (List.drop_eq_getElem_cons (by omega)).trans rfl
      rw [h2, hcons, decimalVal_cons]
      by_cases hd : core.num.U8.wrapping_sub digits.val[a.val] 48#u8 > 9#u8
      · have : ¬ (48 ≤ (digits.val[a.val]).val ∧ (digits.val[a.val]).val ≤ 57) := by
          rw [← wrapping_sub48]; scalar_tac
        simp only [hd, ↓reduceIte, WP.spec_ok, this, Option.map_none]
      · have hd' : 48 ≤ (digits.val[a.val]).val ∧ (digits.val[a.val]).val ≤ 57 := by
          rw [← wrapping_sub48]; scalar_tac
        have hdv := wrapping_sub48_val _ hd'.1
        simp only [hd, ↓reduceIte, hd', and_self, if_true]
        have hm := U64.checked_mul_bv_spec v 10#u64
        cases hcm : U64.checked_mul v 10#u64 with
        | none =>
          rw [hcm] at hm
          simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok,
            core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
            WP.spec_ok]
          rw [if_neg (by simp [U64.max_eq] at hm; omega)]
          rfl
        | some m =>
          rw [hcm] at hm
          obtain ⟨_, hmv, -⟩ := hm
          simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok]
          have hfv := core.convert.num.FromU64U8.from_val_eq (core.num.U8.wrapping_sub digits.val[a.val] 48#u8)
          have ha := U64.checked_add_bv_spec m (core.convert.num.FromU64U8.from
            (core.num.U8.wrapping_sub digits.val[a.val] 48#u8))
          cases hca : U64.checked_add m (core.convert.num.FromU64U8.from
              (core.num.U8.wrapping_sub digits.val[a.val] 48#u8)) with
          | none =>
            rw [hca] at ha
            simp only [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
              WP.spec_ok, bind_ok]
            rw [hfv, hdv, hmv] at ha
            rw [if_neg (by simp [U64.max_eq] at ha; omega)]
            rfl
          | some s =>
            rw [hca] at ha
            obtain ⟨hle, hsv, -⟩ := ha
            simp only [bind_ok]
            rw [hfv, hdv, hmv] at hsv
            rw [hfv, hdv, hmv] at hle
            have hs64 : 10 * v.val + ((digits.val[a.val]).val - 48) < 2 ^ 64 := by
              simp [U64.max_eq] at hle; omega
            rw [if_pos hs64]
            step as ⟨a1, ha1⟩
            refine ⟨by omega, ?_, by omega⟩
            have hs' : s.val = 10 * v.val + ((digits.val[a.val]).val - 48) := by
              simp at hsv; omega
            rw [ha1, hs']
  · exact ⟨h, rfl⟩

theorem digits_key (digits : Slice Std.U8) (d : List Nat) (hd : nats digits.val = d) :
    (do let b1 ← core.slice.Slice.is_empty digits
        if b1 = true then ok none else onion.rules.parse_unsigned_loop digits 0#u64 0#usize)
      ⦃ o => o.map (·.val) = if d = [] then none else decimalVal d 0 ⦄ := by
  simp only [core.slice.Slice.is_empty, bind_ok]
  by_cases he : digits.val = []
  · have : d = [] := by rw [← hd, he]; rfl
    simp [Slice.length, he, this, WP.spec_ok]
  · have hne : d ≠ [] := by
      rw [← hd]; simpa [nats] using he
    have hlen : ¬ (digits.length = 0) := by simpa [Slice.length] using he
    simp only [hlen, decide_false, Bool.false_eq_true, ↓reduceIte, hne]
    have := parse_loop_spec digits 0#u64 0#usize (by simp)
    simpa [hd] using this

theorem parse_body (bs : Slice Std.U8) :
    (do
      let o ← core.slice.Slice.first bs
      let o1 ← core.option.OptionShared0T.copied core.marker.CopyU8 o
      let b ← core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU8 o1 (some 43#u8)
      let digits ←
        if b = true then do
            let o2 ← core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bs
              { start := 1#usize }
            core.option.Option.unwrap_or_default (Shared0Slice.Insts.CoreDefaultDefault Std.U8) o2
          else ok bs
      let b1 ← core.slice.Slice.is_empty digits
      if b1 = true then ok none else onion.rules.parse_unsigned_loop digits 0#u64 0#usize) ⦃ o =>
      o.map (·.val) =
        (let d := if (nats bs.val).head? = some 43 then (nats bs.val).drop 1 else nats bs.val
         if d = [] then none else decimalVal d 0) ⦄ := by
  simp only [core.slice.Slice.first, bind_ok, core.option.OptionShared0T.copied, opt_eq]
  cases ht : bs.val with
  | nil =>
    have hn : nats bs.val = [] := by simp [nats, ht]
    simp only [List.head?_nil, Option.map_none, reduceCtorEq, decide_false, Bool.false_eq_true,
      ↓reduceIte]
    simpa [ht, nats] using digits_key bs [] hn
  | cons x xs =>
    simp only [List.head?_cons, Option.map_some, Option.some.injEq]
    by_cases hx : x = 43#u8
    · have hxv : x.val = 43 := by rw [hx]; rfl
      simp only [hx, decide_true, ↓reduceIte, core.slice.Slice.get,
        core.slice.index.SliceIndexRangeFromUsizeSlice, core.slice.index.SliceIndexRangeFromUsizeSlice.get]
      have h1 : (1#usize).val ≤ bs.length := by simp [Slice.length, ht]
      simp only [h1, ↓reduceIte, bind_ok, core.option.Option.unwrap_or_default]
      have := digits_key (bs.drop 1#usize) ((nats bs.val).drop 1) (by simp [nats])
      simpa [nats, ht, hxv] using this
    · have hxv : x.val ≠ 43 := by
        intro h; apply hx; apply UScalar.eq_of_val_eq; rw [h]; rfl
      simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte]
      have := digits_key bs (nats bs.val) rfl
      simpa [nats, ht, hxv] using this

/-- `parse_unsigned` is `parseUnsigned`: an optional `+`, then decimal digits below 2^64. -/
theorem parse_unsigned_spec (text : Str) :
    onion.rules.parse_unsigned text ⦃ o => o.map (·.val) = parseUnsigned (nats (sv text)) ⦄ := by
  unfold onion.rules.parse_unsigned
  rw [parseUnsigned_digits, AnonRpcTor.Proofs.Dir.as_bytes_bind]
  exact parse_body text

/-! ## `Outer::fields` -/

theorem required_ok {N : Std.Usize} (sec : onion.rules.Section N) (i : Std.Usize) (it : onion.rules.Item)
    (h : onion.rules.Section.required sec i = ok (.Ok it)) :
    sec.firsts.val[i.val]? = some (some it) := by
  unfold onion.rules.Section.required onion.rules.Section.get at h
  simp only [lift, bind_ok, core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice,
    core.slice.index.Usize.get, core.option.OptionShared0T.copied,
    core.option.OptionOption.flatten, Array.to_slice] at h
  revert h
  cases hx : sec.firsts.val[i.val]? with
  | none => simp [hx, core.option.Option.ok_or, Slice.get?] 
  | some x =>
    cases x with
    | none => simp [hx, core.option.Option.ok_or, Slice.get?]
    | some y => simp [hx, core.option.Option.ok_or, Slice.get?]

theorem required_arg_ok (it : onion.rules.Item) (text s : Str) (ha : asciiBounded (nats (sv text)))
    (h : onion.rules.Item.required_arg it text 0#usize = ok (.Ok s)) :
    (itemOf it).arg (nats (sv text)) 0 = some (nats (sv s)) := by
  unfold onion.rules.Item.required_arg at h
  obtain ⟨o, ho, h⟩ := bind_ok_inv h
  have hs := of_spec (item_arg_spec it text 0#usize ha) ho
  cases o with
  | none => simp [core.option.Option.ok_or] at h
  | some w =>
    simp only [core.option.Option.ok_or, ok.injEq, core.result.Result.Ok.injEq] at h
    subst h
    split at hs
    · simpa using hs.symm
    · simp at hs

theorem version_val : nats (sv onion.desc.VERSION) = ascii "3" := by
  unfold onion.desc.VERSION; decide +kernel

theorem str_ne_false (a b : Str) (h : core.cmp.PartialEq.ne.trait_default Str.Insts.CoreCmpPartialEqStr a b =
    ok false) : nats (sv a) = nats (sv b) := by
  simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    AnonRpcTor.Proofs.Dir.str_eq_ok, bind_tc_ok] at h
  revert h
  by_cases e : nats a.val = nats b.val <;> simp [e, sv]

theorem try_u16_ok (x : Std.U64) (y : Std.U16)
    (h : U16.Insts.CoreConvertTryFromU64TryFromIntError.try_from x = ok (.Ok y)) : y.val = x.val := by
  unfold U16.Insts.CoreConvertTryFromU64TryFromIntError.try_from core.num.tryFromUScalar at h
  split at h
  · simp only [ok.injEq, core.result.Result.Ok.injEq] at h
    subst h
    simp [UScalar.cast_val_eq]
    rename_i hle
    simp [UScalar.max, U16.max_eq] at hle ⊢
    omega
  · simp at h

theorem contains_true (x : Std.U64)
    (h : (do let ri ← core.ops.range.RangeInclusive.new onion.desc.LIFETIME_MINUTES_MIN
                onion.desc.LIFETIME_MINUTES_MAX
             core.ops.range.RangeInclusive.contains core.cmp.PartialOrdU64 core.cmp.PartialOrdU64
                core.cmp.PartialOrdU64 ri x) = ok true) :
    30 ≤ x.val ∧ x.val ≤ 720 := by
  simp [core.ops.range.RangeInclusive.new, core.ops.range.RangeInclusive.contains,
    onion.desc.LIFETIME_MINUTES_MIN, onion.desc.LIFETIME_MINUTES_MAX] at h
  revert h
  simp only [core.cmp.impls.PartialOrdU64.le]
  by_cases h1 : 30 ≤ x.val <;> by_cases h2 : x.val ≤ 720 <;> simp [h1, h2]


theorem contains_ok (ri : core.ops.range.RangeInclusive Std.U64) (x : Std.U64)
    (hri : core.ops.range.RangeInclusive.new onion.desc.LIFETIME_MINUTES_MIN
      onion.desc.LIFETIME_MINUTES_MAX = ok ri)
    (h : core.ops.range.RangeInclusive.contains core.cmp.PartialOrdU64 core.cmp.PartialOrdU64
      core.cmp.PartialOrdU64 ri x = ok true) : 30 ≤ x.val ∧ x.val ≤ 720 := by
  apply contains_true
  rw [hri, bind_ok]; exact h

theorem ok_or_ok {α ε : Type} (o : Option α) (e : ε) (x : α)
    (h : core.option.Option.ok_or o e = ok (.Ok x)) : o = some x := by
  cases o <;> simp [core.option.Option.ok_or] at h ⊢; exact h

/-- `b64_array` (rend-spec-v3's base64 arguments, padded or not): the array is the bytes the
argument encodes. -/
theorem b64_array_ok (N : Std.Usize) (text : Str) (a : Array Std.U8 N)
    (h : onion.rules.b64_array N text = ok (.Ok a)) :
    _root_.ct_base64.EncodesEither a.val text.val := by
  unfold onion.rules.b64_array at h
  simp only [core.str.Str.len, bind_ok] at h
  obtain ⟨i1, _, h⟩ := bind_ok_inv h
  obtain ⟨i2, _, h⟩ := bind_ok_inv h
  split at h
  · simp at h
  · rw [AnonRpcTor.Proofs.Dir.as_bytes_bind] at h
    obtain ⟨r, hr, h⟩ := bind_ok_inv h
    have hd := AnonRpcTor.Proofs.Dir.spec_of_eq
      (_root_.ct_base64.decode_padding_optional_spec text) hr
    cases r with
    | Err _ => simp at h
    | Ok v =>
      simp only [Array.Insts.CoreConvertTryFromVecVec.try_from] at h
      split at h
      · simp at h
        subst h
        simpa [Array.make, _root_.ct_base64.DecodesEither] using hd
      · simp at h

/-- `Item::object_bytes` (rend-spec-v3 section 2.4's objects): the item has an object whose tag
is `tag` and whose base64 body, without its newlines, encodes the bytes (RFC 4648 section 4). -/
theorem object_bytes_ok (it : onion.rules.Item) (text tag : Str) (v : alloc.vec.Vec Std.U8)
    (h : onion.rules.Item.object_bytes it text tag = ok (.Ok v)) :
    ∃ obj d t, it.object = some obj ∧ onion.rules.Span.of obj.data text = ok d ∧
      _root_.ct_base64.Encodes .Standard v.val (withoutNewlines d).val ∧
      onion.rules.Span.of obj.tag text = ok t ∧ nats (sv t) = nats (sv tag) := by
  unfold onion.rules.Item.object_bytes at h
  obtain ⟨r, hr, h⟩ := bind_ok_inv h
  obtain ⟨cf, hcf, h⟩ := bind_ok_inv h
  cases ho : it.object with
  | none =>
    simp only [ho, core.option.Option.ok_or, ok.injEq] at hr
    subst hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
    subst hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, core.convert.FromSame.from] at h
  | some obj =>
    simp only [ho, core.option.Option.ok_or, ok.injEq] at hr
    subst hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
    subst hcf
    simp only at h
    obtain ⟨d, hd, h⟩ := bind_ok_inv h
    obtain ⟨r1, hr1, h⟩ := bind_ok_inv h
    obtain ⟨cf1, hcf1, h⟩ := bind_ok_inv h
    unfold onion.rules.object_base64 at hr1
    obtain ⟨q, hq, hr1⟩ := bind_ok_inv hr1
    have hdec := AnonRpcTor.Proofs.Dir.spec_of_eq (_root_.ct_base64.decode_spec _ .Standard) hq
    cases q with
    | Err _ =>
      simp only [ok.injEq] at hr1
      subst hr1
      simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf1
      subst hcf1
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from] at h
    | Ok w =>
      simp only [ok.injEq] at hr1
      subst hr1
      simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf1
      subst hcf1
      simp only at h
      obtain ⟨t, ht, h⟩ := bind_ok_inv h
      rw [AnonRpcTor.Proofs.Dir.str_eq_ok] at h
      simp only [bind_ok] at h
      split at h
      · rename_i hb
        simp only [ok.injEq, core.result.Result.Ok.injEq] at h
        subst h
        exact ⟨obj, d, t, rfl, hd, hdec, ht, by simpa [sv] using hb⟩
      · simp at h

set_option hygiene false in
/-- Step past one `?`: the call returned `Ok v`, since the whole returned `Ok`. -/
local macro "tcont " v:ident hv:ident : tactic => `(tactic| (
  obtain ⟨_r, $hv, h⟩ := bind_ok_inv h
  obtain ⟨_cf, _hcf, h⟩ := bind_ok_inv h
  rcases _r with $v:ident | _e
  rotate_left
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at _hcf
    subst _hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, core.convert.FromSame.from] at h
  simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at _hcf
  subst _hcf
  simp only at h))

/-- What `Outer::fields` accepts (rend-spec-v3 section 2.4): `hs-descriptor 3`; a
`descriptor-lifetime` of 30 to 720 minutes, in decimal; a `descriptor-signing-key-cert` that is a
cert-spec Ed25519 cert of type `BlindedIdVSigning` with an Ed25519 key, signed by the blinded key
and certifying the descriptor signing key; and a decimal u64 `revision-counter`. Each comes from
the item its keyword's slot holds; `signed` is kept as given. -/
theorem fields_ok (text : Str) (sec : onion.rules.Section 6#usize) (signed : Str)
    (o : onion.desc.Outer) (ha : asciiBounded (nats (sv text)))
    (h : onion.desc.Outer.fields text sec signed = ok (.Ok o)) :
    o.signed = signed ∧
    (∃ it, sec.firsts.val[0]? = some (some it) ∧
      (itemOf it).arg (nats (sv text)) 0 = some (ascii "3")) ∧
    (∃ it w, sec.firsts.val[1]? = some (some it) ∧ (itemOf it).arg (nats (sv text)) 0 = some w ∧
      parseUnsigned w = some o.lifetime_minutes.val) ∧
    30 ≤ o.lifetime_minutes.val ∧ o.lifetime_minutes.val ≤ 720 ∧
    (∃ e, Spec.Cert.parseEd (nats o.cert.val) = .ok e ∧
      e.certType = AnonRpcTor.Proofs.Cert.typeNum .BlindedIdVSigning ∧ e.keyType = 1 ∧
      e.signedWith = some (nats o.blinded_key.val) ∧ e.certified = nats o.signing_key.val) ∧
    (∃ it w, sec.firsts.val[3]? = some (some it) ∧ (itemOf it).arg (nats (sv text)) 0 = some w ∧
      parseUnsigned w = some o.revision.val) ∧
    (∃ it obj d t, sec.firsts.val[4]? = some (some it) ∧ it.object = some obj ∧
      onion.rules.Span.of obj.data text = ok d ∧
      _root_.ct_base64.Encodes .Standard o.superencrypted.val (withoutNewlines d).val ∧
      onion.rules.Span.of obj.tag text = ok t ∧ nats (sv t) = nats (sv onion.desc.MESSAGE_TAG)) ∧
    (∃ it w, sec.firsts.val[5]? = some (some it) ∧
      (itemOf it).arg (nats (sv text)) 0 = some (nats (sv w)) ∧
      _root_.ct_base64.EncodesEither o.signature.val w.val) := by
  unfold onion.desc.Outer.fields at h
  tcont i0 h0
  tcont s0 hs0
  obtain ⟨b, hb, h⟩ := bind_ok_inv h
  cases b
  rotate_left
  · simp at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  tcont i1 h1
  tcont s1 hs1
  obtain ⟨mo, hmo, h⟩ := bind_ok_inv h
  cases mo with
  | none => simp at h
  | some m =>
  simp only at h
  obtain ⟨r4, hr4, h⟩ := bind_ok_inv h
  cases r4 with
  | Err _ => simp at h
  | Ok lifetime =>
  simp only at h
  obtain ⟨ri, hri, h⟩ := bind_ok_inv h
  obtain ⟨i, hi, h⟩ := bind_ok_inv h
  obtain ⟨b1, hb1, h⟩ := bind_ok_inv h
  cases b1
  · simp at h
  simp only [↓reduceIte] at h
  tcont i2 h2
  tcont c hc
  tcont cer hcer
  tcont u hu
  tcont i3 h3
  tcont s3 hs3
  obtain ⟨mo2, hmo2, h⟩ := bind_ok_inv h
  tcont rev hrev
  tcont i4 h4
  tcont sup hsup
  tcont i5 h5
  tcont s5 hs5
  tcont sig hsig
  simp only [ok.injEq, core.result.Result.Ok.injEq] at h
  subst h
  have hlv := try_u16_ok m lifetime hr4
  have hiv : i.val = lifetime.val := by
    simp only [lift, ok.injEq] at hi; subst hi; exact core.convert.num.FromU64U16.from_val_eq _
  have hcont := contains_ok ri i hri hb1
  have hm := of_spec (parse_unsigned_spec s1) hmo
  have hmo2' := ok_or_ok mo2 _ rev hrev
  subst hmo2'
  have hm2 := of_spec (parse_unsigned_spec s3) hmo2
  obtain ⟨e, he1, he2, he3, he4, he5⟩ := certified_ok _ _ cer hcer
  refine ⟨rfl, ⟨i0, ?_, ?_⟩, ⟨i1, _, ?_, required_arg_ok i1 text s1 ha hs1, ?_⟩, by dsimp only; omega, by dsimp only; omega,
    ⟨e, ?_, he2, he3, he4, he5⟩, ⟨i3, _, ?_, required_arg_ok i3 text s3 ha hs3, ?_⟩,
    ?_, ⟨i5, s5, ?_, required_arg_ok i5 text s5 ha hs5, b64_array_ok _ _ _ hsig⟩⟩
  · simpa [onion.desc.HS_DESCRIPTOR] using required_ok sec _ i0 h0
  · rw [required_arg_ok i0 text s0 ha hs0, str_ne_false _ _ hb, version_val]
  · simpa [onion.desc.DESCRIPTOR_LIFETIME] using required_ok sec _ i1 h1
  · simp only [Option.map_some] at hm; rw [← hm, hlv]
  · simpa [alloc.vec.Vec.deref] using he1
  · simpa [onion.desc.REVISION_COUNTER] using required_ok sec _ i3 h3
  · simp only [Option.map_some] at hm2; rw [← hm2]
  · obtain ⟨obj, d, t, ho, hd, he, ht, htag⟩ := object_bytes_ok i4 text _ sup hsup
    exact ⟨i4, obj, d, t, by simpa [onion.desc.SUPERENCRYPTED] using required_ok sec _ i4 h4,
      ho, hd, he, ht, htag⟩
  · simpa [onion.desc.SIGNATURE] using required_ok sec _ i5 h5

end AnonRpcTor.Proofs.OnionNetdoc
