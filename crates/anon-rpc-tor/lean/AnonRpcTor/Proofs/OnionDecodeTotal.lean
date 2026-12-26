/-
`Inner::parse` is never asked to panic from `decode_within` (`src/onion/desc.rs`): the second
layer's plaintext that `decrypt_inner` hands it meets both premises of
`OnionInnerTotal.parse_tot`. It is a `str`, so it is `asciiBounded`; and it is no longer than the
descriptor text, because each layer's object is the base64 of its bytes (rend-spec-v3 section
2.5.1.1 and 2.5.2.1) and each decryption drops the 16-octet salt and the 32-octet MAC
(section 2.5.3), so a `len_max` with `2 * len_max + 257 ≤ usize::MAX` bounds it. `decode` passes
`DESC_LEN_MAX_DEFAULT`, which meets that bound.
-/
import AnonRpcTor.Proofs.OnionInnerTotal
import AnonRpcTor.Proofs.OnionDecode

open Aeneas Aeneas.Std Result anon_rpc_tor anon_rpc_tor.stdModel

namespace AnonRpcTor.Proofs.OnionDecodeTotal

open AnonRpcTor.Spec AnonRpcTor.Spec.OnionLayers
open AnonRpcTor.Proofs.OnionCertified (of_spec)
open AnonRpcTor.Proofs.Lexer (sv)

theorem decrypt_len (ks : List Nat → List Nat → Nat → Nat) (secret sc : List Nat) (r : Nat)
    (c data x : List Nat) (h : OnionDesc.decrypt ks secret sc r c data = some x) :
    x.length + 48 ≤ data.length := by
  unfold OnionDesc.decrypt at h
  split at h
  · cases h
  · simp only at h
    split at h
    · cases h
      rw [AnonRpcTor.Spec.Tor1.xorFrom_length]
      simp only [List.length_take, List.length_drop]
      omega
    · cases h

theorem endLine_len (l : List Nat) : (endLine l).length ≤ l.length + 1 := by
  unfold endLine; split <;> simp

theorem middleText_len (ks : List Nat → List Nat → Nat → Nat) (b sc : List Nat) (r : Nat)
    (d x : List Nat) (h : middleText ks b sc r d = some x) : x.length ≤ d.length := by
  unfold middleText at h
  rcases hd : OnionDesc.decrypt ks b sc r SUPERENCRYPTED d with _ | y
  · rw [hd] at h; cases h
  · rw [hd] at h
    simp only [Option.map_some, Option.some.injEq, Function.comp] at h
    subst h
    have h1 := decrypt_len _ _ _ _ _ _ _ hd
    have h2 := endLine_len (unpad y)
    have h3 : (unpad y).length ≤ y.length := by unfold unpad; simp
    omega

theorem innerText_len (ks : List Nat → List Nat → Nat → Nat) (b sc : List Nat) (r : Nat)
    (d x : List Nat) (h : innerText ks b sc r d = some x) : x.length ≤ d.length := by
  unfold innerText at h
  rcases hd : OnionDesc.decrypt ks b sc r ENCRYPTED d with _ | y
  · rw [hd] at h; cases h
  · rw [hd] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    have h1 := decrypt_len _ _ _ _ _ _ _ hd
    have h2 := endLine_len y
    omega

/-- An object's bytes are no longer than the text that holds their base64. -/
theorem object_len (text : Str) (sp : onion.rules.Span) (d : Str) (v : List Std.U8)
    (hd : onion.rules.Span.of sp text = ok d)
    (he : _root_.ct_base64.Encodes .Standard v (withoutNewlines d).val) :
    v.length ≤ (sv text).length := by
  have h1 := of_spec (OnionInnerTotal.span_of_tot sp text) hd
  have h2 : (withoutNewlines d).val.length ≤ d.val.length := by
    unfold withoutNewlines; simp only [Slice.from_val]; exact List.length_filter_le _ _
  have h3 := OnionInnerTotal.textLength_ge .Standard v.length
  rw [← he.1] at h3
  simp only [AnonRpcTor.Proofs.Lexer.sv_length, Slice.length] at h1 ⊢
  omega

theorem from_utf8_len (s : Slice Std.U8) (t : Str) (h : core.str.converts.from_utf8 s = ok (.Ok t)) :
    (sv t).length = s.val.length := by
  rw [OnionDecode.from_utf8_ok s t h]; rfl

/-- In `decode_within`, the `str` that `decrypt_inner` passes to `Inner::parse` meets
`parse_tot`'s premises, so that call never panics. The hypotheses are the steps that lead to the
call: the length check against `len_max`, `from_utf8` of the text, `Outer::parse`,
`Outer::verify`, the first layer's decryption, `from_utf8`, `Middle::parse`, the second layer's
decryption and `from_utf8`. `hcpu` is the AES model's (`OnionLayers`). -/
theorem decode_inner_parse_tot (hcpu : aes_gcm.cpuHasAes = true) (text : Slice Std.U8)
    (len_max : Std.Usize) (hmax : 2 * len_max.val + 257 ≤ Usize.max)
    (hlen : ¬ Slice.len text > len_max)
    (s : Str) (hs : core.str.converts.from_utf8 text = ok (.Ok s))
    (o : onion.desc.Outer) (ho : onion.desc.Outer.parse s = ok (.Ok o))
    (vo : onion.desc.VerifiedOuter) (hv : onion.desc.Outer.verify o = ok (some vo))
    (sc : Std.Array Std.U8 32#usize)
    (m1 : alloc.vec.Vec Std.U8) (hd1 : onion.desc.VerifiedOuter.decrypt vo sc = ok (some m1))
    (s1 : Str) (hu1 : core.str.converts.from_utf8 (alloc.vec.Vec.deref m1) = ok (.Ok s1))
    (mid : onion.desc.Middle) (hmp : onion.desc.Middle.parse s1 = ok (.Ok mid))
    (m2 : alloc.vec.Vec Std.U8) (hd2 : onion.desc.Middle.decrypt mid vo sc = ok (some m2))
    (s2 : Str) (hu2 : core.str.converts.from_utf8 (alloc.vec.Vec.deref m2) = ok (.Ok s2)) :
    onion.inner.Inner.parse s2 ⦃ _ => True ⦄ := by
  have hlv : text.length ≤ len_max.val := by
    simp only [Slice.len, gt_iff_lt, not_lt] at hlen
    have h2 := (UScalar.le_equiv _ _).mp hlen
    rw [Usize.ofNatCore_val_eq] at h2
    exact h2
  -- the outer text and its superencrypted object
  have hsl := from_utf8_len _ _ hs
  have ha := Lexer.asciiBounded_of_from_utf8 _ _ hs
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, _, d0, _, _, _, hd0, he0, _⟩, _⟩ :=
    OnionNetdoc.parse_ok s ha o ho
  have hsup := object_len s _ d0 _ hd0 he0
  have hvo := OnionDecode.verify_outer hv
  -- the first layer
  have h1 := of_spec (OnionLayers.verified_decrypt_spec hcpu vo sc) hd1
  simp only [Option.map_some, hvo] at h1
  have hm1 := middleText_len _ _ _ _ _ _ h1.symm
  have hs1 := from_utf8_len _ _ hu1
  have ha1 := Lexer.asciiBounded_of_from_utf8 _ _ hu1
  -- the middle document and its encrypted object
  obtain ⟨_, _, _, _, _, _, ⟨_, _, d1, _, _, _, hd1', he1, _⟩⟩ :=
    OnionNetdoc.middle_parse_ok s1 ha1 mid hmp
  have henc := object_len s1 _ d1 _ hd1' he1
  -- the second layer
  have h2 := of_spec (OnionLayers.middle_decrypt_spec hcpu mid vo sc) hd2
  simp only [Option.map_some] at h2
  have hm2 := innerText_len _ _ _ _ _ _ h2.symm
  have hs2 := from_utf8_len _ _ hu2
  have ha2 := Lexer.asciiBounded_of_from_utf8 _ _ hu2
  apply OnionInnerTotal.parse_tot s2 ha2
  simp only [nats, List.length_map, alloc.vec.Vec.deref, Slice.length, Slice.from_val] at *
  omega

/-- `hmax` holds of the default bound that `decode` passes to `decode_within`. -/
theorem desc_len_max_default_ok : 2 * onion.desc.DESC_LEN_MAX_DEFAULT.val + 257 ≤ Usize.max := by
  unfold onion.desc.DESC_LEN_MAX_DEFAULT
  rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [U32.max, U64.max, U32.numBits, U64.numBits]

/-- The public entry point: `decode` is `decode_within` at `DESC_LEN_MAX_DEFAULT`, so on every
descriptor `decode` reads, the call to `Inner::parse` never panics. -/
theorem decode_default_inner_parse_tot (hcpu : aes_gcm.cpuHasAes = true) (text : Slice Std.U8)
    (hlen : ¬ Slice.len text > onion.desc.DESC_LEN_MAX_DEFAULT)
    (s : Str) (hs : core.str.converts.from_utf8 text = ok (.Ok s))
    (o : onion.desc.Outer) (ho : onion.desc.Outer.parse s = ok (.Ok o))
    (vo : onion.desc.VerifiedOuter) (hv : onion.desc.Outer.verify o = ok (some vo))
    (sc : Std.Array Std.U8 32#usize)
    (m1 : alloc.vec.Vec Std.U8) (hd1 : onion.desc.VerifiedOuter.decrypt vo sc = ok (some m1))
    (s1 : Str) (hu1 : core.str.converts.from_utf8 (alloc.vec.Vec.deref m1) = ok (.Ok s1))
    (mid : onion.desc.Middle) (hmp : onion.desc.Middle.parse s1 = ok (.Ok mid))
    (m2 : alloc.vec.Vec Std.U8) (hd2 : onion.desc.Middle.decrypt mid vo sc = ok (some m2))
    (s2 : Str) (hu2 : core.str.converts.from_utf8 (alloc.vec.Vec.deref m2) = ok (.Ok s2)) :
    onion.inner.Inner.parse s2 ⦃ _ => True ⦄ :=
  decode_inner_parse_tot hcpu text _ desc_len_max_default_ok hlen s hs o ho vo hv sc m1 hd1 s1 hu1
    mid hmp m2 hd2 s2 hu2

example : 2 * onion.desc.DESC_LEN_MAX_DEFAULT.val + 257 ≤ Usize.max := desc_len_max_default_ok

/-- `decode` accepts a descriptor only as `OnionDecode.Accepted` states, at the default bound. -/
theorem decode_ok (hcpu : aes_gcm.cpuHasAes = true) (identity : Std.Array Std.U8 32#usize)
    (period : onion.keys.TimePeriod) (blinded : onion.keys.Blinded)
    (hblind : onion.keys.blind identity period = ok (.Ok blinded)) (text : Slice Std.U8)
    (now_s : Std.U64) (cc_sendme_inc : Std.U8) (d : onion.desc.Descriptor)
    (h : onion.desc.decode text blinded now_s cc_sendme_inc = ok (.Ok d)) :
    OnionDecode.Accepted identity period blinded text now_s onion.desc.DESC_LEN_MAX_DEFAULT d :=
  OnionDecode.decode_within_ok hcpu identity period blinded hblind text now_s cc_sendme_inc _
    (by have := desc_len_max_default_ok; omega) d h

/-- `desc_len_max` turns the consensus parameter `HSV3MaxDescriptorSize` (dir-spec section 3.4.1,
range 1 to `INT32_MAX`) into the bound `decode_within` takes: the parameter raised to at least 1,
or `DESC_LEN_MAX_DEFAULT` when the consensus has none. The result is positive, so
`decode_within`'s `assert!(len_max > 0)` never fires on it. -/
theorem desc_len_max_spec (p : Option Std.I32) :
    onion.desc.desc_len_max p ⦃ r => 0 < r.val ∧
      (p = none → r = onion.desc.DESC_LEN_MAX_DEFAULT) ∧
      (∀ v, p = some v → (r.val : Int) = max v.val 1) ⦄ := by
  unfold onion.desc.desc_len_max
  cases p with
  | none =>
    simp only [core.option.Option.map_or, WP.spec_ok]
    refine ⟨?_, ?_, ?_⟩
    · simp [onion.desc.DESC_LEN_MAX_DEFAULT]
    · intro _; trivial
    · intro v h; cases h
  | some v =>
    simp only [core.option.Option.map_or]
    unfold onion.desc.desc_len_max.closure.Insts.CoreOpsFunctionFnOnceTupleI32Usize.call_once
    simp only [lift, bind_ok, core.cmp.impls.OrdI32.max]
    have h1 : (0 : Int) ≤ (if (1#i32 : Std.I32) < v then v else 1#i32).val := by
      split <;> scalar_tac
    have hm : ((if (1#i32 : Std.I32) < v then v else 1#i32).val : Int) = max v.val 1 := by
      split <;> scalar_tac
    simp only [Usize.Insts.CoreConvertTryFromI32TryFromIntError.try_from, if_pos h1, bind_ok,
      core.result.Result.unwrap_or, WP.spec_ok]
    refine ⟨?_, ?_, ?_⟩
    · simp only [UScalar.ofNatCore_val_eq]; omega
    · intro h; cases h
    · intro w h; cases h; simp only [UScalar.ofNatCore_val_eq]; omega

end AnonRpcTor.Proofs.OnionDecodeTotal
