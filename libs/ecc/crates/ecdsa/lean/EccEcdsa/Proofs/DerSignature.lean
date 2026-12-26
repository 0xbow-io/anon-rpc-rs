/-
`src/der.rs`'s decoder against the specification's DER decoding of `Ecdsa-Sig-Value`
(`Ecc.Spec.Der.decodeSignature?`, X.690 §8 with the restrictions of §10 and §11).

`decode_signature::<N>` returns `(r, s)` exactly when the specification decodes the input to
integers that both fit `N` octets, and an error otherwise (`decode_signature_spec`), for every `N`
up to 32,000. The code reads at most two length octets and the specification any number: contents
of 65,536 octets or more hold no two integers that both fit `N` octets.
-/
import EccEcdsa.Proofs.DerDecode

open Aeneas Aeneas.Std Result WP
open Ecc.Spec Ecc.Spec.Der

namespace ecc_ecdsa.Der

open _root_.ecc_field (toBytes)

/-! ## One encoding -/

/-- `decodeTlv?` on a non-empty input. -/
theorem decodeTlv_cons (tag t : UInt8) (rest : Bytes) :
    decodeTlv? tag (t :: rest) =
      if t ≠ tag then none
      else match decodeLength? rest with
        | none => none
        | some (len, rest) =>
          if rest.length < len then none else some (rest.take len, rest.drop len) := rfl

/-- The contents `bytes[start..stop]`, as the specification's octet string. -/
def span (bytes : Slice Std.U8) (start stop : Nat) : Bytes :=
  ((toBytes bytes).drop start).take (stop - start)

/-- What `decode_tlv` returns against the specification: the contents' span, or an error where the
specification has no encoding with contents below 65,536 octets. -/
def TlvRes (bytes : Slice Std.U8) (at' : Nat) (tag : UInt8)
    (r : core.result.Result (Std.Usize × Std.Usize) der.DerError) : Prop :=
  match r with
  | .Ok (start, stop) =>
    at' < start.val ∧ start.val ≤ stop.val ∧ stop.val ≤ bytes.val.length ∧
      decodeTlv? tag ((toBytes bytes).drop at') =
        some (span bytes start.val stop.val, (toBytes bytes).drop stop.val)
  | .Err _ => ∀ c rest, decodeTlv? tag ((toBytes bytes).drop at') = some (c, rest) →
      65536 ≤ c.length

theorem decode_tlv_spec (bytes : Slice Std.U8) (at' : Std.Usize) (tag : Std.U8) :
    der.decode_tlv bytes at' tag ⦃ r =>
      TlvRes bytes at'.val (UInt8.ofNat tag.val) r ⦄ := by
  unfold der.decode_tlv
  have hlb : bytes.val.length ≤ Usize.max := bytes.property
  have hL := toBytes_len bytes
  dsimp only
  by_cases h : bytes.val.length ≤ at'.val
  · rw [ite_eq_left (show at' ≥ bytes.len by scalar_tac), spec_ok]
    intro c rest hc
    rw [List.drop_eq_nil_of_le (by omega)] at hc
    simp [decodeTlv?] at hc
  rw [ite_eq_right (show ¬ at' ≥ bytes.len by scalar_tac)]
  step as ⟨i1, hi1⟩
  have hd := drop_cons bytes at'.val (by omega)
  rw [← hi1] at hd
  by_cases ht : i1 = tag
  swap
  · rw [ite_eq_left (by simpa using ht), spec_ok]
    intro c rest hc
    rw [hd, decodeTlv_cons, ite_eq_left] at hc
    · simp at hc
    · intro h'
      exact ht (UScalar.eq_of_val_eq ((ofNat_eq i1 tag.val (by scalar_tac)).mp h'))
  rw [ite_eq_right (by simp [ht])]
  step as ⟨i2, hi2⟩
  step with decode_length_spec bytes i2 (by omega) as ⟨r, hr, hnext⟩
  rw [ht] at hd
  rw [hi2] at hr
  cases r with
  | Err e =>
    simp only [spec_ok]
    intro c rest hc
    rw [hd, decodeTlv_cons, ite_eq_right (by simp)] at hc
    cases hdl : decodeLength? ((toBytes bytes).drop (at'.val + 1)) with
    | none => rw [hdl] at hc; simp at hc
    | some p =>
      obtain ⟨len, r'⟩ := p
      rw [hdl] at hc
      dsimp only at hc
      have h1 := hr.2 len r' hdl
      split_ifs at hc with h2
      simp only [Option.some.injEq, Prod.mk.injEq] at hc
      rw [← hc.1, List.length_take]
      omega
  | Ok found =>
    obtain ⟨length, start⟩ := found
    obtain ⟨hdl, hs⟩ := hr
    have hn := hnext length start rfl
    dsimp only
    step as ⟨i4, hi4⟩
    have hi4' : i4.val = bytes.val.length - start.val := by rw [hi4]; simp
    by_cases h2 : i4.val < length.val
    · rw [ite_eq_left (show length > i4 by scalar_tac), spec_ok]
      intro c rest hc
      rw [hd, decodeTlv_cons, ite_eq_right (by simp), hdl] at hc
      dsimp only at hc
      rw [ite_eq_left (by rw [List.length_drop]; omega)] at hc
      simp at hc
    rw [ite_eq_right (show ¬ length > i4 by scalar_tac)]
    step as ⟨i5, hi5⟩
    refine ⟨by omega, by omega, by omega, ?_⟩
    rw [hd, decodeTlv_cons, ite_eq_right (by simp), hdl]
    dsimp only
    rw [ite_eq_right (by rw [List.length_drop]; omega), List.drop_drop, hi5, span,
      Nat.add_sub_cancel_left]

/-! ## One integer -/

/-- The right-aligned octets: zeros, then the span. -/
def Aligned (N : Nat) (l : List Std.U8) (start stop : Nat) (out : List Std.U8) : Prop :=
  ∀ j, j < N → out.getD j 0#u8 =
    if j < N - (stop - start) then 0#u8 else l.getD (start + (j - (N - (stop - start)))) 0#u8

theorem right_align_spec (N : Std.Usize) (bytes : Slice Std.U8) (start stop : Std.Usize)
    (h1 : start.val ≤ stop.val) (h2 : stop.val ≤ bytes.val.length)
    (h3 : stop.val - start.val ≤ N.val) :
    der.right_align N bytes start stop ⦃ out =>
      octetsToInteger (out.val.map fun b => UInt8.ofNat b.val) =
        octetsToInteger (span bytes start.val stop.val) ⦄ := by
  unfold der.right_align
  have hlb : bytes.val.length ≤ Usize.max := bytes.property
  dsimp only
  step as ⟨i, hi⟩
  step as ⟨offset, hoff⟩
  have hoff' : offset.val = N.val - (stop.val - start.val) := by omega
  have key : der.right_align_loop bytes start stop (Array.repeat N 0#u8) offset start ⦃ out =>
      ∀ j, j < N.val → out.val.getD j 0#u8 =
        if j < offset.val then 0#u8 else bytes.val.getD (start.val + (j - offset.val)) 0#u8 ⦄ := by
    unfold der.right_align_loop
    apply loop.spec_decr_nat (fun (y : Array Std.U8 N × Std.Usize) => stop.val - y.2.val)
      (fun y => start.val ≤ y.2.val ∧ y.2.val ≤ stop.val ∧ ∀ j, j < N.val →
        y.1.val.getD j 0#u8 =
          if j < offset.val then 0#u8
          else if j - offset.val < y.2.val - start.val then
            bytes.val.getD (start.val + (j - offset.val)) 0#u8
          else 0#u8)
    · rintro ⟨out, i⟩ ⟨hi1, hi2, hinv⟩
      simp only at hi1 hi2 hinv ⊢
      unfold der.right_align_loop.body
      by_cases hlt : i.val < stop.val
      · rw [ite_eq_left (show i < stop by scalar_tac)]
        step as ⟨b, hb⟩
        step as ⟨k, hk⟩
        step as ⟨k', hk'⟩
        step as ⟨a, ha⟩
        step as ⟨i', hi'⟩
        refine ⟨by omega, by omega, ?_, by omega⟩
        intro j hj
        rw [ha, Array.set_val_eq]
        by_cases hjk : j = k'.val
        · have hkl : k'.val < out.val.length := by simp; omega
          rw [hjk, List.getD_eq_getElem?_getD, List.getElem?_set_self hkl,
            ite_eq_right (by omega), ite_eq_left (by omega), hb,
            show start.val + (k'.val - offset.val) = i.val by omega]
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i.val < bytes.val.length by omega)]
        · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hjk),
            ← List.getD_eq_getElem?_getD, hinv j hj]
          by_cases h4 : j < offset.val
          · rw [ite_eq_left h4, ite_eq_left h4]
          · rw [ite_eq_right h4, ite_eq_right h4]
            by_cases h5 : j - offset.val < i.val - start.val
            · rw [ite_eq_left h5, ite_eq_left (by omega)]
            · rw [ite_eq_right h5, ite_eq_right (by omega)]
      · rw [ite_eq_right (show ¬ i < stop by scalar_tac), spec_ok]
        have hie : i.val = stop.val := by omega
        intro j hj
        rw [hinv j hj]
        by_cases h4 : j < offset.val
        · rw [ite_eq_left h4, ite_eq_left h4]
        · rw [ite_eq_right h4, ite_eq_right h4, ite_eq_left (by omega)]
    · refine ⟨le_refl _, h1, ?_⟩
      intro j hj
      simp only [Nat.sub_self, Nat.not_lt_zero, ite_false, ite_self]
      simp [Array.repeat, List.getD_eq_getElem?_getD, hj]
  refine spec_mono key ?_
  intro out hout
  have hl : out.val.map (fun b => UInt8.ofNat b.val) =
      List.replicate offset.val 0 ++ span bytes start.val stop.val := by
    apply List.ext_getElem
    · simp only [List.length_map, List.length_append, List.length_replicate, span,
        List.length_take, List.length_drop, toBytes_len, Array.length_eq]
      omega
    · intro j hj1 hj2
      have hj : j < N.val := by simpa using hj1
      have := hout j hj
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hj),
        Option.getD_some] at this
      rw [List.getElem_map, this]
      by_cases h4 : j < offset.val
      · rw [ite_eq_left h4, List.getElem_append_left (by simpa using h4)]
        simp
      · rw [ite_eq_right h4, List.getElem_append_right (by simpa using h4)]
        simp only [span, List.getElem_take, List.getElem_drop, List.length_replicate]
        rw [toBytes_get _ _ (by omega), List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega), Option.getD_some]
  rw [hl, octets_zero_append]

/-- What `decode_integer` returns against the specification: the integer, or an error where the
specification has none that fits `N` octets. -/
def IntRes (N : Nat) (c : Bytes) (r : core.result.Result (Array Std.U8 N') der.DerError) : Prop :=
  match r with
  | .Ok out =>
    decodeNonNegativeInteger? c = some (octetsToInteger (out.val.map fun b => UInt8.ofNat b.val))
  | .Err _ => ∀ x, decodeNonNegativeInteger? c = some x → 256 ^ N ≤ x

theorem span_cons (bytes : Slice Std.U8) (start stop : Nat) (h : start < stop)
    (hs : stop ≤ bytes.val.length) :
    span bytes start stop =
      UInt8.ofNat (bytes.val[start]).val :: span bytes (start + 1) stop := by
  obtain ⟨k, hk⟩ : ∃ k, stop - start = k + 1 := ⟨stop - start - 1, by omega⟩
  rw [span, hk, drop_cons bytes start (by omega), List.take_succ_cons, span,
    show stop - (start + 1) = k by omega]

theorem span_nil (bytes : Slice Std.U8) (start : Nat) : span bytes start start = [] := by
  simp [span]

theorem span_length (bytes : Slice Std.U8) (start stop : Nat) (hs : stop ≤ bytes.val.length) :
    (span bytes start stop).length = stop - start := by
  simp only [span, List.length_take, List.length_drop, toBytes_len]; omega

theorem decode_one (b : UInt8) (h : ¬ b ≥ 0x80) :
    decodeNonNegativeInteger? [b] = some (octetsToInteger [b]) := by
  simp [decodeNonNegativeInteger?, octetsToInteger, h]

theorem decode_two (b c : UInt8) (l : Bytes) (h : ¬ b ≥ 0x80) :
    decodeNonNegativeInteger? (b :: c :: l) =
      if b = 0 ∧ c < 0x80 then none else some (octetsToInteger (b :: c :: l)) := by
  simp [decodeNonNegativeInteger?, h]

theorem decode_integer_spec (N : Std.Usize) (hN0 : 0 < N.val) (bytes : Slice Std.U8)
    (start stop : Std.Usize)
    (h1 : start.val ≤ stop.val) (h2 : stop.val ≤ bytes.val.length) :
    der.decode_integer N bytes start stop ⦃ r =>
      IntRes N.val (span bytes start.val stop.val) r ⦄ := by
  unfold der.decode_integer
  have hlb : bytes.val.length ≤ Usize.max := bytes.property
  by_cases h0 : start.val = stop.val
  · rw [ite_eq_left (show start = stop by scalar_tac), spec_ok]
    intro x hx
    rw [h0, span_nil] at hx
    simp [decodeNonNegativeInteger?] at hx
  rw [ite_eq_right (show ¬ start = stop by scalar_tac)]
  step as ⟨b0, hb0⟩
  have hs := span_cons bytes start.val stop.val (by omega) h2
  rw [← hb0] at hs
  by_cases hneg : 128 ≤ b0.val
  · rw [ite_eq_left (show b0 ≥ 128#u8 by scalar_tac), spec_ok]
    intro x hx
    have : UInt8.ofNat b0.val ≥ 0x80 := (ge128 b0).mpr hneg
    rw [hs] at hx
    simp only [decodeNonNegativeInteger?, this, ite_true] at hx
    cases hx
  rw [ite_eq_right (show ¬ b0 ≥ 128#u8 by scalar_tac)]
  have hb : ¬ UInt8.ofNat b0.val ≥ 0x80 := fun h => hneg ((ge128 b0).mp h)
  step as ⟨i1, hi1⟩
  have whole : decodeNonNegativeInteger? (span bytes start.val stop.val) =
        some (octetsToInteger (span bytes start.val stop.val)) →
      (stop.val - start.val = 1 ∨ UInt8.ofNat b0.val ≠ 0) →
      (if i1 > N then ok (core.result.Result.Err der.DerError.IntegerTooLarge)
        else do
          let a ← der.right_align N bytes start stop
          ok (core.result.Result.Ok a)) ⦃ r =>
        IntRes N.val (span bytes start.val stop.val) r ⦄ := by
    intro hdec hor
    by_cases hN : N.val < i1.val
    · rw [ite_eq_left (show i1 > N by scalar_tac), spec_ok]
      intro x hx
      rw [hdec] at hx
      cases hx
      rw [hs]
      refine le_trans (Nat.pow_le_pow_right (by norm_num) ?_)
        (octets_ge _ _ (hor.resolve_left (by omega)))
      rw [span_length _ _ _ h2]; omega
    · rw [ite_eq_right (show ¬ i1 > N by scalar_tac)]
      step with right_align_spec N bytes start stop h1 h2 (by omega) as ⟨a, ha⟩
      show decodeNonNegativeInteger? _ = _
      rw [hdec, ha]
  by_cases hlen : 2 ≤ stop.val - start.val
  swap
  · rw [ite_eq_right (show ¬ i1 ≥ 2#usize by scalar_tac)]
    have hone : span bytes (start.val + 1) stop.val = [] := by
      rw [show stop.val = start.val + 1 by omega, span_nil]
    refine whole ?_ (Or.inl (by omega))
    rw [hs, hone]
    exact decode_one _ hb
  rw [ite_eq_left (show i1 ≥ 2#usize by scalar_tac)]
  have hs2 := span_cons bytes (start.val + 1) stop.val (by omega) h2
  by_cases hz : b0.val = 0
  swap
  · rw [ite_eq_right (show ¬ b0 = 0#u8 by scalar_tac)]
    have hz' : UInt8.ofNat b0.val ≠ 0 := fun h => hz ((eq0 b0).mp h)
    refine whole ?_ (Or.inr hz')
    rw [hs, hs2, decode_two _ _ _ hb, ite_eq_right (fun h => hz' h.1)]
  rw [ite_eq_left (show b0 = 0#u8 by scalar_tac)]
  step as ⟨i2, hi2⟩
  step as ⟨b1, hb1⟩
  have hb1' : (bytes.val[start.val + 1]'(by omega)) = b1 := by rw [hb1]; simp only [hi2]
  rw [hb1'] at hs2
  have hz' : UInt8.ofNat b0.val = 0 := (eq0 b0).mpr hz
  by_cases hp : b1.val < 128
  · rw [ite_eq_left (show b1 < 128#u8 by rw [UScalar.lt_equiv]; simpa using hp), spec_ok]
    intro x hx
    rw [hs, hs2, decode_two _ _ _ hb, ite_eq_left ⟨hz', (lt128 b1).mpr hp⟩] at hx
    cases hx
  rw [ite_eq_right (show ¬ b1 < 128#u8 by rw [UScalar.lt_equiv]; simpa using hp)]
  have hdec : decodeNonNegativeInteger? (span bytes start.val stop.val) =
      some (octetsToInteger (span bytes i2.val stop.val)) := by
    rw [hs, hi2, hs2, decode_two _ _ _ hb, ite_eq_right (fun h => hp ((lt128 b1).mp h.2)),
      octets_cons, hz']
    simp
  step as ⟨i4, hi4⟩
  by_cases hN : N.val < i4.val
  · rw [ite_eq_left (show i4 > N from (UScalar.lt_equiv _ _).mpr hN), spec_ok]
    intro x hx
    rw [hdec] at hx
    cases hx
    rw [hi2, hs2]
    refine le_trans (Nat.pow_le_pow_right (by norm_num) ?_) (octets_ge _ _ ?_)
    · rw [span_length _ _ _ h2]; omega
    · intro h
      have := (eq0 b1).mp h
      omega
  · rw [ite_eq_right (show ¬ i4 > N from fun h => hN ((UScalar.lt_equiv _ _).mp h))]
    step with right_align_spec N bytes i2 stop (by omega) h2 (by omega) as ⟨a, ha⟩
    show decodeNonNegativeInteger? _ = _
    rw [hdec, ha]

/-! ## The signature -/

/-- `decodeSignature?` with its guards written out as matches. -/
theorem decodeSignature_match (b : Bytes) :
    decodeSignature? b =
      match decodeTlv? 0x30 b with
      | some (seq, []) =>
        match decodeTlv? 0x02 seq with
        | some (rc, rest) =>
          match decodeTlv? 0x02 rest with
          | some (sc, []) =>
            match decodeNonNegativeInteger? rc, decodeNonNegativeInteger? sc with
            | some r, some s => some ⟨r, s⟩
            | _, _ => none
          | _ => none
        | none => none
      | _ => none := by
  unfold decodeSignature?
  rcases decodeTlv? 0x30 b with _ | ⟨seq, _ | ⟨a, t⟩⟩
  · rfl
  · dsimp only
    show (decodeTlv? 0x02 seq).bind _ = _
    rcases decodeTlv? 0x02 seq with _ | ⟨rc, rest⟩
    · rfl
    · dsimp only
      show (decodeTlv? 0x02 rest).bind _ = _
      rcases decodeTlv? 0x02 rest with _ | ⟨sc, _ | ⟨a, t⟩⟩
      · rfl
      · dsimp only
        show (decodeNonNegativeInteger? rc).bind _ = _
        rcases decodeNonNegativeInteger? rc with _ | r
        · rfl
        · dsimp only
          show (decodeNonNegativeInteger? sc).bind _ = _
          rcases decodeNonNegativeInteger? sc with _ | s <;> rfl
      · rfl
  · rfl

/-- `decodeSignature?` step by step. -/
theorem decodeSignature_eq_some (b : Bytes) (r s : Nat) :
    decodeSignature? b = some ⟨r, s⟩ ↔ ∃ seq rc rest sc,
      decodeTlv? 0x30 b = some (seq, []) ∧ decodeTlv? 0x02 seq = some (rc, rest) ∧
      decodeTlv? 0x02 rest = some (sc, []) ∧ decodeNonNegativeInteger? rc = some r ∧
      decodeNonNegativeInteger? sc = some s := by
  rw [decodeSignature_match]
  constructor
  · intro h
    split at h
    · rename_i seq h1
      split at h
      · rename_i rc rest h2
        split at h
        · rename_i sc h3
          split at h
          · rename_i r' s' h4 h5
            cases h
            exact ⟨seq, rc, rest, sc, h1, h2, h3, h4, h5⟩
          · cases h
        · cases h
      · cases h
    · cases h
  · rintro ⟨seq, rc, rest, sc, h1, h2, h3, h4, h5⟩
    simp only [h1, h2, h3, h4, h5]

/-- A non-negative INTEGER below `256^N` has at most `N + 1` contents octets. -/
theorem integer_length_le {c : Bytes} {x N : Nat} (h : decodeNonNegativeInteger? c = some x)
    (hx : x < 256 ^ N) : c.length ≤ N + 1 := by
  rcases c with _ | ⟨b, _ | ⟨d, l⟩⟩
  · simp
  · simp
  · by_cases hb : b ≥ 0x80
    · simp [decodeNonNegativeInteger?, hb] at h
    rw [decode_two _ _ _ hb] at h
    split_ifs at h with hz
    cases h
    by_cases hb0 : b = 0
    · have hd : d ≠ 0 := by
        rintro rfl
        exact hz ⟨hb0, by decide⟩
      rw [octets_cons, hb0] at hx
      have := lt_of_le_of_lt (octets_ge d l hd) (by simpa using hx)
      have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 256)).mp this
      simp only [List.length_cons]; omega
    · have := lt_of_le_of_lt (octets_ge b (d :: l) hb0) hx
      have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 256)).mp this
      simp only [List.length_cons] at this ⊢; omega

/-- An encoding with contents below 65,536 octets has at most four octets before them. -/
theorem tlv_length_le {tag : UInt8} {b c rest : Bytes} (h : decodeTlv? tag b = some (c, rest))
    (hc : c.length < 65536) : b.length ≤ c.length + rest.length + 4 := by
  rcases b with _ | ⟨t, l⟩
  · simp [decodeTlv?] at h
  rw [decodeTlv_cons] at h
  split_ifs at h with ht
  rcases l with _ | ⟨f, l⟩
  · simp [decodeLength?] at h
  rw [decodeLength_cons] at h
  split_ifs at h with h1 h2 h3 h4
  · dsimp only at h
    split_ifs at h with h5
    cases h
    simp only [List.length_cons, List.length_take, List.length_drop]; omega
  · dsimp only at h
    split_ifs at h with h5
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    generalize f.toNat - 0x80 = n at *
    push Not at h4
    have hlt : octetsToInteger (l.take n) < 256 ^ 2 := by
      rw [List.length_take] at hc; omega
    have hn : n ≤ 2 := by
      by_contra hn
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rcases l with _ | ⟨g, l⟩
      · simp at h3
      rw [List.take_succ_cons] at h4 hlt
      have := lt_of_le_of_lt (octets_ge g _ (by simpa using h4.1)) hlt
      have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 256)).mp this
      rw [List.length_take] at this
      simp only [List.length_cons] at h3
      omega
    simp only [List.length_cons, List.length_take, List.length_drop]; omega

/-- The integer of a big-endian octet array. -/
def beVal {N : Std.Usize} (a : Array Std.U8 N) : Nat :=
  octetsToInteger (a.val.map fun b => UInt8.ofNat b.val)

/-- **`decode_signature::<N>` is the specification's DER decoder for integers of `N` octets**: it
returns `(r, s)` exactly when the input is the DER encoding of two integers below `256^N`, and
then those integers, big-endian. -/
theorem decode_signature_spec (N : Std.Usize) (hN0 : 0 < N.val) (hN : N.val ≤ 32000)
    (input : Slice Std.U8) :
    der.decode_signature N input ⦃ res =>
      match res with
      | .Ok (r, s) => decodeSignature? (toBytes input) = some ⟨beVal r, beVal s⟩
      | .Err _ => ∀ r s, decodeSignature? (toBytes input) = some ⟨r, s⟩ →
          ¬ (r < 256 ^ N.val ∧ s < 256 ^ N.val) ⦄ := by
  unfold der.decode_signature
  -- what the lengths of a fitting signature are
  have fit : ∀ r s, decodeSignature? (toBytes input) = some ⟨r, s⟩ →
      r < 256 ^ N.val ∧ s < 256 ^ N.val → ∃ seq rc rest sc,
        decodeTlv? 0x30 (toBytes input) = some (seq, []) ∧ decodeTlv? 0x02 seq = some (rc, rest) ∧
        decodeTlv? 0x02 rest = some (sc, []) ∧ decodeNonNegativeInteger? rc = some r ∧
        decodeNonNegativeInteger? sc = some s ∧ seq.length < 65536 ∧ rc.length < 65536 ∧
        sc.length < 65536 := by
    intro r s h ⟨hr, hs⟩
    obtain ⟨seq, rc, rest, sc, h1, h2, h3, h4, h5⟩ := (decodeSignature_eq_some _ r s).mp h
    have l4 := integer_length_le h4 hr
    have l5 := integer_length_le h5 hs
    have l3 := tlv_length_le h3 (by omega)
    have l2 := tlv_length_le h2 (by omega)
    simp only [List.length_nil] at l3
    exact ⟨seq, rc, rest, sc, h1, h2, h3, h4, h5, by omega, by omega, by omega⟩
  have hL := toBytes_len input
  have e30 : UInt8.ofNat der.TAG_SEQUENCE.val = 0x30 := by simp [der.TAG_SEQUENCE]
  have e02 : UInt8.ofNat der.TAG_INTEGER.val = 0x02 := by simp [der.TAG_INTEGER]
  step with decode_tlv_spec input 0#usize der.TAG_SEQUENCE as ⟨r0, h0⟩
  rw [e30] at h0
  cases r0 with
  | Err e =>
    simp only [spec_ok]
    intro r s h hfit
    obtain ⟨seq, rc, rest, sc, h1, -, -, -, -, l, -⟩ := fit r s h hfit
    have := h0 seq [] (by simpa using h1)
    omega
  | Ok found =>
  obtain ⟨seq_start, seq_end⟩ := found
  obtain ⟨-, hse, hel, hd0⟩ := h0
  simp only [List.drop_zero] at hd0
  simp only [bne_iff_ne]
  show (if seq_end ≠ input.len then _ else _) ⦃ _ ⦄
  by_cases hend : seq_end.val = input.val.length
  swap
  · have : seq_end ≠ input.len := by intro h; apply hend; rw [h]; simp
    rw [ite_eq_left this, spec_ok]
    intro r s h hfit
    obtain ⟨seq, rc, rest, sc, h1, -⟩ := fit r s h hfit
    rw [hd0] at h1
    simp only [Option.some.injEq, Prod.mk.injEq, List.drop_eq_nil_iff, hL] at h1
    omega
  have hend' : seq_end = input.len := by apply UScalar.eq_of_val_eq; rw [hend]; simp
  rw [ite_eq_right (not_not.mpr hend')]
  have hseq : span input seq_start.val seq_end.val = (toBytes input).drop seq_start.val := by
    rw [span, List.take_of_length_le]; rw [List.length_drop]; omega
  rw [hseq, List.drop_eq_nil_of_le (show (toBytes input).length ≤ seq_end.val by omega)] at hd0
  step with decode_tlv_spec input seq_start der.TAG_INTEGER as ⟨r1, h1⟩
  rw [e02] at h1
  cases r1 with
  | Err e =>
    simp only [spec_ok]
    intro r s h hfit
    obtain ⟨seq, rc, rest, sc, g1, g2, -, -, -, -, l, -⟩ := fit r s h hfit
    rw [hd0] at g1
    simp only [Option.some.injEq, Prod.mk.injEq, and_true] at g1
    rw [← g1] at g2
    have := h1 rc rest g2
    omega
  | Ok found1 =>
  obtain ⟨r_start, r_end⟩ := found1
  obtain ⟨-, hrs, hrl, hd1⟩ := h1
  dsimp only
  step with decode_tlv_spec input r_end der.TAG_INTEGER as ⟨r2, h2⟩
  rw [e02] at h2
  cases r2 with
  | Err e =>
    simp only [spec_ok]
    intro r s h hfit
    obtain ⟨seq, rc, rest, sc, g1, g2, g3, -, -, -, -, l⟩ := fit r s h hfit
    rw [hd0] at g1
    simp only [Option.some.injEq, Prod.mk.injEq, and_true] at g1
    rw [← g1, hd1] at g2
    simp only [Option.some.injEq, Prod.mk.injEq] at g2
    rw [← g2.2] at g3
    have := h2 sc [] g3
    omega
  | Ok found2 =>
  obtain ⟨s_start, s_end⟩ := found2
  obtain ⟨-, hss, hsl, hd2⟩ := h2
  dsimp only
  show (if s_end ≠ seq_end then _ else _) ⦃ _ ⦄
  -- what the specification decodes to from here on
  have dec : ∀ r s, decodeSignature? (toBytes input) = some ⟨r, s⟩ ↔
      s_end.val = input.val.length ∧
      decodeNonNegativeInteger? (span input r_start.val r_end.val) = some r ∧
      decodeNonNegativeInteger? (span input s_start.val s_end.val) = some s := by
    intro r s
    rw [decodeSignature_eq_some]
    constructor
    · rintro ⟨seq, rc, rest, sc, g1, g2, g3, g4, g5⟩
      rw [hd0] at g1
      simp only [Option.some.injEq, Prod.mk.injEq, and_true] at g1
      rw [← g1, hd1] at g2
      simp only [Option.some.injEq, Prod.mk.injEq] at g2
      rw [← g2.2, hd2] at g3
      simp only [Option.some.injEq, Prod.mk.injEq, List.drop_eq_nil_iff, hL] at g3
      exact ⟨by omega, by rw [g2.1]; exact g4, by rw [g3.1]; exact g5⟩
    · rintro ⟨g1, g2, g3⟩
      refine ⟨_, _, _, _, hd0, hd1, ?_, g2, g3⟩
      rw [hd2, List.drop_eq_nil_of_le (by omega)]
  by_cases hse' : s_end.val = input.val.length
  swap
  · have : s_end ≠ seq_end := by intro h; apply hse'; rw [h, hend]
    rw [ite_eq_left this, spec_ok]
    intro r s h _
    exact hse' ((dec r s).mp h).1
  have : s_end = seq_end := by apply UScalar.eq_of_val_eq; omega
  rw [ite_eq_right (not_not.mpr this)]
  step with decode_integer_spec N hN0 input r_start r_end hrs hrl as ⟨r3, h3⟩
  cases r3 with
  | Err e =>
    simp only [spec_ok]
    intro r s h hfit
    have := h3 r ((dec r s).mp h).2.1
    omega
  | Ok value =>
  dsimp only
  step with decode_integer_spec N hN0 input s_start s_end hss hsl as ⟨r4, h4⟩
  cases r4 with
  | Err e =>
    simp only [spec_ok]
    intro r s h hfit
    have := h4 s ((dec r s).mp h).2.2
    omega
  | Ok value1 =>
    simp only [spec_ok]
    exact (dec _ _).mpr ⟨hse', h3, h4⟩

end ecc_ecdsa.Der
