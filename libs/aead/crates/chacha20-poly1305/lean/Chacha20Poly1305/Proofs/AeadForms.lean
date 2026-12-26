import Chacha20Poly1305.Proofs.Encrypt
import AeadCiphers.Proofs.Ct
import AeadCiphers.Proofs.VecForms

/-!
# The shapes ChaCha20-Poly1305's functions share on every target

`seal`, `open` and the vector forms are the same code on each target, but each extraction has its
own `Error` type and its own keystream and MAC. The theorems here prove each shape once, for any
error type and any functions that meet the specifications of the keystream, the MAC and the length
check. `Aead.lean`, `X86Aead.lean` and `Wasm32Aead.lean` apply them. The vector forms are
aead-ciphers' (`AeadCiphers/Proofs/VecForms.lean`).
-/

open Aeneas Aeneas.Std Result
open chacha20_poly1305
open aead_ciphers (ld1Octets st1Octets st1Octets_length st1Into st1Into_length)
open Chacha20Poly1305.Poly1305 Chacha20Poly1305.Keystream Chacha20Poly1305.Encrypt
open AeadCiphers.VecForms

namespace Chacha20Poly1305.Aead

theorem bytesOf_append (a b : List Std.U8) : bytesOf (a ++ b) = bytesOf a ++ bytesOf b := by
  apply ByteArray.ext
  simp [bytesOf, ByteArray.data_append]

theorem usize_lt_64 (n : Std.Usize) : n.val < 2 ^ 64 := by
  have hn := n.hBounds
  have : UScalarTy.Usize.numBits ≤ 64 := by
    simp only [UScalarTy.numBits]; rcases System.Platform.numBits_eq with h | h <;> simp [h]
  calc n.val < 2 ^ UScalarTy.Usize.numBits := hn
    _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) this

theorem aad_fits (aad : Slice Std.U8) :
    ¬ Aead.Spec.ChaCha20Poly1305.aMax < (bytesOf aad.val).size := by
  rw [bytesOf_size]
  have h : aad.val.length < 2 ^ 64 := by
    have := usize_lt_64 (Slice.len aad); simpa using this
  simp only [Aead.Spec.ChaCha20Poly1305.aMax]
  omega

theorem encrypt_eq (key : Vector UInt8 32) (nonce : Vector UInt8 12) (aad pt ct : ByteArray)
    (h1 : ¬ Aead.Spec.ChaCha20Poly1305.pMax < pt.size)
    (h2 : ¬ Aead.Spec.ChaCha20Poly1305.aMax < aad.size)
    (he : Aead.Spec.ChaCha20.encrypt key 1 nonce pt = some ct) :
    Aead.Spec.ChaCha20Poly1305.encrypt key nonce aad pt = some (ct, Aead.Spec.Poly1305.mac
      (Aead.Spec.ChaCha20Poly1305.macData aad ct)
      (Aead.Spec.ChaCha20Poly1305.poly1305KeyGen key nonce)) := by
  unfold Aead.Spec.ChaCha20Poly1305.encrypt
  rw [if_neg (not_or.mpr ⟨h1, h2⟩)]
  simp only [he]
  rfl

theorem pmax_fits (n : Nat) (h : n ≤ Aead.Spec.ChaCha20Poly1305.pMax) :
    (1#u32).val + (n + 63) / 64 ≤ 2 ^ 32 := by
  simp only [Aead.Spec.ChaCha20Poly1305.pMax] at h
  simp
  omega

theorem wd_one : Chacha20Poly1305.ChaCha20.wd 1#u32 = 1 := rfl

/-- A received tag as the spec's tag. -/
def tagVec (t : Array Std.U8 16#usize) : Vector UInt8 16 := ⟨(t.val.map toU8).toArray, by simp⟩

theorem toU8_inj (a b : Std.U8) (h : toU8 a = toU8 b) : a = b := by
  have hb : a.bv = b.bv := congrArg UInt8.toBitVec h
  cases a; cases b
  cases hb; rfl

theorem decrypt_eq (key : Vector UInt8 32) (nonce : Vector UInt8 12) (aad ct : ByteArray)
    (tag : Vector UInt8 16)
    (h1 : ¬ Aead.Spec.ChaCha20Poly1305.pMax < ct.size)
    (h2 : ¬ Aead.Spec.ChaCha20Poly1305.aMax < aad.size) :
    Aead.Spec.ChaCha20Poly1305.decrypt key nonce aad ct tag =
      if Aead.Spec.Poly1305.mac (Aead.Spec.ChaCha20Poly1305.macData aad ct)
          (Aead.Spec.ChaCha20Poly1305.poly1305KeyGen key nonce) = tag
      then Aead.Spec.ChaCha20.encrypt key 1 nonce ct else none := by
  unfold Aead.Spec.ChaCha20Poly1305.decrypt
  rw [if_neg (not_or.mpr ⟨h1, h2⟩)]
  by_cases hm : Aead.Spec.Poly1305.mac (Aead.Spec.ChaCha20Poly1305.macData aad ct)
      (Aead.Spec.ChaCha20Poly1305.poly1305KeyGen key nonce) = tag
  · rw [if_pos hm]
    simp only [hm, ne_eq, not_true_eq_false, if_false]
  · rw [if_neg hm]
    simp only [ne_eq, hm, not_false_eq_true, if_true]
    rfl

theorem chacha_encrypt_size (key : Vector UInt8 32) (c : UInt32) (nonce : Vector UInt8 12)
    (pt ct : ByteArray) (h : Aead.Spec.ChaCha20.encrypt key c nonce pt = some ct) :
    ct.size = pt.size := by
  by_cases hf : c.toNat + (pt.size + 63) / 64 ≤ 2 ^ 32
  · rw [encrypt_some _ _ _ _ hf] at h
    cases h
    simp only [ByteArray.size, List.size_toArray, List.length_map, List.length_range]
  · unfold Aead.Spec.ChaCha20.encrypt at h
    rw [if_pos (by omega)] at h
    cases h

theorem aead_encrypt_size (key : Vector UInt8 32) (nonce : Vector UInt8 12) (aad pt ct : ByteArray)
    (tag : Vector UInt8 16)
    (h : Aead.Spec.ChaCha20Poly1305.encrypt key nonce aad pt = some (ct, tag)) :
    ct.size = pt.size := by
  unfold Aead.Spec.ChaCha20Poly1305.encrypt at h
  split at h
  · cases h
  · revert h
    cases he : Aead.Spec.ChaCha20.encrypt key 1 nonce pt with
    | none => intro h; cases h
    | some c =>
      intro h
      cases h
      exact chacha_encrypt_size _ _ _ _ _ he

theorem toBytes_tag (t : Array Std.U8 16#usize) (tag : Vector UInt8 16)
    (h : t.val.map toU8 = tag.toList) : Aead.Spec.toBytes tag = bytesOf t.val := by
  apply ByteArray.ext
  simp only [Aead.Spec.toBytes, bytesOf, h, Vector.toArray_toList]

/-! ## `seal` and `open` -/

/-- What sealing `buf` returns where the spec's encryption is `E`: the ciphertext in place and the
tag, or the error `tooLong` with the buffer untouched. -/
def Sealed {ε : Type} (tooLong : ε) (E : Option (ByteArray × Vector UInt8 16)) (buf : Slice Std.U8)
    (r : core.result.Result (Array Std.U8 16#usize) ε × Slice Std.U8) : Prop :=
  match E with
  | some (ct, tag) => ∃ t, r.1 = .Ok t ∧ bytesOf r.2.val = ct ∧ t.val.map toU8 = tag.toList
  | none => r.1 = .Err tooLong ∧ r.2 = buf

/-- What opening `buf` returns where the spec's decryption is `D`: the plaintext in place, or
`tooLong` with the buffer untouched, or `unauthentic` with the buffer zeroed. -/
def Opened {ε : Type} (tooLong unauthentic : ε) (D : Option ByteArray) (buf : Slice Std.U8)
    (r : core.result.Result Unit ε × Slice Std.U8) : Prop :=
  match D with
  | some pt => r.1 = .Ok () ∧ bytesOf r.2.val = pt
  | none =>
    if Aead.Spec.ChaCha20Poly1305.pMax < buf.length then r.1 = .Err tooLong ∧ r.2 = buf
    else r.1 = .Err unauthentic ∧ r.2.val = List.replicate buf.length 0#u8

/-- The length check's result. -/
def lengthResult {ε : Type} (tooLong : ε) (n : Nat) : core.result.Result Unit ε :=
  if n ≤ Aead.Spec.ChaCha20Poly1305.pMax then .Ok () else .Err tooLong

/-- The code of `seal`, for the length check `cl`, the one-time key `otk`, the keystream `xk` from
block 1 and the MAC `tg`. -/
def sealForm {ε : Type} (buf : Slice Std.U8) (cl : Result (core.result.Result Unit ε))
    (otk : Result (Array Std.U8 32#usize)) (xk : Result (Slice Std.U8))
    (tg : Array Std.U8 32#usize → Slice Std.U8 → Result (Array Std.U8 16#usize)) :
    Result (core.result.Result (Array Std.U8 16#usize) ε × Slice Std.U8) := do
  let r ← cl
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let k ← otk
    let b ← xk
    let t ← tg k b
    ok (core.result.Result.Ok t, b)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      (Array Std.U8 16#usize) (core.convert.FromSame ε) residual
    ok (r1, buf)

/-- `seal`: section 2.8.1's `chacha20_aead_encrypt`, for the length check `cl`, the one-time key
`otk`, the keystream `xk` from block 1 and the MAC `tg`. -/
theorem seal_form {ε : Type} (tooLong : ε) (key : Vector UInt8 32) (nonce : Vector UInt8 12)
    (aad buf : Slice Std.U8) (cl : Result (core.result.Result Unit ε))
    (otk : Result (Array Std.U8 32#usize)) (xk : Result (Slice Std.U8))
    (tg : Array Std.U8 32#usize → Slice Std.U8 → Result (Array Std.U8 16#usize))
    (hcl : cl ⦃ r => r = lengthResult tooLong buf.length ⦄)
    (hotk : otk ⦃ k => keyVec k = Aead.Spec.ChaCha20Poly1305.poly1305KeyGen key nonce ⦄)
    (hxk : buf.length ≤ Aead.Spec.ChaCha20Poly1305.pMax → xk ⦃ b =>
      Aead.Spec.ChaCha20.encrypt key 1 nonce (bytesOf buf.val) = some (bytesOf b.val) ⦄)
    (htg : ∀ k ct, tg k ct ⦃ t => t.val.map toU8 = (Aead.Spec.Poly1305.mac
      (Aead.Spec.ChaCha20Poly1305.macData (bytesOf aad.val) (bytesOf ct.val)) (keyVec k)).toList ⦄) :
    sealForm buf cl otk xk tg ⦃ r =>
      Sealed tooLong (Aead.Spec.ChaCha20Poly1305.encrypt key nonce (bytesOf aad.val)
        (bytesOf buf.val)) buf r ⦄ := by
  unfold sealForm
  apply WP.spec_bind hcl
  rintro c rfl
  by_cases hp : buf.length ≤ Aead.Spec.ChaCha20Poly1305.pMax
  · simp only [lengthResult, if_pos hp, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply WP.spec_bind hotk
    intro k hk
    apply WP.spec_bind (hxk hp)
    intro b hb
    apply WP.spec_bind (htg k b)
    intro t ht
    have hns : ¬ Aead.Spec.ChaCha20Poly1305.pMax < (bytesOf buf.val).size := by
      rw [bytesOf_size]; simp only [Slice.length] at hp; omega
    rw [encrypt_eq _ _ _ _ _ hns (aad_fits aad) hb, ← hk]
    simp only [WP.spec_ok]
    exact ⟨t, rfl, rfl, ht⟩
  · simp only [lengthResult, if_neg hp, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, WP.spec_ok]
    have hs : Aead.Spec.ChaCha20Poly1305.pMax < (bytesOf buf.val).size := by
      rw [bytesOf_size]; simp only [Slice.length] at hp; omega
    simp [Sealed, Aead.Spec.ChaCha20Poly1305.encrypt, hs]

/-- The code of `open`, for the same parts as `sealForm`. -/
def openForm {ε : Type} (unauthentic : ε) (buf : Slice Std.U8) (expected : Array Std.U8 16#usize)
    (len : Std.Usize) (cl : Result (core.result.Result Unit ε))
    (otk : Result (Array Std.U8 32#usize)) (xk : Result (Slice Std.U8))
    (tg : Array Std.U8 32#usize → Slice Std.U8 → Result (Array Std.U8 16#usize)) :
    Result (core.result.Result Unit ε × Slice Std.U8) := do
  let r ← cl
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let k ← otk
    let computed ← tg k buf
    let b ← aead_ciphers.ct.tags_equal computed expected len
    if b
    then
      let buffer1 ← xk
      ok (core.result.Result.Ok (), buffer1)
    else
      let buffer1 ← aead_ciphers.ct.clear buf
      ok (core.result.Result.Err unauthentic, buffer1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Unit (core.convert.FromSame ε) residual
    ok (r1, buf)

/-- `open`: section 2.8's decryption, for the same parts as `seal_form`. -/
theorem open_form {ε : Type} (tooLong unauthentic : ε) (key : Vector UInt8 32)
    (nonce : Vector UInt8 12) (aad buf : Slice Std.U8) (expected : Array Std.U8 16#usize)
    (len : Std.Usize) (hlen : len.val = 16) (cl : Result (core.result.Result Unit ε))
    (otk : Result (Array Std.U8 32#usize)) (xk : Result (Slice Std.U8))
    (tg : Array Std.U8 32#usize → Slice Std.U8 → Result (Array Std.U8 16#usize))
    (hcl : cl ⦃ r => r = lengthResult tooLong buf.length ⦄)
    (hotk : otk ⦃ k => keyVec k = Aead.Spec.ChaCha20Poly1305.poly1305KeyGen key nonce ⦄)
    (hxk : buf.length ≤ Aead.Spec.ChaCha20Poly1305.pMax → xk ⦃ b =>
      Aead.Spec.ChaCha20.encrypt key 1 nonce (bytesOf buf.val) = some (bytesOf b.val) ⦄)
    (htg : ∀ k ct, tg k ct ⦃ t => t.val.map toU8 = (Aead.Spec.Poly1305.mac
      (Aead.Spec.ChaCha20Poly1305.macData (bytesOf aad.val) (bytesOf ct.val)) (keyVec k)).toList ⦄) :
    openForm unauthentic buf expected len cl otk xk tg ⦃ r =>
      Opened tooLong unauthentic (Aead.Spec.ChaCha20Poly1305.decrypt key nonce (bytesOf aad.val)
        (bytesOf buf.val) (tagVec expected)) buf r ⦄ := by
  unfold openForm
  apply WP.spec_bind hcl
  rintro c rfl
  by_cases hp : buf.length ≤ Aead.Spec.ChaCha20Poly1305.pMax
  · simp only [lengthResult, if_pos hp, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply WP.spec_bind hotk
    intro k hk
    apply WP.spec_bind (htg k buf)
    intro t ht
    apply WP.spec_bind (AeadCiphers.Ct.tags_equal_spec t expected len (by omega))
    intro b hb
    have hns : ¬ Aead.Spec.ChaCha20Poly1305.pMax < (bytesOf buf.val).size := by
      rw [bytesOf_size]; simp only [Slice.length] at hp; omega
    rw [decrypt_eq _ _ _ _ _ hns (aad_fits aad), ← hk]
    have htl : t.val.length = 16 := by simp
    have hel : expected.val.length = 16 := by simp
    have hiff : (Aead.Spec.Poly1305.mac (Aead.Spec.ChaCha20Poly1305.macData (bytesOf aad.val)
        (bytesOf buf.val)) (keyVec k) = tagVec expected) ↔ t.val = expected.val := by
      rw [← Vector.toList_inj, ← ht]
      simp only [tagVec, Vector.toList_mk]
      exact List.map_inj_right toU8_inj
    have hb' : b = decide (t.val = expected.val) := by
      rw [hb, hlen]
      simp only [List.take_of_length_le (Nat.le_of_eq htl),
        List.take_of_length_le (Nat.le_of_eq hel)]
    subst hb'
    by_cases hm : t.val = expected.val
    · simp only [hm, decide_true, if_true]
      apply WP.spec_bind (hxk hp)
      intro b1 hb1
      rw [if_pos (hiff.mpr hm), hb1]
      simp only [WP.spec_ok, Opened, and_self]
    · simp only [hm, decide_false, Bool.false_eq_true, if_false]
      unfold aead_ciphers.ct.clear
      apply WP.spec_bind (core.slice.Slice.fill.spec core.clone.CloneU8 buf 0#u8 (by simp))
      rintro z ⟨hzl, hz⟩
      rw [if_neg (fun h => hm (hiff.mp h))]
      have hn : ¬ Aead.Spec.ChaCha20Poly1305.pMax < buf.length := by omega
      simp only [WP.spec_ok, Opened, if_neg hn]
      exact ⟨trivial, hz⟩
  · simp only [lengthResult, if_neg hp, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, WP.spec_ok]
    have hs : Aead.Spec.ChaCha20Poly1305.pMax < (bytesOf buf.val).size := by
      rw [bytesOf_size]; simp only [Slice.length] at hp; omega
    have hl : Aead.Spec.ChaCha20Poly1305.pMax < buf.length := by omega
    simp [Opened, Aead.Spec.ChaCha20Poly1305.decrypt, hs, hl]

/-- What the vector `seal` returns where the spec's encryption is `E`: the ciphertext followed by
its tag, or the error `tooLong`. -/
def SealedVec {ε : Type} (tooLong : ε) (E : Option (ByteArray × Vector UInt8 16))
    (r : core.result.Result (alloc.vec.Vec Std.U8) ε) : Prop :=
  match E with
  | some (ct, tag) => ∃ v, r = .Ok v ∧ bytesOf v.val = ct ++ Aead.Spec.toBytes tag
  | none => r = .Err tooLong

/-- What the vector `open` returns where the spec's decryption of a ciphertext and its tag is `D`:
the plaintext, or the error `open_in_place_detached` names. An input shorter than a tag is
`unauthentic`. -/
def OpenedVec {ε : Type} (tooLong unauthentic : ε)
    (D : ByteArray → Vector UInt8 16 → Option ByteArray) (sealed : Slice Std.U8)
    (r : core.result.Result (alloc.vec.Vec Std.U8) ε) : Prop :=
  if h : 16 ≤ sealed.length then
    match D (bytesOf (sealed.val.take (sealed.length - 16))) (tagVec (lastTag sealed h)) with
    | some pt => ∃ v, r = .Ok v ∧ bytesOf v.val = pt
    | none => r = .Err (if Aead.Spec.ChaCha20Poly1305.pMax < sealed.length - 16 then tooLong
        else unauthentic)
  else r = .Err unauthentic

/-- `seal_vec_form` for a `seal_in_place_detached` that meets `Sealed`. -/
theorem seal_vec_of_sealed {ε : Type} (tooLong : ε) (pt : Slice Std.U8)
    (hpt : pt.length + 32 ≤ Usize.max) (E : ByteArray → Option (ByteArray × Vector UInt8 16))
    (hsz : ∀ ct tag, E (bytesOf pt.val) = some (ct, tag) → ct.size = pt.length)
    (f : Slice Std.U8 → Result (core.result.Result (Array Std.U8 16#usize) ε × Slice Std.U8))
    (hf : ∀ b : Slice Std.U8, f b ⦃ r => Sealed tooLong (E (bytesOf b.val)) b r ⦄)
    (sv : alloc.vec.Vec Std.U8 → core.result.Result (Array Std.U8 16#usize) ε →
      Result (core.result.Result (alloc.vec.Vec Std.U8) ε))
    (hok : ∀ v t, sv v (.Ok t) = (do
      let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v t.to_slice
      ok (.Ok v1)))
    (herr : ∀ v e, sv v (.Err e) ⦃ r => r = .Err e ⦄) :
    (do
      let out ← aead_ciphers.vector.seal_buffer pt
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
      let (sealed, s1) ← f s
      let out1 := deref_mut_back s1
      sv out1 sealed) ⦃ r => SealedVec tooLong (E (bytesOf pt.val)) r ⦄ := by
  refine WP.spec_mono (seal_vec_form pt hpt
    (fun c t => ∃ ct tag, E (bytesOf pt.val) = some (ct, tag) ∧ bytesOf c = ct ∧
      t.val.map toU8 = tag.toList)
    (fun e => E (bytesOf pt.val) = none ∧ e = tooLong) f ?_ sv hok herr) ?_
  · intro b hb
    refine WP.spec_mono (hf b) ?_
    rintro ⟨r1, r2⟩ hr
    rw [hb] at hr
    unfold Sealed at hr
    cases hE : E (bytesOf pt.val) with
    | none =>
      rw [hE] at hr
      obtain ⟨h1, -⟩ := hr
      simp only at h1
      subst h1
      exact ⟨rfl, rfl⟩
    | some p =>
      obtain ⟨ct, tag⟩ := p
      rw [hE] at hr
      obtain ⟨t, h1, h2, h3⟩ := hr
      simp only at h1 h2
      subst h1
      refine ⟨?_, ct, tag, rfl, h2, h3⟩
      rw [← hsz ct tag hE, ← h2, bytesOf_size]
  · intro r hr
    cases r with
    | Err e =>
      obtain ⟨hE, rfl⟩ := hr
      rw [hE]
      rfl
    | Ok v =>
      obtain ⟨c, t, hv, ct, tag, hE, hc, ht⟩ := hr
      rw [hE]
      refine ⟨v, rfl, ?_⟩
      rw [hv, bytesOf_append, hc, toBytes_tag t tag ht]

/-- `open_vec_form` for an `open_in_place_detached` that meets `Opened`. -/
theorem open_vec_of_opened {ε : Type} (tooLong unauthentic : ε) (sealed : Slice Std.U8)
    (D : ByteArray → Vector UInt8 16 → Option ByteArray)
    (f : Slice Std.U8 → Array Std.U8 16#usize → Result (core.result.Result Unit ε × Slice Std.U8))
    (hf : ∀ b tag, f b tag ⦃ r =>
      Opened tooLong unauthentic (D (bytesOf b.val) (tagVec tag)) b r ⦄) :
    openVecForm unauthentic sealed f ⦃ r =>
      OpenedVec tooLong unauthentic D sealed r ⦄ := by
  refine WP.spec_mono (open_vec_form unauthentic sealed
    (fun c t p => D (bytesOf c) (tagVec t) = some (bytesOf p))
    (fun c t e => D (bytesOf c) (tagVec t) = none ∧
      e = if Aead.Spec.ChaCha20Poly1305.pMax < c.length then tooLong else unauthentic) f ?_) ?_
  · intro b tag
    refine WP.spec_mono (hf b tag) ?_
    rintro ⟨r1, r2⟩ hr
    unfold Opened at hr
    cases hD : D (bytesOf b.val) (tagVec tag) with
    | none =>
      rw [hD] at hr
      simp only at hr
      split at hr <;> rename_i hl <;> obtain ⟨rfl, -⟩ := hr
      · exact ⟨rfl, (if_pos hl).symm⟩
      · exact ⟨rfl, (if_neg hl).symm⟩
    | some pt =>
      rw [hD] at hr
      obtain ⟨h1, h2⟩ := hr
      simp only at h1 h2
      subst h1
      simp only [h2]
  · intro r hr
    unfold OpenedVec
    split
    · rename_i h
      rw [dif_pos h] at hr
      cases r with
      | Err e =>
        obtain ⟨hD, he⟩ := hr
        rw [hD, he, List.length_take,
          Nat.min_eq_left (show sealed.length - 16 ≤ sealed.val.length from Nat.sub_le _ _)]
      | Ok v =>
        simp only at hr
        rw [hr]
        exact ⟨v, rfl, rfl⟩
    · rename_i h
      rw [dif_neg h] at hr
      exact hr

end Chacha20Poly1305.Aead
