import AesGcm.Proofs.GcmTag
import AeadCiphers.Proofs.SealedVec
import AeadCiphers.Proofs.VecForms

/-!
# The shape AES-GCM's functions share on every target

`Gcm::seal` and `Gcm::open` are the same code on each target, but each extraction has its own
`Error` type and its own AES and GHASH backends. `seal_form` and `open_form` prove that code once
against SP 800-38D sections 7.1 and 7.2, for a 96-bit IV and a 128-bit tag, for any error type and
any `gctr` and tag that meet their specifications. `GcmAead.lean`, `X86Gcm.lean` and
`Wasm32Gcm.lean` apply them.
-/

open Aeneas Aeneas.Std Result
open aes_gcm

namespace AesGcm.GcmForms

open Aead.Spec Aead.Spec.Gcm AesGcm.Gf128 AesGcm.GhashHash AesGcm.GcmCtr
  AesGcm.GcmGctr AesGcm.GcmSeal AesGcm.AesKey

/-- Section 5.2.1.1's bounds on `P` and `A` in octets: `8 · len ≤ 2^39 - 256` and
`8 · len ≤ 2^64 - 1`. -/
def LengthsOk (text aad : Nat) : Prop := text ≤ 2 ^ 36 - 32 ∧ aad ≤ 2 ^ 61 - 1

theorem gctr_size (ciph : Block → Block) (ICB : Block) (X : ByteArray) :
    (gctr ciph ICB X).size = X.size := by
  have := congrArg List.length (gctr_data ciph ICB X)
  simpa [gctrList] using this

/-- Algorithm 4 step 6 for a 128-bit tag: `GCTR_K(J_0, S)` of one block is `S ⊕ CIPH_K(J_0)`. -/
theorem gctr_block (ciph : Block → Block) (J S : Block) :
    slice (gctr ciph J (toBytes S)) 0 (128 / 8) =
      toBytes (Vector.zipWith (· ^^^ ·) S (ciph J)) := by
  have hs : (toBytes S).size = 16 := by simp [toBytes, ByteArray.size]
  have hg : (gctr ciph J (toBytes S)).size = 16 := by rw [gctr_size, hs]
  apply ByteArray.ext
  apply Array.ext'
  rw [slice, ByteArray.data_extract, Array.toList_extract, gctr_data, gctrList, hs,
    show 128 / 8 = 16 from rfl, List.extract_eq_take_drop, List.drop_zero,
    List.take_of_length_le (by simp)]
  apply List.ext_getElem
  · simp [toBytes]
  · intro j h1 h2
    have hj : j < 16 := by simpa using h1
    simp only [List.getElem_map, List.getElem_range, ks, Nat.div_eq_of_lt hj,
      Function.iterate_zero, id]
    simp [toBytes, ByteArray.get!, hj, Nat.mod_eq_of_lt hj]

theorem bytesOf_blk (a : Std.Array Std.U8 16#usize) : bytesOf a.val = toBytes (blk a) := rfl

theorem tag128 : (128 : Nat) ∈ tagLengths := by decide

theorem supported_iff (IV P A : ByteArray) (hIV : IV.size = 12) :
    supported IV P A = true ↔ LengthsOk P.size A.size := by
  simp only [supported, LengthsOk, hIV, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- Algorithm 4 for a 96-bit IV and a 128-bit tag, once its inputs are supported. -/
theorem encrypt_some (ciph : Block → Block) (IV P A : ByteArray) (J S' : Block)
    (hIV : IV.size = 12) (hl : LengthsOk P.size A.size) (hJ : j0 (ciph (ofInt 0)) IV = some J)
    (hS : S (ciph (ofInt 0)) A (gctr ciph (inc32 J) P) = some S') :
    encrypt ciph 128 IV P A =
      some (gctr ciph (inc32 J) P, toBytes (Vector.zipWith (· ^^^ ·) S' (ciph J))) := by
  have hs := (supported_iff IV P A hIV).mpr hl
  simp [encrypt, tag128, hs, hJ, hS]
  exact gctr_block ciph J S'

theorem encrypt_none (ciph : Block → Block) (IV P A : ByteArray) (hIV : IV.size = 12)
    (hl : ¬ LengthsOk P.size A.size) : encrypt ciph 128 IV P A = none := by
  have hs : supported IV P A = false := by
    rw [← Bool.not_eq_true, supported_iff IV P A hIV]; exact hl
  simp [encrypt, hs]

/-- Algorithm 5 for a 96-bit IV and a 128-bit tag, once its inputs are supported. -/
theorem decrypt_some (ciph : Block → Block) (IV C A T : ByteArray) (J S' : Block)
    (hIV : IV.size = 12) (hl : LengthsOk C.size A.size) (hT : T.size = 16)
    (hJ : j0 (ciph (ofInt 0)) IV = some J) (hS : S (ciph (ofInt 0)) A C = some S') :
    decrypt ciph 128 IV C A T =
      if T = toBytes (Vector.zipWith (· ^^^ ·) S' (ciph J)) then some (gctr ciph (inc32 J) C)
      else none := by
  have hs := (supported_iff IV C A hIV).mpr hl
  simp [decrypt, tag128, hs, hJ, hS, hT]
  have := gctr_block ciph J S'
  simp only [show 128 / 8 = 16 from rfl] at this
  rw [this]
  have he : ∀ a b : ByteArray, (a.data = b.data) = (a = b) := fun a b =>
    propext ⟨fun h => ByteArray.ext h, fun h => h ▸ rfl⟩
  simp only [he]

theorem decrypt_none (ciph : Block → Block) (IV C A T : ByteArray) (hIV : IV.size = 12)
    (hl : ¬ LengthsOk C.size A.size) : decrypt ciph 128 IV C A T = none := by
  have hs : supported IV C A = false := by
    rw [← Bool.not_eq_true, supported_iff IV C A hIV]; exact hl
  simp [decrypt, hs]

theorem slice_bytes_size (s : Slice Std.U8) : (bytesOf s.val).size = s.length := by
  rw [bytesOf_size]

theorem bytesOf_inj (a b : Std.Array Std.U8 16#usize) (h : bytesOf a.val = bytesOf b.val) :
    a = b := by
  have hl : u8s a.val = u8s b.val := by
    have := congrArg (fun x : ByteArray => x.data.toList) h
    simpa [bytesOf] using this
  have hinj : Function.Injective toU8 := by
    intro x y hxy
    have : x.bv = y.bv := congrArg UInt8.toBitVec hxy
    cases x; cases y; simp_all
  exact Std.Array.ext a b ((List.map_injective_iff.mpr hinj) hl)

/-! ## `seal` and `open` -/

instance (text aad : Nat) : Decidable (LengthsOk text aad) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The error for a text and associated data that fail `LengthsOk`: `check_lengths` refuses the
text first. -/
def lengthError {ε : Type} (tooLong aadTooLong : ε) (text : Nat) : ε :=
  if text ≤ 2 ^ 36 - 32 then aadTooLong else tooLong

/-- What `check_lengths` returns. -/
def lengthsResult {ε : Type} (tooLong aadTooLong : ε) (text aad : Nat) :
    core.result.Result Unit ε :=
  if LengthsOk text aad then .Ok () else .Err (lengthError tooLong aadTooLong text)

theorem lengthsResult_text {ε : Type} (tooLong aadTooLong : ε) {text : Nat} (aad : Nat)
    (h : ¬ text ≤ 2 ^ 36 - 32) : lengthsResult tooLong aadTooLong text aad = .Err tooLong := by
  unfold lengthsResult lengthError
  rw [ite_eq_right (fun hl => h hl.1), ite_eq_right h]

theorem lengthsResult_aad {ε : Type} (tooLong aadTooLong : ε) {text aad : Nat}
    (h : text ≤ 2 ^ 36 - 32) (ha : ¬ aad ≤ 2 ^ 61 - 1) :
    lengthsResult tooLong aadTooLong text aad = .Err aadTooLong := by
  unfold lengthsResult lengthError
  rw [ite_eq_right (fun hl => ha hl.2), ite_eq_left h]

theorem lengthsResult_ok {ε : Type} (tooLong aadTooLong : ε) {text aad : Nat}
    (h : text ≤ 2 ^ 36 - 32) (ha : aad ≤ 2 ^ 61 - 1) :
    lengthsResult tooLong aadTooLong text aad = .Ok () :=
  ite_eq_left ⟨h, ha⟩

/-- What sealing `buf` in place returns where Algorithm 4 returns `E`: the ciphertext in place and
the tag, or the length error with the buffer untouched. -/
def Sealed {ε : Type} (tooLong aadTooLong : ε) (E : Option (ByteArray × ByteArray))
    (buf : Slice Std.U8)
    (r : core.result.Result (Std.Array Std.U8 16#usize) ε × Slice Std.U8) : Prop :=
  match E with
  | some (ct, tag) => ∃ t, r.1 = .Ok t ∧ bytesOf r.2.val = ct ∧ bytesOf t.val = tag
  | none => r.1 = .Err (lengthError tooLong aadTooLong buf.length) ∧ r.2 = buf

/-- What opening `buf` in place returns where Algorithm 5 returns `D`: the plaintext in place, or
the length error with the buffer untouched, or `unauthentic` with the buffer zeroed. -/
def Opened {ε : Type} (tooLong aadTooLong unauthentic : ε) (D : Option ByteArray)
    (aad buf : Slice Std.U8) (r : core.result.Result Unit ε × Slice Std.U8) : Prop :=
  match D with
  | some pt => r.1 = .Ok () ∧ bytesOf r.2.val = pt
  | none =>
    if LengthsOk buf.length aad.length
    then r.1 = .Err unauthentic ∧ r.2.val = List.replicate buf.length 0#u8
    else r.1 = .Err (lengthError tooLong aadTooLong buf.length) ∧ r.2 = buf

/-- The code of `Gcm::seal`, for the length check `cl`, `gctr` on the buffer `g` and the tag
`tg`. -/
def sealForm {ε : Type} (buf : Slice Std.U8) (cl : Result (core.result.Result Unit ε))
    (g : Result (Std.Array Std.U8 16#usize × Slice Std.U8))
    (tg : Std.Array Std.U8 16#usize → Slice Std.U8 → Result (Std.Array Std.U8 16#usize)) :
    Result (core.result.Result (Std.Array Std.U8 16#usize) ε × Slice Std.U8) := do
  let r ← cl
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (pad, b) ← g
    let t ← tg pad b
    ok (core.result.Result.Ok t, b)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      (Std.Array Std.U8 16#usize) (core.convert.FromSame ε) residual
    ok (r1, buf)

/-- The code of `Gcm::open`, where `g0` is `gctr` on an empty buffer. -/
def openForm {ε : Type} (unauthentic : ε) (buf : Slice Std.U8)
    (expected : Std.Array Std.U8 16#usize) (len : Std.Usize)
    (cl : Result (core.result.Result Unit ε))
    (g0 g : Result (Std.Array Std.U8 16#usize × Slice Std.U8))
    (tg : Std.Array Std.U8 16#usize → Slice Std.U8 → Result (Std.Array Std.U8 16#usize)) :
    Result (core.result.Result Unit ε × Slice Std.U8) := do
  let r ← cl
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (pad, _) ← g0
    let computed ← tg pad buf
    let b ← aead_ciphers.ct.tags_equal computed expected len
    if b
    then
      let (_, b1) ← g
      ok (core.result.Result.Ok (), b1)
    else
      let b1 ← aead_ciphers.ct.clear buf
      ok (core.result.Result.Err unauthentic, b1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Unit (core.convert.FromSame ε) residual
    ok (r1, buf)

/-- Algorithm 4, `GCM-AE_K(IV, P, A)`, for a 96-bit IV and a 128-bit tag. -/
theorem seal_form {ε : Type} (tooLong aadTooLong : ε) (ciph : Block → Block) (IV : ByteArray)
    (J : Block) (hIV : IV.size = 12) (hJ : j0 (ciph (ofInt 0)) IV = some J)
    (aad buf : Slice Std.U8) (cl : Result (core.result.Result Unit ε))
    (g : Result (Std.Array Std.U8 16#usize × Slice Std.U8))
    (tg : Std.Array Std.U8 16#usize → Slice Std.U8 → Result (Std.Array Std.U8 16#usize))
    (hcl : cl ⦃ r => r = lengthsResult tooLong aadTooLong buf.length aad.length ⦄)
    (hg : g ⦃ p => blk p.1 = ciph J ∧ bytesOf p.2.val = gctr ciph (inc32 J) (bytesOf buf.val) ⦄)
    (htg : ∀ pad ct : _, aad.length < 2 ^ 61 → (ct : Slice Std.U8).length < 2 ^ 61 →
      tg pad ct ⦃ t => ∃ S, Gcm.S (ciph (ofInt 0)) (bytesOf aad.val) (bytesOf ct.val) = some S ∧
        blk t = Vector.zipWith (· ^^^ ·) S (blk pad) ⦄) :
    sealForm buf cl g tg ⦃ r => Sealed tooLong aadTooLong
      (encrypt ciph 128 IV (bytesOf buf.val) (bytesOf aad.val)) buf r ⦄ := by
  unfold sealForm
  apply WP.spec_bind hcl
  rintro c rfl
  by_cases hl : LengthsOk buf.length aad.length
  · simp only [lengthsResult, ite_eq_left hl, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply WP.spec_bind hg
    rintro ⟨pad, c⟩ ⟨hpad, hcb⟩
    simp only at hpad hcb
    have hcl : c.length = buf.length := by
      rw [← slice_bytes_size, ← slice_bytes_size, hcb, gctr_size]
    show Std.bind (tg pad c) _ ⦃ _ ⦄
    apply WP.spec_bind (htg pad c (by unfold LengthsOk at hl; omega)
      (by unfold LengthsOk at hl; omega))
    rintro tag ⟨S', hS, htag⟩
    rw [hcb] at hS
    have he := encrypt_some ciph IV (bytesOf buf.val) (bytesOf aad.val) J S' hIV
      (by rw [slice_bytes_size, slice_bytes_size]; exact hl) hJ hS
    simp only [WP.spec_ok]
    rw [he]
    exact ⟨tag, rfl, hcb, by rw [bytesOf_blk tag, htag, hpad]⟩
  · simp only [lengthsResult, ite_eq_right hl, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    rw [bind_tc_ok]
    simp only [bind_ok, WP.spec_ok]
    rw [encrypt_none _ _ _ _ hIV (by rw [slice_bytes_size, slice_bytes_size]; exact hl)]
    exact ⟨rfl, rfl⟩

/-- Algorithm 5, `GCM-AD_K(IV, C, A, T)`, for a 96-bit IV and a 128-bit tag. -/
theorem open_form {ε : Type} (tooLong aadTooLong unauthentic : ε) (ciph : Block → Block)
    (IV : ByteArray) (J : Block) (hIV : IV.size = 12) (hJ : j0 (ciph (ofInt 0)) IV = some J)
    (aad buf : Slice Std.U8) (expected : Std.Array Std.U8 16#usize) (len : Std.Usize)
    (hlen : len.val = 16) (cl : Result (core.result.Result Unit ε))
    (g0 g : Result (Std.Array Std.U8 16#usize × Slice Std.U8))
    (tg : Std.Array Std.U8 16#usize → Slice Std.U8 → Result (Std.Array Std.U8 16#usize))
    (hcl : cl ⦃ r => r = lengthsResult tooLong aadTooLong buf.length aad.length ⦄)
    (hg0 : g0 ⦃ p => blk p.1 = ciph J ⦄)
    (hg : g ⦃ p => blk p.1 = ciph J ∧ bytesOf p.2.val = gctr ciph (inc32 J) (bytesOf buf.val) ⦄)
    (htg : ∀ pad ct : _, aad.length < 2 ^ 61 → (ct : Slice Std.U8).length < 2 ^ 61 →
      tg pad ct ⦃ t => ∃ S, Gcm.S (ciph (ofInt 0)) (bytesOf aad.val) (bytesOf ct.val) = some S ∧
        blk t = Vector.zipWith (· ^^^ ·) S (blk pad) ⦄) :
    openForm unauthentic buf expected len cl g0 g tg ⦃ r =>
      Opened tooLong aadTooLong unauthentic (decrypt ciph 128 IV (bytesOf buf.val)
        (bytesOf aad.val) (bytesOf expected.val)) aad buf r ⦄ := by
  have hT : (bytesOf expected.val).size = 16 := by rw [bytesOf_size]; simp
  unfold openForm
  apply WP.spec_bind hcl
  rintro c rfl
  by_cases hl : LengthsOk buf.length aad.length
  · simp only [lengthsResult, ite_eq_left hl, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply WP.spec_bind hg0
    rintro ⟨pad, _⟩ hpad
    simp only at hpad
    show Std.bind (tg pad buf) _ ⦃ _ ⦄
    apply WP.spec_bind (htg pad buf (by unfold LengthsOk at hl; omega)
      (by unfold LengthsOk at hl; omega))
    rintro comp ⟨S', hS, hcomp⟩
    apply WP.spec_bind (AeadCiphers.Ct.tags_equal_spec comp expected len (by omega))
    intro b hb
    have hd := decrypt_some ciph IV (bytesOf buf.val) (bytesOf aad.val) (bytesOf expected.val) J S'
      hIV (by rw [slice_bytes_size, slice_bytes_size]; exact hl) hT hJ hS
    have hcond : (bytesOf expected.val = toBytes (Vector.zipWith (· ^^^ ·) S' (ciph J))) ↔
        comp = expected := by
      rw [← hpad, ← hcomp, ← bytesOf_blk]
      exact ⟨fun h => bytesOf_inj _ _ h.symm, fun h => h ▸ rfl⟩
    have hb' : b = decide (comp = expected) := by
      rw [hb, hlen, List.take_of_length_le (by simp), List.take_of_length_le (by simp)]
      simp only [Std.Array.eq_iff]
    subst hb'
    by_cases hm : comp = expected
    · simp only [hm, decide_true, ite_true]
      apply WP.spec_bind hg
      rintro ⟨q, p⟩ ⟨-, hp⟩
      simp only at hp
      show ok _ ⦃ _ ⦄
      simp only [WP.spec_ok]
      rw [hd, ite_eq_left (hcond.mpr hm), ← hp]
      exact ⟨rfl, rfl⟩
    · simp only [hm, decide_false, Bool.false_eq_true, ite_false]
      unfold aead_ciphers.ct.clear
      apply WP.spec_bind (core.slice.Slice.fill.spec core.clone.CloneU8 buf 0#u8 (by simp))
      rintro z ⟨hzl, hz⟩
      rw [hd, ite_eq_right (fun h => hm (hcond.mp h))]
      simp only [WP.spec_ok, Opened, ite_eq_left hl]
      exact ⟨trivial, hz⟩
  · simp only [lengthsResult, ite_eq_right hl, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    rw [bind_tc_ok]
    simp only [bind_ok, WP.spec_ok]
    rw [decrypt_none _ _ _ _ _ hIV (by rw [slice_bytes_size, slice_bytes_size]; exact hl)]
    simp only [Opened, ite_eq_right hl, and_self]

/-! ## The fused pass -/

/-- What the fused seal pass returns: nothing with the buffer untouched, or `GCTR_K(inc_32(J), P)`
in place and the tag over that ciphertext. -/
def FusedSeal (ciph : Block → Block) (J : Block) (aad buf : Slice Std.U8)
    (p : Option (Std.Array Std.U8 16#usize) × Slice Std.U8) : Prop :=
  match p.1 with
  | none => p.2 = buf
  | some t => bytesOf p.2.val = gctr ciph (inc32 J) (bytesOf buf.val) ∧
    ∃ S, Gcm.S (ciph (ofInt 0)) (bytesOf aad.val) (bytesOf p.2.val) = some S ∧
      blk t = Vector.zipWith (· ^^^ ·) S (ciph J)

/-- What the fused open pass returns: nothing with the buffer untouched, or `GCTR_K(inc_32(J), C)`
in place and the tag over the ciphertext `C` it was given. -/
def FusedOpen (ciph : Block → Block) (J : Block) (aad buf : Slice Std.U8)
    (p : Option (Std.Array Std.U8 16#usize) × Slice Std.U8) : Prop :=
  match p.1 with
  | none => p.2 = buf
  | some t => bytesOf p.2.val = gctr ciph (inc32 J) (bytesOf buf.val) ∧
    ∃ S, Gcm.S (ciph (ofInt 0)) (bytesOf aad.val) (bytesOf buf.val) = some S ∧
      blk t = Vector.zipWith (· ^^^ ·) S (ciph J)

/-- The code of `Gcm::seal` with the fused pass `f` first. -/
def sealFusedForm {ε : Type} (buf : Slice Std.U8) (cl : Result (core.result.Result Unit ε))
    (f : Result (Option (Std.Array Std.U8 16#usize) × Slice Std.U8))
    (g : Slice Std.U8 → Result (Std.Array Std.U8 16#usize × Slice Std.U8))
    (tg : Std.Array Std.U8 16#usize → Slice Std.U8 → Result (Std.Array Std.U8 16#usize)) :
    Result (core.result.Result (Std.Array Std.U8 16#usize) ε × Slice Std.U8) := do
  let r ← cl
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (o, b1) ← f
    match o with
    | none =>
      let (pad, b) ← g b1
      let t ← tg pad b
      ok (core.result.Result.Ok t, b)
    | some t => ok (core.result.Result.Ok t, b1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      (Std.Array Std.U8 16#usize) (core.convert.FromSame ε) residual
    ok (r1, buf)

/-- The code of `Gcm::open` with the fused pass `f` first. -/
def openFusedForm {ε : Type} (unauthentic : ε) (buf : Slice Std.U8)
    (expected : Std.Array Std.U8 16#usize) (len : Std.Usize)
    (cl : Result (core.result.Result Unit ε))
    (f : Result (Option (Std.Array Std.U8 16#usize) × Slice Std.U8))
    (g0 : Result (Std.Array Std.U8 16#usize × Slice Std.U8))
    (g : Slice Std.U8 → Result (Std.Array Std.U8 16#usize × Slice Std.U8))
    (tg : Std.Array Std.U8 16#usize → Slice Std.U8 → Result (Std.Array Std.U8 16#usize)) :
    Result (core.result.Result Unit ε × Slice Std.U8) := do
  let r ← cl
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (o, b1) ← f
    match o with
    | none =>
      let (pad, _) ← g0
      let computed ← tg pad b1
      let b ← aead_ciphers.ct.tags_equal computed expected len
      if b
      then
        let (_, b2) ← g b1
        ok (core.result.Result.Ok (), b2)
      else
        let b2 ← aead_ciphers.ct.clear b1
        ok (core.result.Result.Err unauthentic, b2)
    | some computed =>
      let b ← aead_ciphers.ct.tags_equal computed expected len
      if b
      then ok (core.result.Result.Ok (), b1)
      else
        let b2 ← aead_ciphers.ct.clear b1
        ok (core.result.Result.Err unauthentic, b2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Unit (core.convert.FromSame ε) residual
    ok (r1, buf)

/-- Algorithm 4 with the fused pass first: either way the result is `GCM-AE_K(IV, P, A)`. -/
theorem seal_fused_form {ε : Type} (tooLong aadTooLong : ε) (ciph : Block → Block)
    (IV : ByteArray) (J : Block) (hIV : IV.size = 12) (hJ : j0 (ciph (ofInt 0)) IV = some J)
    (aad buf : Slice Std.U8) (cl : Result (core.result.Result Unit ε))
    (f : Result (Option (Std.Array Std.U8 16#usize) × Slice Std.U8))
    (g : Slice Std.U8 → Result (Std.Array Std.U8 16#usize × Slice Std.U8))
    (tg : Std.Array Std.U8 16#usize → Slice Std.U8 → Result (Std.Array Std.U8 16#usize))
    (hcl : cl ⦃ r => r = lengthsResult tooLong aadTooLong buf.length aad.length ⦄)
    (hf : LengthsOk buf.length aad.length → f ⦃ p => FusedSeal ciph J aad buf p ⦄)
    (hg : g buf ⦃ p => blk p.1 = ciph J ∧ bytesOf p.2.val = gctr ciph (inc32 J) (bytesOf buf.val) ⦄)
    (htg : ∀ pad ct : _, aad.length < 2 ^ 61 → (ct : Slice Std.U8).length < 2 ^ 61 →
      tg pad ct ⦃ t => ∃ S, Gcm.S (ciph (ofInt 0)) (bytesOf aad.val) (bytesOf ct.val) = some S ∧
        blk t = Vector.zipWith (· ^^^ ·) S (blk pad) ⦄) :
    sealFusedForm buf cl f g tg ⦃ r => Sealed tooLong aadTooLong
      (encrypt ciph 128 IV (bytesOf buf.val) (bytesOf aad.val)) buf r ⦄ := by
  by_cases hl : LengthsOk buf.length aad.length
  · unfold sealFusedForm
    apply WP.spec_bind hcl
    rintro c rfl
    simp only [lengthsResult, ite_eq_left hl, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply WP.spec_bind (hf hl)
    rintro ⟨o, b1⟩ hp
    cases o with
    | none =>
      replace hp : b1 = buf := hp
      subst hp
      have := seal_form tooLong aadTooLong ciph IV J hIV hJ aad b1 (ok (.Ok ()))
        (g b1) tg (by simp [WP.spec_ok, lengthsResult, ite_eq_left hl]) hg htg
      unfold sealForm at this
      simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at this
      exact this
    | some t =>
      obtain ⟨hcb, S', hS, htag⟩ := hp
      rw [hcb] at hS
      have he := encrypt_some ciph IV (bytesOf buf.val) (bytesOf aad.val) J S' hIV
        (by rw [slice_bytes_size, slice_bytes_size]; exact hl) hJ hS
      show ok _ ⦃ _ ⦄
      simp only [WP.spec_ok]
      rw [he]
      exact ⟨t, rfl, hcb, by rw [bytesOf_blk t, htag]⟩
  · have hcl' := hcl
    unfold sealFusedForm
    apply WP.spec_bind hcl
    rintro c rfl
    simp only [lengthsResult, ite_eq_right hl, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    rw [bind_tc_ok]
    simp only [bind_ok, WP.spec_ok]
    rw [encrypt_none _ _ _ _ hIV (by rw [slice_bytes_size, slice_bytes_size]; exact hl)]
    exact ⟨rfl, rfl⟩

/-- Algorithm 5 with the fused pass first: either way the result is `GCM-AD_K(IV, C, A, T)`. -/
theorem open_fused_form {ε : Type} (tooLong aadTooLong unauthentic : ε) (ciph : Block → Block)
    (IV : ByteArray) (J : Block) (hIV : IV.size = 12) (hJ : j0 (ciph (ofInt 0)) IV = some J)
    (aad buf : Slice Std.U8) (expected : Std.Array Std.U8 16#usize) (len : Std.Usize)
    (hlen : len.val = 16) (cl : Result (core.result.Result Unit ε))
    (f : Result (Option (Std.Array Std.U8 16#usize) × Slice Std.U8))
    (g0 : Result (Std.Array Std.U8 16#usize × Slice Std.U8))
    (g : Slice Std.U8 → Result (Std.Array Std.U8 16#usize × Slice Std.U8))
    (tg : Std.Array Std.U8 16#usize → Slice Std.U8 → Result (Std.Array Std.U8 16#usize))
    (hcl : cl ⦃ r => r = lengthsResult tooLong aadTooLong buf.length aad.length ⦄)
    (hf : LengthsOk buf.length aad.length → f ⦃ p => FusedOpen ciph J aad buf p ⦄)
    (hg0 : g0 ⦃ p => blk p.1 = ciph J ⦄)
    (hg : g buf ⦃ p => blk p.1 = ciph J ∧ bytesOf p.2.val = gctr ciph (inc32 J) (bytesOf buf.val) ⦄)
    (htg : ∀ pad ct : _, aad.length < 2 ^ 61 → (ct : Slice Std.U8).length < 2 ^ 61 →
      tg pad ct ⦃ t => ∃ S, Gcm.S (ciph (ofInt 0)) (bytesOf aad.val) (bytesOf ct.val) = some S ∧
        blk t = Vector.zipWith (· ^^^ ·) S (blk pad) ⦄) :
    openFusedForm unauthentic buf expected len cl f g0 g tg ⦃ r =>
      Opened tooLong aadTooLong unauthentic (decrypt ciph 128 IV (bytesOf buf.val)
        (bytesOf aad.val) (bytesOf expected.val)) aad buf r ⦄ := by
  have hT : (bytesOf expected.val).size = 16 := by rw [bytesOf_size]; simp
  by_cases hl : LengthsOk buf.length aad.length
  · unfold openFusedForm
    apply WP.spec_bind hcl
    rintro c rfl
    simp only [lengthsResult, ite_eq_left hl, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply WP.spec_bind (hf hl)
    rintro ⟨o, b1⟩ hp
    cases o with
    | none =>
      replace hp : b1 = buf := hp
      subst hp
      have := open_form tooLong aadTooLong unauthentic ciph IV J hIV hJ aad b1 expected len hlen
        (ok (.Ok ())) g0 (g b1) tg (by simp [WP.spec_ok, lengthsResult, ite_eq_left hl]) hg0 hg htg
      unfold openForm at this
      simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at this
      exact this
    | some comp =>
      obtain ⟨hcb, S', hS, hcomp⟩ := hp
      show Std.bind (aead_ciphers.ct.tags_equal comp expected len) _ ⦃ _ ⦄
      apply WP.spec_bind (AeadCiphers.Ct.tags_equal_spec comp expected len (by omega))
      intro b hb
      have hd := decrypt_some ciph IV (bytesOf buf.val) (bytesOf aad.val) (bytesOf expected.val) J
        S' hIV (by rw [slice_bytes_size, slice_bytes_size]; exact hl) hT hJ hS
      have hcond : (bytesOf expected.val = toBytes (Vector.zipWith (· ^^^ ·) S' (ciph J))) ↔
          comp = expected := by
        rw [← hcomp, ← bytesOf_blk]
        exact ⟨fun h => bytesOf_inj _ _ h.symm, fun h => h ▸ rfl⟩
      have hb' : b = decide (comp = expected) := by
        rw [hb, hlen, List.take_of_length_le (by simp), List.take_of_length_le (by simp)]
        simp only [Std.Array.eq_iff]
      subst hb'
      have hbl : b1.length = buf.length := by
        rw [← slice_bytes_size, ← slice_bytes_size, hcb, gctr_size]
      by_cases hm : comp = expected
      · simp only [hm, decide_true, ite_true, WP.spec_ok]
        rw [hd, ite_eq_left (hcond.mpr hm), ← hcb]
        exact ⟨rfl, rfl⟩
      · simp only [hm, decide_false, Bool.false_eq_true, ite_false]
        unfold aead_ciphers.ct.clear
        apply WP.spec_bind (core.slice.Slice.fill.spec core.clone.CloneU8 b1 0#u8 (by simp))
        rintro z ⟨hzl, hz⟩
        rw [hd, ite_eq_right (fun h => hm (hcond.mp h))]
        simp only [WP.spec_ok, Opened, ite_eq_left hl]
        refine ⟨trivial, ?_⟩
        rw [hz, hbl]
  · unfold openFusedForm
    apply WP.spec_bind hcl
    rintro c rfl
    simp only [lengthsResult, ite_eq_right hl, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    rw [bind_tc_ok]
    simp only [bind_ok, WP.spec_ok]
    rw [decrypt_none _ _ _ _ _ hIV (by rw [slice_bytes_size, slice_bytes_size]; exact hl)]
    simp only [Opened, ite_eq_right hl, and_self]

/-! ## The vector forms -/

theorem bytesOf_append (a b : List Std.U8) : bytesOf (a ++ b) = bytesOf a ++ bytesOf b := by
  apply ByteArray.ext
  simp [bytesOf, u8s, ByteArray.data_append]

/-- Algorithm 4's ciphertext is as long as the plaintext. -/
theorem encrypt_size (ciph : Block → Block) (t : Nat) (IV P A C T : ByteArray)
    (h : encrypt ciph t IV P A = some (C, T)) : C.size = P.size := by
  unfold encrypt at h
  simp only [Option.bind_eq_bind, Option.pure_def] at h
  split at h
  · simp at h
  · simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨J, -, S, -, h1, -⟩ := h
    rw [← h1, gctr_size]

/-- What the vector `seal` returns where Algorithm 4 returns `E`: the ciphertext followed by its
tag, or the length error for a text of `n` octets. -/
def SealedVec {ε : Type} (tooLong aadTooLong : ε) (E : Option (ByteArray × ByteArray)) (n : Nat)
    (r : core.result.Result (alloc.vec.Vec Std.U8) ε) : Prop :=
  match E with
  | some (ct, tag) => ∃ v, r = .Ok v ∧ bytesOf v.val = ct ++ tag
  | none => r = .Err (lengthError tooLong aadTooLong n)

/-- What the vector `open` returns where Algorithm 5 on a ciphertext and its tag is `D`: the
plaintext, or the error `open_in_place_detached` names. The tag is the last 16 octets, and a
shorter input is `unauthentic`. -/
def OpenedVec {ε : Type} (tooLong aadTooLong unauthentic : ε)
    (D : ByteArray → ByteArray → Option ByteArray) (aad sealed : Slice Std.U8)
    (r : core.result.Result (alloc.vec.Vec Std.U8) ε) : Prop :=
  if 16 ≤ sealed.length then
    match D (bytesOf (sealed.val.take (sealed.length - 16)))
        (bytesOf (sealed.val.drop (sealed.length - 16))) with
    | some pt => ∃ v, r = .Ok v ∧ bytesOf v.val = pt
    | none => r = .Err (if LengthsOk (sealed.length - 16) aad.length then unauthentic
        else lengthError tooLong aadTooLong (sealed.length - 16))
  else r = .Err unauthentic

/-- `AeadCiphers.VecForms.seal_vec_form` for a `seal_in_place_detached` that meets `Sealed`. -/
theorem seal_vec_of_sealed {ε : Type} (tooLong aadTooLong : ε) (pt : Slice Std.U8)
    (hpt : pt.length + 32 ≤ Usize.max) (ciph : Block → Block) (IV A : ByteArray)
    (f : Slice Std.U8 → Result (core.result.Result (Std.Array Std.U8 16#usize) ε × Slice Std.U8))
    (hf : ∀ b : Slice Std.U8, f b ⦃ r =>
      Sealed tooLong aadTooLong (encrypt ciph 128 IV (bytesOf b.val) A) b r ⦄)
    (sv : alloc.vec.Vec Std.U8 → core.result.Result (Std.Array Std.U8 16#usize) ε →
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
      sv out1 sealed) ⦃ r =>
      SealedVec tooLong aadTooLong (encrypt ciph 128 IV (bytesOf pt.val) A) pt.length r ⦄ := by
  refine WP.spec_mono (AeadCiphers.VecForms.seal_vec_form pt hpt
    (fun c t => encrypt ciph 128 IV (bytesOf pt.val) A = some (bytesOf c, bytesOf t.val))
    (fun e => encrypt ciph 128 IV (bytesOf pt.val) A = none ∧
      e = lengthError tooLong aadTooLong pt.length) f ?_ sv hok herr) ?_
  · intro b hb
    refine WP.spec_mono (hf b) ?_
    rintro ⟨r1, r2⟩ hr
    have hbl : b.length = pt.length := congrArg List.length hb
    rw [hb] at hr
    unfold Sealed at hr
    cases hE : encrypt ciph 128 IV (bytesOf pt.val) A with
    | none =>
      rw [hE] at hr
      obtain ⟨h1, -⟩ := hr
      simp only at h1
      subst h1
      exact ⟨rfl, by rw [hbl]⟩
    | some p =>
      obtain ⟨ct, tag⟩ := p
      rw [hE] at hr
      obtain ⟨t, h1, h2, h3⟩ := hr
      simp only at h1 h2
      subst h1
      refine ⟨?_, by rw [h2, h3]⟩
      have := encrypt_size _ _ _ _ _ _ _ hE
      rwa [← h2, slice_bytes_size, slice_bytes_size] at this
  · intro r hr
    cases r with
    | Err e =>
      obtain ⟨hE, rfl⟩ := hr
      rw [hE]
      rfl
    | Ok v =>
      obtain ⟨c, t, hv, hE⟩ := hr
      rw [hE]
      exact ⟨v, rfl, by rw [hv, bytesOf_append]⟩

/-- `AeadCiphers.VecForms.open_vec_form` for an `open_in_place_detached` that meets `Opened`. -/
theorem open_vec_of_opened {ε : Type} (tooLong aadTooLong unauthentic : ε)
    (aad sealed : Slice Std.U8) (D : ByteArray → ByteArray → Option ByteArray)
    (f : Slice Std.U8 → Std.Array Std.U8 16#usize →
      Result (core.result.Result Unit ε × Slice Std.U8))
    (hf : ∀ b tag, f b tag ⦃ r =>
      Opened tooLong aadTooLong unauthentic (D (bytesOf b.val) (bytesOf tag.val)) aad b r ⦄) :
    AeadCiphers.VecForms.openVecForm unauthentic sealed f ⦃ r =>
      OpenedVec tooLong aadTooLong unauthentic D aad sealed r ⦄ := by
  refine WP.spec_mono (AeadCiphers.VecForms.open_vec_form unauthentic sealed
    (fun c t p => D (bytesOf c) (bytesOf t.val) = some (bytesOf p))
    (fun c t e => D (bytesOf c) (bytesOf t.val) = none ∧
      e = if LengthsOk c.length aad.length then unauthentic
        else lengthError tooLong aadTooLong c.length) f ?_) ?_
  · intro b tag
    refine WP.spec_mono (hf b tag) ?_
    rintro ⟨r1, r2⟩ hr
    unfold Opened at hr
    cases hD : D (bytesOf b.val) (bytesOf tag.val) with
    | none =>
      rw [hD] at hr
      simp only at hr
      split at hr <;> rename_i hl <;> obtain ⟨rfl, -⟩ := hr
      · exact ⟨rfl, (ite_eq_left hl).symm⟩
      · exact ⟨rfl, (ite_eq_right hl).symm⟩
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
      rw [dite_eq_left h] at hr
      have ht : (AeadCiphers.VecForms.lastTag sealed h).val = sealed.val.drop (sealed.length - 16) := by
        rw [AeadCiphers.VecForms.lastTag, Std.Array.make_val]
      rw [ht] at hr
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
      rw [dite_eq_right h] at hr
      exact hr

/-! ## The key -/

theorem zero_block : AesGcm.Bitsliced.sv (Std.Array.repeat 16#usize 0#u8) = ofInt 0 := by
  apply Vector.ext
  intro i hi
  show (blk _)[i] = _
  rw [blk_getElem _ _ hi]
  simp [ofInt, Std.Array.repeat]
  interval_cases i <;> rfl

/-- Equation 5.1 on the key bytes `Gcm::new` reads. -/
theorem aesCiph_eq (v : Aes.Variant) (K : Vector UInt8 (4 * v.Nk)) :
    aesCiph v K = fun B => Aes.cipher B v.Nr (Aes.keyExpansion v.Nk v.Nr (toBytes K)) := rfl

/-- A 16-octet key as FIPS 197 reads it. -/
def key128 (key : Std.Array Std.U8 16#usize) : Vector UInt8 (4 * Aes.aes128.Nk) := blk key

/-- A 32-octet key as FIPS 197 reads it. -/
def key256 (key : Std.Array Std.U8 32#usize) : Vector UInt8 (4 * Aes.aes256.Nk) :=
  ⟨(key.val.map toU8).toArray, by simp [Aes.aes256]⟩

theorem keyBytes128 (key : Std.Array Std.U8 16#usize) :
    keyBytes (Std.Array.to_slice key) = toBytes (key128 key) := by
  apply ByteArray.ext
  simp [keyBytes, key128, blk, Std.Array.to_slice]
  rfl

theorem keyBytes256 (key : Std.Array Std.U8 32#usize) :
    keyBytes (Std.Array.to_slice key) = toBytes (key256 key) := by
  apply ByteArray.ext
  simp [keyBytes, key256, Std.Array.to_slice]
  rfl

end AesGcm.GcmForms
