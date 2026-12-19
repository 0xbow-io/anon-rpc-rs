import Sha2Hmac.Proofs.Final512
import Sha2Hmac.Proofs.Hash256

/-!
# SHA-384, SHA-512, SHA-512/224 and SHA-512/256

The streaming hashers and the one-shot functions return the specification's digest of every
message they absorb, and they return normally whenever the message is shorter than `2^64` bytes,
which every slice is.
-/

open Aeneas Aeneas.Std Result
open Sha2.Spec sha2_hmac

namespace Sha2Hmac.C512

theorem engine_new_spec (iv : Array Std.U64 8#usize) :
    sha512.Engine.new iv 0#u64 ⦃ e => EInv (hv iv) 0 [] e ⦄ := by
  unfold sha512.Engine.new
  simp only [WP.spec_ok]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Model.blocks64, tailOf, Array.repeat]

theorem digest64_len (H : Sha512.HashValue) : (Model.digest64 H).length = 64 := by
  simp [Model.digest64, C256.beBytes_len]

/-- The hash value `finalize` returns, from the absorbed message `m`. -/
theorem engine_finalize_hash (S0 : Sha512.HashValue) (m : List Std.U8) (e : sha512.Engine)
    (h : EInv S0 0 m e) (hb : m.length < 2 ^ 64) :
    sha512.Engine.finalize e ⦃ r => hv r.state = Model.hash512 S0 (m.map w8) ⦄ := by
  apply WP.spec_mono (finalize_spec S0 0 m e h (by omega))
  intro r hr
  rw [hr, Model.hash512, List.length_map, Nat.mul_zero, Nat.zero_add]

def Abs (S0 : Sha512.HashValue) (m : List Std.U8) (e : sha512.Engine) : Prop := EInv S0 0 m e

theorem iv_sha512 : hv sha512.SHA512_IV = Sha512.H0_512 := by
  unfold sha512.SHA512_IV; rfl

theorem sha512_new_spec : sha512.Sha512.new ⦃ h => Abs Sha512.H0_512 [] h.engine ⦄ := by
  unfold sha512.Sha512.new
  apply WP.spec_bind (engine_new_spec _)
  intro e he
  rw [iv_sha512] at he
  exact (WP.spec_ok _).mpr he

theorem sha512_update_spec (S0 : Sha512.HashValue) (m : List Std.U8) (h : sha512.Sha512)
    (data : Slice Std.U8) (hm : Abs S0 m h.engine) (hb : m.length + data.length < 2 ^ 64) :
    sha512.Sha512.update h data ⦃ h' => Abs S0 (m ++ data.val) h'.engine ⦄ := by
  simp only [sha512.Sha512.update, sha2_hmac.wipe.wipe_frames, bind_ok]
  apply WP.spec_bind (update_spec S0 0 m h.engine data hm (by omega))
  intro e he
  exact (WP.spec_ok _).mpr he

theorem sha512_finalize_spec (m : List Std.U8) (h : sha512.Sha512)
    (hm : Abs Sha512.H0_512 m h.engine) (hb : m.length < 2 ^ 64) :
    sha512.Sha512.finalize h ⦃ r =>
      Model.bytes (r.val.map w8) = Bytes.sha512 (Model.bytes (m.map w8)) ⦄ := by
  simp only [sha512.Sha512.finalize, sha512.Sha512.digest, sha2_hmac.wipe.wipe_frames,
    Std.bind_assoc, bind_ok, Std.uncurry_apply_pair, Std.bind_pure]
  apply WP.spec_bind (engine_finalize_hash _ m h.engine hm hb)
  intro e ha
  apply WP.spec_mono (digest_bytes_spec 64#usize e.state (by simp))
  intro r hr
  rw [SpecBytes.sha512_eq, hr, ← ha, List.take_of_length_le (by simp [digest64_len])]

theorem sha512_spec (data : Slice Std.U8) :
    sha512.sha512 data ⦃ r =>
      Model.bytes (r.val.map w8) = Bytes.sha512 (Model.bytes (data.val.map w8)) ⦄ := by
  rw [show sha512.sha512 data = (do
      let h ← sha512.Sha512.new
      let h ← sha512.Sha512.update h data
      sha512.Sha512.finalize h) by
    simp only [sha512.sha512, sha512.Sha512.new, sha512.Sha512.update, sha512.Sha512.finalize,
      sha512.Sha512.digest, sha2_hmac.wipe.wipe_frames, Std.uncurry_apply_pair, Std.bind_pure, Std.bind_assoc,
      bind_ok]]
  have hd := C256.slice_lt data
  apply WP.spec_bind sha512_new_spec
  intro h hh
  apply WP.spec_bind (sha512_update_spec _ [] h data hh (by simpa using hd))
  intro h' hh'
  exact sha512_finalize_spec data.val h' hh' hd

theorem iv_sha384 : hv sha512.SHA384_IV = Sha512.H0_384 := by
  unfold sha512.SHA384_IV; rfl

theorem sha384_new_spec : sha512.Sha384.new ⦃ h => Abs Sha512.H0_384 [] h.engine ⦄ := by
  unfold sha512.Sha384.new
  apply WP.spec_bind (engine_new_spec _)
  intro e he
  rw [iv_sha384] at he
  exact (WP.spec_ok _).mpr he

theorem sha384_update_spec (S0 : Sha512.HashValue) (m : List Std.U8) (h : sha512.Sha384)
    (data : Slice Std.U8) (hm : Abs S0 m h.engine) (hb : m.length + data.length < 2 ^ 64) :
    sha512.Sha384.update h data ⦃ h' => Abs S0 (m ++ data.val) h'.engine ⦄ := by
  simp only [sha512.Sha384.update, sha2_hmac.wipe.wipe_frames, bind_ok]
  apply WP.spec_bind (update_spec S0 0 m h.engine data hm (by omega))
  intro e he
  exact (WP.spec_ok _).mpr he

theorem sha384_finalize_spec (m : List Std.U8) (h : sha512.Sha384)
    (hm : Abs Sha512.H0_384 m h.engine) (hb : m.length < 2 ^ 64) :
    sha512.Sha384.finalize h ⦃ r =>
      Model.bytes (r.val.map w8) = Bytes.sha384 (Model.bytes (m.map w8)) ⦄ := by
  simp only [sha512.Sha384.finalize, sha512.Sha384.digest, sha2_hmac.wipe.wipe_frames,
    Std.bind_assoc, bind_ok, Std.uncurry_apply_pair, Std.bind_pure]
  apply WP.spec_bind (engine_finalize_hash _ m h.engine hm hb)
  intro e ha
  apply WP.spec_mono (digest_bytes_spec 48#usize e.state (by simp))
  intro r hr
  rw [SpecBytes.sha384_eq, hr, ← ha]
  rfl

theorem sha384_spec (data : Slice Std.U8) :
    sha512.sha384 data ⦃ r =>
      Model.bytes (r.val.map w8) = Bytes.sha384 (Model.bytes (data.val.map w8)) ⦄ := by
  rw [show sha512.sha384 data = (do
      let h ← sha512.Sha384.new
      let h ← sha512.Sha384.update h data
      sha512.Sha384.finalize h) by
    simp only [sha512.sha384, sha512.Sha384.new, sha512.Sha384.update, sha512.Sha384.finalize,
      sha512.Sha384.digest, sha2_hmac.wipe.wipe_frames, Std.uncurry_apply_pair, Std.bind_pure, Std.bind_assoc,
      bind_ok]]
  have hd := C256.slice_lt data
  apply WP.spec_bind sha384_new_spec
  intro h hh
  apply WP.spec_bind (sha384_update_spec _ [] h data hh (by simpa using hd))
  intro h' hh'
  exact sha384_finalize_spec data.val h' hh' hd

theorem iv_sha512_224 : hv sha512.SHA512_224_IV = Sha512.H0_512_224 := by
  unfold sha512.SHA512_224_IV; rfl

theorem sha512_224_new_spec : sha512.Sha512_224.new ⦃ h => Abs Sha512.H0_512_224 [] h.engine ⦄ := by
  unfold sha512.Sha512_224.new
  apply WP.spec_bind (engine_new_spec _)
  intro e he
  rw [iv_sha512_224] at he
  exact (WP.spec_ok _).mpr he

theorem sha512_224_update_spec (S0 : Sha512.HashValue) (m : List Std.U8) (h : sha512.Sha512_224)
    (data : Slice Std.U8) (hm : Abs S0 m h.engine) (hb : m.length + data.length < 2 ^ 64) :
    sha512.Sha512_224.update h data ⦃ h' => Abs S0 (m ++ data.val) h'.engine ⦄ := by
  simp only [sha512.Sha512_224.update, sha2_hmac.wipe.wipe_frames, bind_ok]
  apply WP.spec_bind (update_spec S0 0 m h.engine data hm (by omega))
  intro e he
  exact (WP.spec_ok _).mpr he

theorem sha512_224_finalize_spec (m : List Std.U8) (h : sha512.Sha512_224)
    (hm : Abs Sha512.H0_512_224 m h.engine) (hb : m.length < 2 ^ 64) :
    sha512.Sha512_224.finalize h ⦃ r =>
      Model.bytes (r.val.map w8) = Bytes.sha512_224 (Model.bytes (m.map w8)) ⦄ := by
  simp only [sha512.Sha512_224.finalize, sha512.Sha512_224.digest, sha2_hmac.wipe.wipe_frames,
    Std.bind_assoc, bind_ok, Std.uncurry_apply_pair, Std.bind_pure]
  apply WP.spec_bind (engine_finalize_hash _ m h.engine hm hb)
  intro e ha
  apply WP.spec_mono (digest_bytes_spec 28#usize e.state (by simp))
  intro r hr
  rw [SpecBytes.sha512_224_eq, hr, ← ha]
  rfl

theorem sha512_224_spec (data : Slice Std.U8) :
    sha512.sha512_224 data ⦃ r =>
      Model.bytes (r.val.map w8) = Bytes.sha512_224 (Model.bytes (data.val.map w8)) ⦄ := by
  rw [show sha512.sha512_224 data = (do
      let h ← sha512.Sha512_224.new
      let h ← sha512.Sha512_224.update h data
      sha512.Sha512_224.finalize h) by
    simp only [sha512.sha512_224, sha512.Sha512_224.new, sha512.Sha512_224.update, sha512.Sha512_224.finalize,
      sha512.Sha512_224.digest, sha2_hmac.wipe.wipe_frames, Std.uncurry_apply_pair, Std.bind_pure, Std.bind_assoc,
      bind_ok]]
  have hd := C256.slice_lt data
  apply WP.spec_bind sha512_224_new_spec
  intro h hh
  apply WP.spec_bind (sha512_224_update_spec _ [] h data hh (by simpa using hd))
  intro h' hh'
  exact sha512_224_finalize_spec data.val h' hh' hd

theorem iv_sha512_256 : hv sha512.SHA512_256_IV = Sha512.H0_512_256 := by
  unfold sha512.SHA512_256_IV; rfl

theorem sha512_256_new_spec : sha512.Sha512_256.new ⦃ h => Abs Sha512.H0_512_256 [] h.engine ⦄ := by
  unfold sha512.Sha512_256.new
  apply WP.spec_bind (engine_new_spec _)
  intro e he
  rw [iv_sha512_256] at he
  exact (WP.spec_ok _).mpr he

theorem sha512_256_update_spec (S0 : Sha512.HashValue) (m : List Std.U8) (h : sha512.Sha512_256)
    (data : Slice Std.U8) (hm : Abs S0 m h.engine) (hb : m.length + data.length < 2 ^ 64) :
    sha512.Sha512_256.update h data ⦃ h' => Abs S0 (m ++ data.val) h'.engine ⦄ := by
  simp only [sha512.Sha512_256.update, sha2_hmac.wipe.wipe_frames, bind_ok]
  apply WP.spec_bind (update_spec S0 0 m h.engine data hm (by omega))
  intro e he
  exact (WP.spec_ok _).mpr he

theorem sha512_256_finalize_spec (m : List Std.U8) (h : sha512.Sha512_256)
    (hm : Abs Sha512.H0_512_256 m h.engine) (hb : m.length < 2 ^ 64) :
    sha512.Sha512_256.finalize h ⦃ r =>
      Model.bytes (r.val.map w8) = Bytes.sha512_256 (Model.bytes (m.map w8)) ⦄ := by
  simp only [sha512.Sha512_256.finalize, sha512.Sha512_256.digest, sha2_hmac.wipe.wipe_frames,
    Std.bind_assoc, bind_ok, Std.uncurry_apply_pair, Std.bind_pure]
  apply WP.spec_bind (engine_finalize_hash _ m h.engine hm hb)
  intro e ha
  apply WP.spec_mono (digest_bytes_spec 32#usize e.state (by simp))
  intro r hr
  rw [SpecBytes.sha512_256_eq, hr, ← ha]
  rfl

theorem sha512_256_spec (data : Slice Std.U8) :
    sha512.sha512_256 data ⦃ r =>
      Model.bytes (r.val.map w8) = Bytes.sha512_256 (Model.bytes (data.val.map w8)) ⦄ := by
  rw [show sha512.sha512_256 data = (do
      let h ← sha512.Sha512_256.new
      let h ← sha512.Sha512_256.update h data
      sha512.Sha512_256.finalize h) by
    simp only [sha512.sha512_256, sha512.Sha512_256.new, sha512.Sha512_256.update, sha512.Sha512_256.finalize,
      sha512.Sha512_256.digest, sha2_hmac.wipe.wipe_frames, Std.uncurry_apply_pair, Std.bind_pure, Std.bind_assoc,
      bind_ok]]
  have hd := C256.slice_lt data
  apply WP.spec_bind sha512_256_new_spec
  intro h hh
  apply WP.spec_bind (sha512_256_update_spec _ [] h data hh (by simpa using hd))
  intro h' hh'
  exact sha512_256_finalize_spec data.val h' hh' hd

theorem flat_len (L : List (Array Std.U8 128#usize)) :
    (L.flatMap (·.val)).length = 128 * L.length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha := a.property
    simp only [List.flatMap_cons, List.length_append, ih, List.length_cons] at ha ⊢
    rw [ha]; simp; omega

/-- `sha512_compress` absorbs whole blocks: Rust bounds a slice's size in bytes by `isize::MAX`,
so the flattened length `128 * blocks.length` stays within `usize`. -/
theorem sha512_compress_spec (state : Array Std.U64 8#usize)
    (blocks : Slice (Array Std.U8 128#usize)) (hl : 128 * blocks.length ≤ Usize.max) :
    sha512.sha512_compress state blocks ⦃ r =>
      hv r = (Model.blocks64 ((blocks.val.flatMap (·.val)).map w8)).foldl Sha512.compress
        (hv state) ⦄ := by
  simp only [sha512.sha512_compress, sha2_hmac.wipe.wipe_frames, bind_ok, Std.bind_pure]
  unfold core.slice.SliceArray.as_flattened
  have hf := flat_len blocks.val
  rw [dite_eq_left_of_eq_true (eq_true (by rw [hf]; exact hl))]
  simp only [bind_ok]
  apply WP.spec_mono (compress_spec state _ (by rw [Slice.length, Slice.from_val, hf]; omega))
  intro r hr
  rw [hr, Slice.from_val]

/-- As `sha512_compress_spec`, without the stack wipe. -/
theorem sha512_compress_unwiped_spec (state : Array Std.U64 8#usize)
    (blocks : Slice (Array Std.U8 128#usize)) (hl : 128 * blocks.length ≤ Usize.max) :
    sha512.sha512_compress_unwiped state blocks ⦃ r =>
      hv r = (Model.blocks64 ((blocks.val.flatMap (·.val)).map w8)).foldl Sha512.compress
        (hv state) ⦄ := by
  unfold sha512.sha512_compress_unwiped core.slice.SliceArray.as_flattened
  have hf := flat_len blocks.val
  rw [dite_eq_left_of_eq_true (eq_true (by rw [hf]; exact hl))]
  simp only [bind_ok]
  apply WP.spec_mono (compress_spec state _ (by rw [Slice.length, Slice.from_val, hf]; omega))
  intro r hr
  rw [hr, Slice.from_val]

theorem sha512_compress_portable_spec (state : Array Std.U64 8#usize)
    (blocks : Slice (Array Std.U8 128#usize)) (hl : 128 * blocks.length ≤ Usize.max) :
    sha512.sha512_compress_portable state blocks ⦃ r =>
      hv r = (Model.blocks64 ((blocks.val.flatMap (·.val)).map w8)).foldl Sha512.compress
        (hv state) ⦄ := by
  simp only [sha512.sha512_compress_portable, sha2_hmac.wipe.wipe_portable_frames, bind_ok,
    Std.bind_pure]
  unfold core.slice.SliceArray.as_flattened
  have hf := flat_len blocks.val
  rw [dite_eq_left_of_eq_true (eq_true (by rw [hf]; exact hl))]
  simp only [bind_ok]
  apply WP.spec_mono (compress_portable_spec state _ (by rw [Slice.length, Slice.from_val, hf]; omega))
  intro r hr
  rw [hr, Slice.from_val]

end Sha2Hmac.C512
