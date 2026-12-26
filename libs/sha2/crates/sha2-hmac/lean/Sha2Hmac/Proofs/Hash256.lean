import Sha2Hmac.Proofs.Final256
import Sha2Hmac.Proofs.SpecBytes

/-!
# SHA-224 and SHA-256

The streaming hashers and the one-shot functions return the specification's digest of every
message they absorb, and they return normally whenever the message is shorter than `2^64` bytes,
which every slice is.
-/

open Aeneas Aeneas.Std Result
open Sha2.Spec sha2_hmac

namespace Sha2Hmac.C256

theorem iv256 : hv sha256.SHA256_IV = Sha256.H0_256 := by
  unfold sha256.SHA256_IV; rfl

theorem iv224 : hv sha256.SHA224_IV = Sha256.H0_224 := by
  unfold sha256.SHA224_IV; rfl

theorem engine_new_spec (iv : Array Std.U32 8#usize) :
    sha256.Engine.new iv 0#u64 ⦃ e => EInv (hv iv) 0 [] e ⦄ := by
  unfold sha256.Engine.new
  simp only [WP.spec_ok]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Model.blocks32, tailOf, Array.repeat]

theorem digest32_len (H : Sha256.HashValue) : (Model.digest32 H).length = 32 := by
  simp [Model.digest32, beBytes_len]

/-- The hash value `finalize` returns, from the absorbed message `m`. -/
theorem engine_finalize_hash (S0 : Sha256.HashValue) (m : List Std.U8) (e : sha256.Engine)
    (h : EInv S0 0 m e) (hb : m.length < 2 ^ 64) :
    sha256.Engine.finalize e ⦃ r => hv r.state = Model.hash256 S0 (m.map w8) ⦄ := by
  apply WP.spec_mono (finalize_spec S0 0 m e h (by omega))
  intro r hr
  rw [hr, Model.hash256, List.length_map, Nat.mul_zero, Nat.zero_add]

def Abs (S0 : Sha256.HashValue) (m : List Std.U8) (e : sha256.Engine) : Prop := EInv S0 0 m e

theorem sha256_new_spec : sha256.Sha256.new ⦃ h => Abs Sha256.H0_256 [] h.engine ⦄ := by
  unfold sha256.Sha256.new
  apply WP.spec_bind (engine_new_spec _)
  intro e he
  rw [iv256] at he
  exact (WP.spec_ok _).mpr he

theorem sha224_new_spec : sha256.Sha224.new ⦃ h => Abs Sha256.H0_224 [] h.engine ⦄ := by
  unfold sha256.Sha224.new
  apply WP.spec_bind (engine_new_spec _)
  intro e he
  rw [iv224] at he
  exact (WP.spec_ok _).mpr he

theorem sha256_update_spec (S0 : Sha256.HashValue) (m : List Std.U8) (h : sha256.Sha256)
    (data : Slice Std.U8) (hm : Abs S0 m h.engine) (hb : m.length + data.length < 2 ^ 64) :
    sha256.Sha256.update h data ⦃ h' => Abs S0 (m ++ data.val) h'.engine ⦄ := by
  simp only [sha256.Sha256.update, sha2_hmac.wipe.wipe_frames, bind_ok]
  apply WP.spec_bind (update_spec S0 0 m h.engine data hm (by omega))
  intro e he
  exact (WP.spec_ok _).mpr he

theorem sha224_update_spec (S0 : Sha256.HashValue) (m : List Std.U8) (h : sha256.Sha224)
    (data : Slice Std.U8) (hm : Abs S0 m h.engine) (hb : m.length + data.length < 2 ^ 64) :
    sha256.Sha224.update h data ⦃ h' => Abs S0 (m ++ data.val) h'.engine ⦄ := by
  simp only [sha256.Sha224.update, sha2_hmac.wipe.wipe_frames, bind_ok]
  apply WP.spec_bind (update_spec S0 0 m h.engine data hm (by omega))
  intro e he
  exact (WP.spec_ok _).mpr he

theorem sha256_finalize_spec (m : List Std.U8) (h : sha256.Sha256)
    (hm : Abs Sha256.H0_256 m h.engine) (hb : m.length < 2 ^ 64) :
    sha256.Sha256.finalize h ⦃ r =>
      Model.bytes (r.val.map w8) = Bytes.sha256 (Model.bytes (m.map w8)) ⦄ := by
  simp only [sha256.Sha256.finalize, sha256.Sha256.digest, sha2_hmac.wipe.wipe_frames,
    Std.bind_assoc, bind_ok, Std.uncurry_apply_pair, Std.bind_pure]
  apply WP.spec_bind (engine_finalize_hash _ m h.engine hm hb)
  intro e ha
  apply WP.spec_mono (digest_bytes_spec 32#usize e.state (by simp))
  intro r hr
  rw [SpecBytes.sha256_eq, hr, ← ha, List.take_of_length_le (by simp [digest32_len])]

theorem sha224_finalize_spec (m : List Std.U8) (h : sha256.Sha224)
    (hm : Abs Sha256.H0_224 m h.engine) (hb : m.length < 2 ^ 64) :
    sha256.Sha224.finalize h ⦃ r =>
      Model.bytes (r.val.map w8) = Bytes.sha224 (Model.bytes (m.map w8)) ⦄ := by
  simp only [sha256.Sha224.finalize, sha256.Sha224.digest, sha2_hmac.wipe.wipe_frames,
    Std.bind_assoc, bind_ok, Std.uncurry_apply_pair, Std.bind_pure]
  apply WP.spec_bind (engine_finalize_hash _ m h.engine hm hb)
  intro e ha
  apply WP.spec_mono (digest_bytes_spec 28#usize e.state (by simp))
  intro r hr
  rw [SpecBytes.sha224_eq, hr, ← ha]
  rfl

theorem slice_lt (data : Slice Std.U8) : data.length < 2 ^ 64 := by
  have := data.property
  have : Usize.max < 2 ^ 64 := by
    rcases System.Platform.numBits_eq with h | h <;> simp [Usize.max, Usize.numBits, h]
  scalar_tac

theorem sha256_spec (data : Slice Std.U8) :
    sha256.sha256 data ⦃ r =>
      Model.bytes (r.val.map w8) = Bytes.sha256 (Model.bytes (data.val.map w8)) ⦄ := by
  rw [show sha256.sha256 data = (do
      let h ← sha256.Sha256.new
      let h ← sha256.Sha256.update h data
      sha256.Sha256.finalize h) by
    simp only [sha256.sha256, sha256.Sha256.new, sha256.Sha256.update, sha256.Sha256.finalize,
      sha256.Sha256.digest, sha2_hmac.wipe.wipe_frames, Std.uncurry_apply_pair, Std.bind_pure, Std.bind_assoc,
      bind_ok]]
  have hd := slice_lt data
  apply WP.spec_bind sha256_new_spec
  intro h hh
  apply WP.spec_bind (sha256_update_spec _ [] h data hh (by simpa using hd))
  intro h' hh'
  exact sha256_finalize_spec data.val h' hh' hd

theorem sha224_spec (data : Slice Std.U8) :
    sha256.sha224 data ⦃ r =>
      Model.bytes (r.val.map w8) = Bytes.sha224 (Model.bytes (data.val.map w8)) ⦄ := by
  rw [show sha256.sha224 data = (do
      let h ← sha256.Sha224.new
      let h ← sha256.Sha224.update h data
      sha256.Sha224.finalize h) by
    simp only [sha256.sha224, sha256.Sha224.new, sha256.Sha224.update, sha256.Sha224.finalize,
      sha256.Sha224.digest, sha2_hmac.wipe.wipe_frames, Std.uncurry_apply_pair, Std.bind_pure, Std.bind_assoc,
      bind_ok]]
  have hd := slice_lt data
  apply WP.spec_bind sha224_new_spec
  intro h hh
  apply WP.spec_bind (sha224_update_spec _ [] h data hh (by simpa using hd))
  intro h' hh'
  exact sha224_finalize_spec data.val h' hh' hd

theorem flat_len (L : List (Array Std.U8 64#usize)) : (L.flatMap (·.val)).length = 64 * L.length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha := a.property
    simp only [List.flatMap_cons, List.length_append, ih, List.length_cons] at ha ⊢
    rw [ha]; simp; omega

/-- `sha256_compress` absorbs whole blocks: Rust bounds a slice's size in bytes by `isize::MAX`,
so the flattened length `64 * blocks.length` stays within `usize`. -/
theorem sha256_compress_spec (state : Array Std.U32 8#usize) (blocks : Slice (Array Std.U8 64#usize))
    (hl : 64 * blocks.length ≤ Usize.max) :
    sha256.sha256_compress state blocks ⦃ r =>
      hv r = (Model.blocks32 ((blocks.val.flatMap (·.val)).map w8)).foldl Sha256.compress
        (hv state) ⦄ := by
  simp only [sha256.sha256_compress, sha2_hmac.wipe.wipe_frames, bind_ok, Std.bind_pure]
  unfold core.slice.SliceArray.as_flattened
  have hf := flat_len blocks.val
  rw [dite_eq_left_of_eq_true (eq_true (by rw [hf]; exact hl))]
  simp only [bind_ok]
  apply WP.spec_mono (compress_spec state _ (by rw [Slice.length, Slice.from_val, hf]; omega))
  intro r hr
  rw [hr, Slice.from_val]

/-- As `sha256_compress_spec`, without the stack wipe. -/
theorem sha256_compress_unwiped_spec (state : Array Std.U32 8#usize)
    (blocks : Slice (Array Std.U8 64#usize)) (hl : 64 * blocks.length ≤ Usize.max) :
    sha256.sha256_compress_unwiped state blocks ⦃ r =>
      hv r = (Model.blocks32 ((blocks.val.flatMap (·.val)).map w8)).foldl Sha256.compress
        (hv state) ⦄ := by
  unfold sha256.sha256_compress_unwiped core.slice.SliceArray.as_flattened
  have hf := flat_len blocks.val
  rw [dite_eq_left_of_eq_true (eq_true (by rw [hf]; exact hl))]
  simp only [bind_ok]
  apply WP.spec_mono (compress_spec state _ (by rw [Slice.length, Slice.from_val, hf]; omega))
  intro r hr
  rw [hr, Slice.from_val]

theorem sha256_compress_portable_spec (state : Array Std.U32 8#usize)
    (blocks : Slice (Array Std.U8 64#usize)) (hl : 64 * blocks.length ≤ Usize.max) :
    sha256.sha256_compress_portable state blocks ⦃ r =>
      hv r = (Model.blocks32 ((blocks.val.flatMap (·.val)).map w8)).foldl Sha256.compress
        (hv state) ⦄ := by
  simp only [sha256.sha256_compress_portable, sha2_hmac.wipe.wipe_portable_frames, bind_ok,
    Std.bind_pure]
  unfold core.slice.SliceArray.as_flattened
  have hf := flat_len blocks.val
  rw [dite_eq_left_of_eq_true (eq_true (by rw [hf]; exact hl))]
  simp only [bind_ok]
  apply WP.spec_mono (compress_portable_spec state _ (by rw [Slice.length, Slice.from_val, hf]; omega))
  intro r hr
  rw [hr, Slice.from_val]

end Sha2Hmac.C256
