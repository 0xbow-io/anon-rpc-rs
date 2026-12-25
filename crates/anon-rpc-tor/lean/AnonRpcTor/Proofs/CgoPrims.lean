import AnonRpcTor.Funs
import AnonRpcTor.Proofs.CgoBytes

/-!
# What the CGO layer uses of aes-gcm, ct-choice and ct-wipe

`Prims` collects the facts the CGO proofs take from the crates `cgo.rs` calls: AES-128 and its
inverse under a key the cipher holds, POLYVAL under a key the hash holds, counter mode under a key
from an initial counter block with some keystream spent, `ct_eq` on 16-octet arrays as equality,
and the wipes and the `dit` guard returning. `AnonRpcTor.Cgo.Host` builds one from aes-gcm's
theorems on this target, so every theorem over `Prims` holds of the extracted code.
-/

open Aeneas Aeneas.Std Result

namespace AnonRpcTor.Cgo

open Aead.Spec AnonRpcTor.Spec.Cgo AesGcm.GhashHash

/-- An extracted array as a fixed-length octet string. -/
def vec {N : Std.Usize} (a : Std.Array Std.U8 N) : Vector UInt8 N.val :=
  ⟨(a.val.map toU8).toArray, by simp⟩

/-- An extracted cell body as the specification's tag and rest. -/
def cellOf (b : Std.Array Std.U8 509#usize) : Cell :=
  (take (bytesOf b.val) 0 16, (bytesOf b.val).extract 16 509)

structure Prims where
  EncKeyed : aes_gcm.block.Aes128Enc → Block → Prop
  DecKeyed : aes_gcm.block.Aes128Dec → Block → Prop
  UhfKeyed : {N : Std.Usize} → aes_gcm.polyval.Uhf N → Block → Prop
  /-- Counter mode under the AES-128 key `K` from the initial block `T1`, `o` octets spent. -/
  CtrAt : aes_gcm.ctr.Ctr 11#usize → Block → Block → Nat → Prop
  enc_new : ∀ key, aes_gcm.block.Aes128Enc.new key ⦃ e => EncKeyed e (blk key) ⦄
  enc : ∀ e K, EncKeyed e K → ∀ x,
    aes_gcm.block.Aes128Enc.encrypt e x ⦃ r => blk r = encBc K (blk x) ⦄
  dec_new : ∀ key, aes_gcm.block.Aes128Dec.new key ⦃ d => DecKeyed d (blk key) ⦄
  dec : ∀ d K, DecKeyed d K → ∀ x,
    aes_gcm.block.Aes128Dec.decrypt d x ⦃ r => blk r = decBc K (blk x) ⦄
  uhf_new : ∀ (N : Std.Usize), (N.val = 2 ∨ N.val = 8) → ∀ h,
    aes_gcm.polyval.Uhf.new N h ⦃ u => UhfKeyed u (blk h) ⦄
  hash_padded : ∀ {N} (u : aes_gcm.polyval.Uhf N) H, UhfKeyed u H → ∀ lead rest,
    aes_gcm.polyval.Uhf.hash_padded u lead rest ⦃ out =>
      blk out = Polyval.polyval H (lead.val.map blk ++ Polyval.padBlocks (bytesOf rest.val)) ⦄
  hash_one : ∀ {N} (u : aes_gcm.polyval.Uhf N) H, UhfKeyed u H → ∀ block,
    aes_gcm.polyval.Uhf.hash_one u block ⦃ out =>
      blk out = Polyval.polyval H [blk block] ⦄
  ctr_new : ∀ key iv, aes_gcm.ctr.Ctr11.new key iv ⦃ c => CtrAt c (blk key) (blk iv) 0 ⦄
  ctr_restart : ∀ c K T1 o, CtrAt c K T1 o → ∀ iv,
    aes_gcm.ctr.Ctr.restart c iv ⦃ c' => CtrAt c' K (blk iv) 0 ⦄
  ctr_apply : ∀ c K T1 o, CtrAt c K T1 o → ∀ data,
    aes_gcm.ctr.Ctr.apply c data ⦃ r =>
      CtrAt r.1 K T1 (o + data.length) ∧
        AesGcm.CtrMode.XorAt (Ctr.keystream (encBc K) T1) o data.val r.2.val ⦄
  wipe : ∀ x : Std.U8, ∃ y,
    anon_rpc_tor.ct_wipe.wipe.Wipe.Blanket.wipe anon_rpc_tor.U8.Insts.Ct_wipeWipePlain x = ok y
  guard : ∃ g, anon_rpc_tor.ecc_field.dit.dit_state.Guard.set = ok g
  ct_eq : ∀ a b : Std.Array Std.U8 16#usize, ∃ c,
    anon_rpc_tor.ct_choice.traits.CtEq.ct_eq.default
      (anon_rpc_tor.Array.Insts.Ct_choiceTraitsCtEq 16#usize
        anon_rpc_tor.U8.Insts.Ct_choiceTraitsCtEq) a b = ok c ∧
      _root_.ct_choice.choice.Choice.to_bool c = ok (decide (a = b))

end AnonRpcTor.Cgo
