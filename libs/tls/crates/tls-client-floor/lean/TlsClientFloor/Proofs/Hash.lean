import TlsClientFloor.Proofs.Bridge
import Sha2Hmac.Proofs.Inst256
import Sha2Hmac.Proofs.Inst512

/-!
# The transcript hash and HMAC

The floor's running hash and its HMAC are FIPS 180-4's SHA-256 and SHA-384 and RFC 2104's HMAC on
them, by sha2-hmac's theorems: `HashLaw` and `HmacLaw` hold for `Floor<E>`.
-/

open Aeneas Aeneas.Std Result
open tls_client_floor

namespace TlsClientFloor

open TlsClient TlsClient.CodecP TlsClient.SuiteP TlsClient.HkdfP TlsClient.ScheduleP

/-- `h` has absorbed `m`, which is short enough for the length field of FIPS 180-4's padding. -/
def HashAbs (alg : _root_.tls_client.suite.HashAlg) (m : List Std.U8) (h : hash.Hash) : Prop :=
  m.length < 2 ^ 64 ∧ match alg, h with
    | .Sha256, .Sha256 s => Sha2Hmac.C256.PAbs Sha2.Spec.Sha256.H0_256 m s.engine
    | .Sha384, .Sha384 s => Sha2Hmac.C512.PAbs Sha2.Spec.Sha512.H0_384 m s.engine
    | _, _ => False

theorem front_setSlice (l s : List Std.U8) (h : s.length ≤ l.length) :
    (l.setSlice! 0 s).take s.length = s := by
  simpa using take_setSlice l s 0 [] (by simp) (by omega)

/-- `put` writes the digest over the front of the buffer. -/
theorem put_spec (digest : Slice Std.U8) (out : Array Std.U8 48#usize) (h : digest.length ≤ 48) :
    hash.put digest out ⦃ r => r.1.val = digest.length ∧
      r.2.val.take digest.length = digest.val ⦄ := by
  unfold hash.put
  step*
  have := front_setSlice out.val digest.val (by simp; exact h)
  simp_all [Slice.length]

theorem digest_bs {Hs : Sha2.Spec.HashFunction} (d : List Std.U8) (m : List Std.U8)
    (h : d.map Sha2Hmac.w8 = Sha2Hmac.HmacP.hl Hs (m.map Sha2Hmac.w8)) :
    bs d = Hs.hash (bs m) := by
  have := Sha2Hmac.HmacP.bytes_hl Hs (m.map Sha2Hmac.w8)
  rw [← h] at this
  exact this

/-! ## The transcript hash -/

theorem hash_law {E : Type} (e : Entropy E) (p : Floor E) : HashLaw (floor e) p HashAbs where
  new alg := by
    cases alg
    · change hash.Hash.new .Sha256 ⦃ h => HashAbs .Sha256 [] h ⦄
      unfold hash.Hash.new
      apply WP.spec_bind Sha2Hmac.C256.lawful256.new
      intro s hs
      exact (WP.spec_ok _).mpr ⟨by simp, hs⟩
    · change hash.Hash.new .Sha384 ⦃ h => HashAbs .Sha384 [] h ⦄
      unfold hash.Hash.new
      apply WP.spec_bind Sha2Hmac.C512.lawful_sha384.new
      intro s hs
      exact (WP.spec_ok _).mpr ⟨by simp, hs⟩
  update alg m h data hm hb := by
    have hl : (m ++ data.val).length < 2 ^ 64 := by simpa using hb
    obtain ⟨h1, h2⟩ := hm
    change hash.Hash.Insts.Tls_clientProviderTranscriptHash.update h data ⦃ _ ⦄
    unfold hash.Hash.Insts.Tls_clientProviderTranscriptHash.update
    cases alg <;> cases h <;> simp only at h2
    · apply WP.spec_bind (Sha2Hmac.C256.lawful256.update m _ data h2 hb)
      intro s hs
      exact (WP.spec_ok _).mpr ⟨hl, hs⟩
    · apply WP.spec_bind (Sha2Hmac.C512.lawful_sha384.update m _ data h2 hb)
      intro s hs
      exact (WP.spec_ok _).mpr ⟨hl, hs⟩
  current alg m h out hm := by
    obtain ⟨h1, h2⟩ := hm
    change hash.Hash.Insts.Tls_clientProviderTranscriptHash.current h out ⦃ _ ⦄
    unfold hash.Hash.Insts.Tls_clientProviderTranscriptHash.current
    cases alg <;> cases h <;> simp only at h2
    · apply WP.spec_bind (Sha2Hmac.C256.lawful256.clone m _ h2)
      intro s hs
      apply WP.spec_bind (Sha2Hmac.C256.lawful256.finalize m s hs h1)
      intro d hd
      apply WP.spec_bind (Sha2Hmac.C256.lawful256.as_ref d)
      intro a ha
      have hn : a.length = 32 := by rw [Slice.length, ha]; simp
      apply WP.spec_mono (put_spec a out (by omega))
      rintro ⟨n, o⟩ ⟨k1, k2⟩
      rw [hn] at k1 k2
      exact ⟨k1, (congrArg bs (k2.trans ha)).trans (digest_bs _ _ hd)⟩
    · apply WP.spec_bind (Sha2Hmac.C512.lawful_sha384.clone m _ h2)
      intro s hs
      apply WP.spec_bind (Sha2Hmac.C512.lawful_sha384.finalize m s hs h1)
      intro d hd
      apply WP.spec_bind (Sha2Hmac.C512.lawful_sha384.as_ref d)
      intro a ha
      have hn : a.length = 48 := by rw [Slice.length, ha]; simp
      apply WP.spec_mono (put_spec a out (by omega))
      rintro ⟨n, o⟩ ⟨k1, k2⟩
      rw [hn] at k1 k2
      exact ⟨k1, (congrArg bs (k2.trans ha)).trans (digest_bs _ _ hd)⟩

/-! ## HMAC -/

theorem mac_spec {H D S : Type} {i : sha2_hmac.hash.HashFunction H D S}
    {Hs : Sha2.Spec.HashFunction} {Abs : List Std.U8 → H → Prop} {KS : List Std.U8 → S → Prop}
    {dv : D → List Std.U8} (law : Sha2Hmac.HmacP.Lawful i Hs Abs KS dv)
    (hL : Hs.L ≤ 48) (key : Slice Std.U8) (parts : Array (Slice Std.U8) 3#usize)
    (out : Array Std.U8 48#usize) (hb : (parts.val.flatMap (·.val)).length < 2 ^ 63) :
    hash.mac i key parts out ⦃ o => (o.val.take Hs.L).map w8 =
      hm Hs (key.val.map w8) ((parts.val.flatMap (·.val)).map w8) ⦄ := by
  obtain ⟨a, b, c, habc⟩ : ∃ a b c, parts.val = [a, b, c] := by
    have hl := parts.property
    generalize parts.val = l at hl
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩ <;>
      first | exact ⟨a, b, c, rfl⟩ | (simp at hl)
  simp only [habc, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hb ⊢
  have h1 : (a.val ++ (b.val ++ c.val)).length = a.length + b.length + c.length := by
    simp [Slice.length]; omega
  rw [h1] at hb
  unfold hash.mac
  apply WP.spec_bind (Sha2Hmac.HmacP.new_spec law key)
  intro m hm0
  step as ⟨x, hx⟩
  apply WP.spec_bind (Sha2Hmac.HmacP.update_spec law _ [] m x hm0 (by simp_all; omega))
  intro m1 hm1
  step as ⟨y, hy⟩
  apply WP.spec_bind (Sha2Hmac.HmacP.update_spec law _ _ m1 y hm1 (by simp_all; omega))
  intro m2 hm2
  step as ⟨z, hz⟩
  apply WP.spec_bind (Sha2Hmac.HmacP.update_spec law _ _ m2 z hm2 (by simp_all <;> omega))
  intro m3 hm3
  apply WP.spec_bind (Sha2Hmac.HmacP.finalize_spec law _ _ m3 hm3 (by simp_all <;> omega))
  intro t ht
  apply WP.spec_bind (law.as_ref t)
  intro d hd
  have hdl : d.length = Hs.L := by
    have := congrArg List.length ht
    rw [List.length_map, Sha2Hmac.HmacP.hmacL, Sha2Hmac.HmacP.hl_len Hs law.hHL] at this
    rw [Slice.length, hd]; exact this
  apply WP.spec_bind (put_spec d out (by omega))
  rintro ⟨n, o⟩ ⟨-, k2⟩
  refine (WP.spec_ok _).mpr ?_
  rw [hdl] at k2
  simp only at k2
  rw [k2, hd]
  have he := Sha2Hmac.HmacP.hmac_eq Hs law.hLB law.hHL (key.val.map w8)
    ((a.val ++ (b.val ++ c.val)).map w8)
  unfold hm
  rw [show B = Sha2Hmac.Model.bytes from rfl, he]
  simp only [Sha2Hmac.Model.bytes, List.toList_toArray]
  refine ht.trans ?_
  simp_all [List.append_assoc]
  rfl

theorem hmac_law {E : Type} (e : Entropy E) (p : Floor E) : HmacLaw (floor e) p where
  hmac alg key parts out hb := by
    cases alg
    · exact mac_spec (i :=
        sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328)
        Sha2Hmac.C256.lawful256 (by decide) key parts out hb
    · exact mac_spec (i :=
        sha2_hmac.sha512.Sha384.Insts.Sha2_hmacHashHashFunctionArrayU848ArrayU648)
        Sha2Hmac.C512.lawful_sha384 (by decide) key parts out hb

end TlsClientFloor
