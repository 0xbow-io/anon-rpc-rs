/-
Facts about `Spec.OnionDesc` itself (rend-spec-v3, section 2.5.3). `decrypt_encrypt` shows the
specification is not vacuous: a layer sealed as the section's encryption side does it opens to its
plaintext. With `Proofs.OnionDesc.decrypt_spec`, `Layer::decrypt` returns that plaintext.
-/
import AnonRpcTor.Spec.OnionDesc
import KeccakKmac.Proofs.Sponge

namespace AnonRpcTor.Proofs.OnionDescSpec

open AnonRpcTor.Spec AnonRpcTor.Spec.Tor1

theorem sha3_length (m : List Nat) : (OnionAddress.sha3_256 m).length = 32 := by
  unfold OnionAddress.sha3_256
  rw [Keccak.SpongeBytes.sha3_256_hash, keccak_kmac.Sponge.stream_eq 136 (by decide)]
  simp only [List.length_map, List.length_ofFn]

theorem xorFrom_length (key : Nat → Nat) (p : Nat) (l : List Nat) :
    (xorFrom key p l).length = l.length := by
  induction l generalizing p with
  | nil => rfl
  | cons x l ih => simp [xorFrom, ih]

theorem xorFrom_xorFrom (key : Nat → Nat) (p : Nat) (l : List Nat) :
    xorFrom key p (xorFrom key p l) = l := by
  induction l generalizing p with
  | nil => rfl
  | cons x l ih => simp [xorFrom, ih]

/-- Not vacuous: a layer the service sealed as section 2.5.3 says opens to its plaintext. With
`decrypt_spec`, `Layer::decrypt` returns that plaintext on such a layer. -/
theorem decrypt_encrypt (ks : List Nat → List Nat → Nat → Nat) (secret subcred : List Nat)
    (revision : Nat) (constant salt plaintext : List Nat) (hs : salt.length = 16) :
    OnionDesc.decrypt ks secret subcred revision constant
      (OnionDesc.encrypt ks secret subcred revision constant salt plaintext) = some plaintext := by
  have henc : OnionDesc.encrypt ks secret subcred revision constant salt plaintext =
      salt ++ xorFrom (ks (OnionDesc.secretKey (OnionDesc.keys secret subcred revision salt constant))
        (OnionDesc.secretIv (OnionDesc.keys secret subcred revision salt constant))) 0 plaintext ++
      OnionDesc.mac (OnionDesc.macKey (OnionDesc.keys secret subcred revision salt constant)) salt
        (xorFrom (ks (OnionDesc.secretKey (OnionDesc.keys secret subcred revision salt constant))
          (OnionDesc.secretIv (OnionDesc.keys secret subcred revision salt constant))) 0 plaintext) :=
    rfl
  rw [henc]
  generalize hK : OnionDesc.keys secret subcred revision salt constant = K
  generalize he : xorFrom (ks (OnionDesc.secretKey K) (OnionDesc.secretIv K)) 0 plaintext = e
  have hel : e.length = plaintext.length := by rw [← he, xorFrom_length]
  have hml : (OnionDesc.mac (OnionDesc.macKey K) salt e).length = 32 := sha3_length _
  generalize hm : OnionDesc.mac (OnionDesc.macKey K) salt e = m at hml
  have hlen : (salt ++ e ++ m).length = 16 + plaintext.length + 32 := by
    simp only [List.length_append, hs, hel, hml]
  have h1 : (salt ++ e ++ m).take 16 = salt := by
    rw [List.append_assoc, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have h2 : ((salt ++ e ++ m).drop 16).take ((salt ++ e ++ m).length - 48) = e := by
    rw [hlen, List.append_assoc, List.drop_append_of_le_length (by omega),
      List.drop_of_length_le (by omega : salt.length ≤ 16), List.nil_append,
      show 16 + plaintext.length + 32 - 48 = e.length by omega, List.take_left]
  have h3 : (salt ++ e ++ m).drop ((salt ++ e ++ m).length - 32) = m := by
    rw [hlen, show 16 + plaintext.length + 32 - 32 = (salt ++ e).length by
      simp only [List.length_append, hs, hel]; omega, List.drop_left]
  unfold OnionDesc.decrypt
  rw [if_neg (by omega)]
  simp only [h1, h2, h3, hK, hm, ite_true]
  rw [← he, xorFrom_xorFrom]

end AnonRpcTor.Proofs.OnionDescSpec
