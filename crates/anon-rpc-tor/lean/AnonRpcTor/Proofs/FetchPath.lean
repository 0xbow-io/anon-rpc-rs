/-
`onion::desc::fetch_path` (`src/onion/desc.rs`) against `Spec.FetchPath`: the path is
`/tor/hs/3/` and the unpadded Base64 of the blinded key (`fetch_path_spec`). `encodes_eq` reads
ct-base64's `Encodes` for the unpadded standard alphabet as the specification's `encode`, through
the six-bit groups (`encode_get`) and RFC 4648's table (`sym_eq`).
-/
import AnonRpcTor.Proofs.DirClient
import AnonRpcTor.Spec.FetchPath
import CtBase64.Proofs.Entry
import CtBase64.Proofs.Roundtrip

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Proofs.FetchPath

open AnonRpcTor.Spec.FetchPath AnonRpcTor.Proofs

/-- Octet `j` of `l`, or zero past its end. -/
def byteN (l : List Nat) (j : Nat) : Nat := l.getD j 0

/-- The six bits that character `k` encodes. -/
def groupN (l : List Nat) (k : Nat) : Nat :=
  let x := byteN l (3 * (k / 4))
  let y := byteN l (3 * (k / 4) + 1)
  let z := byteN l (3 * (k / 4) + 2)
  if k % 4 = 0 then x / 4
  else if k % 4 = 1 then x % 4 * 16 + y / 16
  else if k % 4 = 2 then y % 16 * 4 + z / 64
  else z % 64

theorem encode_length : ∀ l : List Nat, (encode l).length = (4 * l.length + 2) / 3
  | a :: b :: c :: rest => by
    simp only [encode, List.length_cons, encode_length rest]; omega
  | [a, b] => by simp [encode]
  | [a] => by simp [encode]
  | [] => by simp [encode]

theorem groupN_succ (a b c : Nat) (rest : List Nat) (k : Nat) :
    groupN (a :: b :: c :: rest) (k + 4) = groupN rest k := by
  have e : ∀ i, byteN (a :: b :: c :: rest) (3 * ((k + 4) / 4) + i) = byteN rest (3 * (k / 4) + i) := by
    intro i
    have : 3 * ((k + 4) / 4) + i = (3 * (k / 4) + i) + 3 := by omega
    rw [this]; simp [byteN]
  have e0 := e 0
  simp only [Nat.add_zero] at e0
  simp only [groupN, e0, e 1, e 2, Nat.add_mod_right]

theorem encode_get : ∀ (l : List Nat) (k : Nat), k < (encode l).length →
    (encode l)[k]! = symbol (groupN l k)
  | a :: b :: c :: rest, k, hk => by
    by_cases h4 : k < 4
    · interval_cases k <;> simp [encode, groupN, byteN]
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 4 := ⟨k - 4, by omega⟩
      have hk' : k' < (encode rest).length := by simp [encode] at hk; omega
      simp only [encode, List.getElem!_cons_succ, groupN_succ]
      exact encode_get rest k' hk'
  | [a, b], k, hk => by
    simp [encode] at hk
    interval_cases k <;> simp [encode, groupN, byteN]
  | [a], k, hk => by
    simp [encode] at hk
    interval_cases k <;> simp [encode, groupN, byteN]
  | [], k, hk => by simp [encode] at hk

theorem byteAt_eq (bs : List Std.U8) (j : Nat) : ct_base64.byteAt bs j = byteN (nats bs) j := by
  unfold ct_base64.byteAt byteN
  by_cases h : j < bs.length
  · rw [if_pos h, getElem!_pos bs j h, List.getD_eq_getElem?_getD]
    simp [h]
  · rw [if_neg h, List.getD_eq_default]; simp; omega

theorem group_eq (bs : List Std.U8) (k : Nat) : ct_base64.group bs k = groupN (nats bs) k := by
  simp only [ct_base64.group, groupN, byteAt_eq]

theorem sym_eq : ∀ v < 64, ct_base64.sym .StandardUnpadded v = symbol v := by
  decide +kernel

/-- ct-base64's unpadded standard text of `bs` is the specification's `encode`. -/
theorem encodes_eq (bs text : List Std.U8) (h : ct_base64.Encodes .StandardUnpadded bs text) :
    nats text = encode (nats bs) := by
  obtain ⟨hl, hk⟩ := h
  have hpad : ct_base64.textLength .StandardUnpadded bs.length = (4 * bs.length + 2) / 3 := rfl
  have hlen : (nats text).length = (encode (nats bs)).length := by
    rw [encode_length]; simp [hl, hpad]
  apply List.ext_getElem hlen
  intro k h1 h2
  have hk' : k < text.length := by simpa using h1
  have hsc : k < ct_base64.symbolCount bs.length := by
    rw [hl, hpad] at hk'; exact hk'
  have e := hk k hk'
  rw [if_pos hsc, sym_eq _ (ct_base64.group_lt bs k), group_eq] at e
  rw [← getElem!_pos (encode (nats bs)) k h2, encode_get _ _ h2, ← e]
  simp [nats, getElem!_pos text k hk']

theorem strBytes_deref (s : String) (h) :
    strBytes (Slice.from (onionStringBytes s) h) = s.toByteArray := by
  apply ByteArray.ext
  simp only [strBytes, onionStringBytes, Slice.from_val, List.map_map]
  rw [show (_ ∘ _) = (id : UInt8 → UInt8) from funext fun b => rfl, List.map_id]

theorem prefix_len (h) : (Slice.len (toStr "/tor/hs/3/" h)).val = 10 := by
  simp [Slice.len, toStr]
  decide +kernel

theorem fetch_path_len : onion.desc.FETCH_PATH_LEN ⦃ n => n.val = 53 ⦄ := by
  unfold onion.desc.FETCH_PATH_LEN onion.keys.KEY_LEN onion.desc.FETCH_PATH_PREFIX
  simp only [core.str.Str.len, bind_ok]
  step*
  all_goals (simp only [prefix_len] at *; scalar_tac)

theorem prefix_octets : nats (stringOctets "/tor/hs/3/") = PREFIX.toList.map Char.toNat := by
  decide +kernel

/-- `fetch_path`: `/tor/hs/3/` and the unpadded Base64 of the blinded key. -/
theorem fetch_path_spec (key : Std.Array Std.U8 32#usize) :
    onion.desc.fetch_path key ⦃ s => nats (stringOctets s) = fetchPath (nats key.val) ⦄ := by
  unfold onion.desc.fetch_path
  apply WP.spec_bind fetch_path_len
  intro n _
  simp only [bind_ok, alloc.string.String.with_capacity, onion.desc.FETCH_PATH_PREFIX,
    push_str_toStr, lift, onion.desc.base64_unpadded]
  have hfit : 4 * ((Array.to_slice key).length / 3) + 4 ≤ Usize.max := by
    simp [Array.to_slice, Slice.length]; scalar_tac
  apply WP.spec_bind (ct_base64.encode_spec _ _ hfit)
  intro s hs
  simp only [alloc.string.String.Insts.CoreOpsDerefDerefStr.deref]
  have hto : ct_base64.textOctets s = stringOctets s := rfl
  rw [hto] at hs
  have hlen : (onionStringBytes s).length ≤ Usize.max := by
    have h1 := hs.1
    have h2 : (onionStringBytes s).length = (stringOctets s).length := rfl
    simp only [Array.to_slice, Slice.from_val, ct_base64.textLength, ct_base64.Alphabet.pad,
      ct_base64.symbolCount] at h1
    rw [h2, h1]; simp; scalar_tac
  rw [dif_pos hlen]
  apply WP.spec_bind (Pₘ := fun x : Str => x = Slice.from (onionStringBytes s) hlen)
    ((WP.spec_ok _).mpr rfl)
  rintro x rfl
  have hv : (strBytes (Slice.from (onionStringBytes s) hlen)).IsValidUTF8 := by
    rw [strBytes_deref]; exact s.isValidUTF8
  unfold alloc.string.String.push_str
  rw [dif_pos hv]
  simp only [WP.spec_ok, octets_append, nats_append]
  have hf : ∀ h, String.fromUTF8 (strBytes (Slice.from (onionStringBytes s) hlen)) h = s := by
    intro h
    apply String.toByteArray_inj.1
    simp [strBytes_deref]
  rw [hf, encodes_eq _ _ hs, prefix_octets]
  simp [fetchPath, stringOctets, Array.to_slice]

end AnonRpcTor.Proofs.FetchPath
