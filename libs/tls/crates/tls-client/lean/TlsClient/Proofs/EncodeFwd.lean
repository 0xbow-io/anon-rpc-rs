import TlsClient.Proofs.Encode

/-!
# The ClientHello's encoding exists

`EncodeP.hello_inv` says that the client writes what the specification encodes whenever the
specification encodes the message. Here is the other half: whenever the client's own encoding of
its fields exists and the fields meet section 4's floors, the specification's does too, so the two
are equal.
-/

open Aeneas Aeneas.Std Result
open tls_client

namespace TlsClient.EncodeP

open TlsClient.CodecP
open TlsClient.MessageP
open Tls.Spec (EncodeError)

theorem bind_ok_fwd {α β : Type} {m : Except EncodeError α} {k : α → Except EncodeError β} {a : α}
    {r : Except EncodeError β} (h : m = .ok a) (hk : k a = r) : (m >>= k) = r := by
  subst h; exact hk

theorem vector_fwd {floor ceiling n : Nat} {b e : ByteArray} (h : framed n (.ok b) = .ok e)
    (hn : Tls.Spec.lengthWidth ceiling = n) (h1 : 1 ≤ n) (h4 : n ≤ 4) (hf : floor ≤ b.size)
    (hc : b.size < 256 ^ n → b.size ≤ ceiling) :
    Tls.Spec.Encoder.vector floor ceiling b = .ok e := by
  obtain ⟨b', hb, hl, he, _⟩ := framed_ok h1 h4 h
  obtain rfl := ok_inj hb
  have := hc hl
  unfold Tls.Spec.Encoder.vector
  rw [ite_of_neg (by omega), ite_of_neg (by omega), hn, he]; rfl

theorem uint_fwd {n v : Nat} (h : v < 256 ^ n) :
    Tls.Spec.Encoder.uint n v = .ok (Tls.Spec.uintBytes n v) := by
  unfold Tls.Spec.Encoder.uint; rw [ite_of_pos h]; rfl

theorem u16_fwd (v : Std.U16) : Tls.Spec.Encoder.uint 2 v.val = .ok (Tls.Spec.u16 v.val) :=
  uint_fwd (by have := v.hBounds; scalar_tac)

theorem encAll_fwd {T S : Type} {enc : T → Except EncodeError ByteArray}
    {spec : S → Except EncodeError ByteArray} {g : T → S} :
    ∀ (l : List T) {e : ByteArray}, (∀ x ∈ l, ∀ b, enc x = .ok b → spec (g x) = .ok b) →
      encAll enc l = .ok e → ∃ r, (l.map g).mapM spec = .ok r ∧ Tls.Spec.concatAll r = e
  | [], e, _, h => ⟨[], rfl, by rw [← ok_inj h]; rfl⟩
  | x :: xs, e, hg, h => by
    obtain ⟨a, b, ha, hb, rfl⟩ := encAll_cons_inv h
    obtain ⟨r, hr, hc⟩ := encAll_fwd xs (fun y hy => hg y (List.mem_cons_of_mem _ hy)) hb
    refine ⟨a :: r, ?_, by rw [concatAll_cons, hc]⟩
    rw [List.map_cons, List.mapM_cons]
    exact bind_ok_fwd (hg x (by simp) a ha) (bind_ok_fwd hr rfl)

theorem u16s_size : ∀ (l : List Std.U16) {b : ByteArray},
    encAll (fun v : Std.U16 => .ok (Tls.Spec.u16 v.val)) l = .ok b → b.size = 2 * l.length
  | [], b, h => by rw [← ok_inj h]; rfl
  | x :: xs, b, h => by
    obtain ⟨a, c, ha, hc, rfl⟩ := encAll_cons_inv h
    rw [ByteArray.size_append, u16s_size xs hc, ← ok_inj ha, u16_size, List.length_cons]; omega

theorem codes_fwd {ceiling : Nat} {l : List Std.U16} {e : ByteArray}
    (h : framed 2 (encAll (fun v : Std.U16 => .ok (Tls.Spec.u16 v.val)) l) = .ok e)
    (hn : Tls.Spec.lengthWidth ceiling = 2) (hc : 2 ^ 16 - 2 ≤ ceiling) (hl : 1 ≤ l.length) :
    Tls.Spec.Encoder.u16Vector 2 ceiling (l.map (·.val)) = .ok e := by
  obtain ⟨b, hb, hlt, _, _⟩ := framed_ok (by omega) (by omega) h
  have hs := u16s_size l hb
  obtain ⟨r, hr, hrb⟩ := encAll_fwd (g := fun v : Std.U16 => v.val)
    (spec := Tls.Spec.Encoder.uint 2) l (fun x _ b hx => by rw [← ok_inj hx]; exact u16_fwd x) hb
  unfold Tls.Spec.Encoder.u16Vector Tls.Spec.Encoder.vectorOf
  refine bind_ok_fwd hr ?_
  rw [hrb]
  rw [hb] at h
  exact vector_fwd h hn (by omega) (by omega) (by omega) (by omega)

theorem extension_fwd {v : Tls.Spec.ExtensionValue} {d e : ByteArray}
    (ht : v.type < 2 ^ 16) (hd : Tls.Spec.encodeExtensionData v = .ok d)
    (h : extE v.type (.ok d) = .ok e) : Tls.Spec.encodeExtension v = .ok e := by
  obtain ⟨t, f, h1, h2, rfl, _⟩ := cat_ok h
  unfold Tls.Spec.encodeExtension
  refine bind_ok_fwd (uint_fwd (by omega)) (bind_ok_fwd hd ?_)
  refine bind_ok_fwd (vector_fwd h2 (by decide) (by omega) (by omega) (by omega) (by omega)) ?_
  rw [← ok_inj h1]; rfl

/-- An extension whose data is one list. -/
theorem extE_ok {t : Nat} {x : Except EncodeError ByteArray} {e : ByteArray}
    (h : extE t x = .ok e) : ∃ d, x = .ok d := by
  obtain ⟨_, _, _, h2, _⟩ := cat_ok h
  obtain ⟨d, hd, _⟩ := framed_ok (by omega) (by omega) h2
  exact ⟨d, hd⟩

/-- Section 4's floors on the fields: no list is empty, and no name, share or cookie is. -/
structure Floors (f : messages.ClientHelloFields) : Prop where
  suites : 1 ≤ f.cipher_suites.val.length
  serverName : ∀ s, f.server_name = some s → 1 ≤ s.val.length
  groups : 1 ≤ f.groups.val.length
  shares : ∀ k ∈ f.key_shares.val, 1 ≤ k.key_exchange.val.length
  schemes : 1 ≤ f.signature_schemes.val.length
  alpn : ∀ s ∈ f.alpn.val, 1 ≤ s.val.length
  cookie : ∀ c, f.cookie = some c → 1 ≤ c.val.length

theorem encAll_single {T : Type} {enc : T → Except EncodeError ByteArray} {x : T} {e : ByteArray}
    (h : enc x = .ok e) : encAll enc [x] = .ok e := by
  simp only [encAll, h, ByteArray.append_empty]

theorem encAll_append_fwd {T : Type} {enc : T → Except EncodeError ByteArray} :
    ∀ {xs ys : List T} {a b : ByteArray}, encAll enc xs = .ok a → encAll enc ys = .ok b →
      encAll enc (xs ++ ys) = .ok (a ++ b)
  | [], ys, a, b, h1, h2 => by rw [← ok_inj h1, ByteArray.empty_append]; exact h2
  | x :: xs, ys, a, b, h1, h2 => by
    obtain ⟨c, d, hc, hd, rfl⟩ := encAll_cons_inv h1
    simp only [List.cons_append, encAll, hc, encAll_append_fwd hd h2, ByteArray.append_assoc]

theorem name_fwd {s : Slice Std.U8} {a : ByteArray} (hs : 1 ≤ s.val.length)
    (h : serverNameE (bs s.val) = .ok a) :
    Tls.Spec.encodeExtension (.serverNameList [⟨0, bs s.val⟩]) = .ok a := by
  unfold serverNameE at h
  obtain ⟨d, hd⟩ := extE_ok h
  rw [hd] at h
  refine extension_fwd (d := d) (show (0 : Nat) < 2 ^ 16 by decide) ?_ h
  obtain ⟨b, hb, hlt, _, _⟩ := framed_ok (by omega) (by omega) hd
  obtain ⟨u, n, hu, hn, rfl, hsz⟩ := cat_ok hb
  have hv : Tls.Spec.Encoder.vector 1 (2 ^ 16 - 1) (bs s.val) = .ok n :=
    vector_fwd hn (by decide) (by omega) (by omega) (by simpa using hs) (by omega)
  have he : Tls.Spec.encodeServerName ⟨0, bs s.val⟩ = .ok (u ++ n) := by
    unfold Tls.Spec.encodeServerName
    exact bind_ok_fwd (uint_fwd (n := 1) (v := 0) (by decide)) (bind_ok_fwd hv (by rw [← ok_inj hu]; rfl))
  simp only [Tls.Spec.encodeExtensionData]
  refine bind_ok_fwd (a := [u ++ n]) ?_ ?_
  · rw [List.mapM_cons]; exact bind_ok_fwd he (bind_ok_fwd rfl rfl)
  · unfold Tls.Spec.Encoder.vectorOf
    rw [show Tls.Spec.concatAll [u ++ n] = u ++ n by
      rw [concatAll_cons]; exact ByteArray.append_empty]
    rw [hb] at hd
    refine vector_fwd hd (by decide) (by omega) (by omega) ?_ (by omega)
    obtain ⟨_, hb', _, _, hz⟩ := framed_ok (by omega) (by omega) hn
    rw [hsz]; omega

theorem share_fwd {k : messages.KeyShareEntry} {b : ByteArray} (hk : 1 ≤ k.key_exchange.val.length)
    (h : shareE k = .ok b) : Tls.Spec.encodeKeyShareEntry (shareOf k) = .ok b := by
  obtain ⟨t, d, ht, hd, rfl, _⟩ := cat_ok h
  unfold Tls.Spec.encodeKeyShareEntry
  refine bind_ok_fwd (u16_fwd k.group) (bind_ok_fwd
    (vector_fwd hd (by decide) (by omega) (by omega) (by simpa [shareOf] using hk) (by omega)) ?_)
  rw [← ok_inj ht]; rfl

theorem codes_ext_fwd {v : Tls.Spec.ExtensionValue} {l : Slice Std.U16} {ceiling : Nat}
    {a : ByteArray} (ht : v.type < 2 ^ 16)
    (hd : Tls.Spec.encodeExtensionData v =
      Tls.Spec.Encoder.u16Vector 2 ceiling (l.val.map (·.val)))
    (hn : Tls.Spec.lengthWidth ceiling = 2) (hc : 2 ^ 16 - 2 ≤ ceiling) (hl : 1 ≤ l.val.length)
    (h : codesE v.type l = .ok a) : Tls.Spec.encodeExtension v = .ok a := by
  unfold codesE at h
  obtain ⟨d, h2⟩ := extE_ok h
  rw [h2] at h
  exact extension_fwd ht (by rw [hd]; exact codes_fwd h2 hn hc hl) h

/-- An extension whose data is a list of variable-size entries. -/
theorem list_ext_fwd {T S : Type} {enc : T → Except EncodeError ByteArray}
    {spec : S → Except EncodeError ByteArray} {g : T → S} {v : Tls.Spec.ExtensionValue}
    {l : List T} {floor : Nat} {a : ByteArray} (ht : v.type < 2 ^ 16)
    (hd : Tls.Spec.encodeExtensionData v =
      (do Tls.Spec.Encoder.vectorOf floor (2 ^ 16 - 1) (← (l.map g).mapM spec)))
    (hg : ∀ x ∈ l, ∀ b, enc x = .ok b → spec (g x) = .ok b)
    (hf : ∀ b, encAll enc l = .ok b → floor ≤ b.size)
    (h : extE v.type (framed 2 (encAll enc l)) = .ok a) : Tls.Spec.encodeExtension v = .ok a := by
  obtain ⟨d, h2⟩ := extE_ok h
  rw [h2] at h
  refine extension_fwd ht ?_ h
  obtain ⟨b, hb, hlt, _, _⟩ := framed_ok (by omega) (by omega) h2
  obtain ⟨r, hr, hrb⟩ := encAll_fwd l hg hb
  rw [hd]
  refine bind_ok_fwd hr ?_
  unfold Tls.Spec.Encoder.vectorOf
  rw [hrb]
  rw [hb] at h2
  exact vector_fwd h2 (by decide) (by omega) (by omega) (hf b hb) (by omega)

theorem block_fwd {f : messages.ClientHelloFields} {b : ByteArray} (hf : Floors f)
    (h : blockE f = .ok b) : encAll Tls.Spec.encodeExtension (extensionsOf f) = .ok b := by
  unfold blockE at h
  obtain ⟨e1, x, p1, h, q1, _⟩ := cat_ok h
  obtain ⟨c1, x, r1, h, q2, _⟩ := cat_ok h
  obtain ⟨c2, x, r2, h, q3, _⟩ := cat_ok h
  obtain ⟨c3, x, r3, h, q4, _⟩ := cat_ok h
  obtain ⟨c4, x, r4, h, q5, _⟩ := cat_ok h
  obtain ⟨e6, x, p6, h, q6, _⟩ := cat_ok h
  obtain ⟨e7, x, p7, h, q7, _⟩ := cat_ok h
  obtain ⟨e8, x, p8, h, q8, _⟩ := cat_ok h
  obtain ⟨e9, x, p9, h, q9, _⟩ := cat_ok h
  obtain ⟨e10, x, p10, h, q10, _⟩ := cat_ok h
  have h := ok_inj h
  have r1 := ok_inj r1
  have r2 := ok_inj r2
  have r3 := ok_inj r3
  have r4 := ok_inj r4
  subst h q10 q9 q8 q7 q6 q5 q4 q3 q2 q1 r1 r2 r3 r4
  have t1 : encAll Tls.Spec.encodeExtension (match f.server_name with
      | none => []
      | some s => [.serverNameList [⟨0, bs s.val⟩]]) = .ok e1 := by
    unfold nameE at p1
    cases hs : f.server_name with
    | none => rw [hs] at p1; exact p1
    | some s => rw [hs] at p1; exact encAll_single (name_fwd (hf.serverName s hs) p1)
  have tv : Tls.Spec.encodeExtension (.supportedVersionsClient [0x0304]) = .ok
      (Tls.Spec.u16 43 ++ Tls.Spec.u16 3 ++ Tls.Spec.u8 2 ++ Tls.Spec.u16 0x0304) := by
    decide +kernel
  have t6 : Tls.Spec.encodeExtension (.supportedGroups (f.groups.val.map (·.val))) = .ok e6 :=
    codes_ext_fwd (show (10 : Nat) < 2 ^ 16 by decide) rfl (by decide) (by decide) hf.groups p6
  have t8 : Tls.Spec.encodeExtension (.signatureAlgorithms (f.signature_schemes.val.map (·.val)))
      = .ok e8 := codes_ext_fwd (show (13 : Nat) < 2 ^ 16 by decide) rfl (by decide) (by decide) hf.schemes p8
  have t7 : Tls.Spec.encodeExtension (.keyShareClient (f.key_shares.val.map shareOf)) = .ok e7 :=
    list_ext_fwd (show (51 : Nat) < 2 ^ 16 by decide) rfl (fun x hx b hb => share_fwd (hf.shares x hx) hb)
      (fun _ _ => Nat.zero_le _) p7
  have t9 : encAll Tls.Spec.encodeExtension
      (if f.alpn.val = [] then [] else [.alpn (f.alpn.val.map fun s => bs s.val)]) = .ok e9 := by
    unfold alpnPartE at p9
    by_cases hn : f.alpn.val = []
    · rw [ite_of_pos hn] at p9 ⊢; exact p9
    · rw [ite_of_neg hn] at p9 ⊢
      refine encAll_single (list_ext_fwd (enc := fun s : Slice Std.U8 => framed 1 (.ok (bs s.val)))
        (show (16 : Nat) < 2 ^ 16 by decide) rfl (fun x hx b hb => vector_fwd hb (by decide) (by omega) (by omega)
          (by simpa using hf.alpn x hx) (by omega)) ?_ p9)
      intro b hb
      cases hl : f.alpn.val with
      | nil => exact absurd hl hn
      | cons x xs =>
        rw [hl] at hb
        obtain ⟨c, d, hc, _, rfl⟩ := encAll_cons_inv hb
        obtain ⟨y, hy, _, _, hz⟩ := framed_ok (by omega) (by omega) hc
        have h1 := hf.alpn x (by rw [hl]; simp)
        rw [← ok_inj hy] at hz
        have hz : c.size = 1 + x.val.length := by simpa using hz
        rw [ByteArray.size_append]; omega
  have t10 : encAll Tls.Spec.encodeExtension (match f.cookie with
      | none => []
      | some c => [.cookie (bs c.val)]) = .ok e10 := by
    unfold cookiePartE at p10
    cases hs : f.cookie with
    | none => rw [hs] at p10; exact p10
    | some c =>
      rw [hs] at p10
      have p10 : extE 44 (framed 2 (.ok (bs c.val))) = .ok e10 := p10
      obtain ⟨d, h2⟩ := extE_ok p10
      rw [h2] at p10
      exact encAll_single (extension_fwd (show (44 : Nat) < 2 ^ 16 by decide) (vector_fwd h2 (by decide) (by omega) (by omega)
        (by simpa using hf.cookie c hs) (by omega)) p10)
  unfold extensionsOf
  have m : encAll Tls.Spec.encodeExtension [.supportedVersionsClient [0x0304],
      .supportedGroups (f.groups.val.map (·.val)), .keyShareClient (f.key_shares.val.map shareOf),
      .signatureAlgorithms (f.signature_schemes.val.map (·.val))] = .ok
      ((Tls.Spec.u16 43 ++ Tls.Spec.u16 3 ++ Tls.Spec.u8 2 ++ Tls.Spec.u16 0x0304) ++
        (e6 ++ (e7 ++ (e8 ++ ByteArray.empty)))) := by
    simp only [encAll, tv, t6, t7, t8]
  have t := encAll_append_fwd (encAll_append_fwd (encAll_append_fwd t1 m) t9) t10
  simp only [ByteArray.append_assoc, ByteArray.append_empty] at t ⊢
  exact t

/-- A ClientHello that the client can write, the specification encodes. -/
theorem hello_fwd {f : messages.ClientHelloFields} {e : ByteArray} (hf : Floors f)
    (h : helloE f = .ok e) : Tls.Spec.encodeClientHello (helloOf f) = .ok e := by
  unfold helloE at h
  obtain ⟨t, x, ht, h0, rfl, _⟩ := cat_ok h
  obtain ⟨body, hb, hlt, rfl, _⟩ := framed_ok (by omega) (by omega) h0
  obtain ⟨v, y, hv, h1, q1, _⟩ := cat_ok hb
  obtain ⟨r, y, hr, h1, q2, _⟩ := cat_ok h1
  obtain ⟨s, y, hs, h1, q3, _⟩ := cat_ok h1
  obtain ⟨c, y, hc, h1, q4, _⟩ := cat_ok h1
  obtain ⟨m, z, hm, hx, q5, _⟩ := cat_ok h1
  obtain ⟨b, hbk, _, _, _⟩ := framed_ok (by omega) (by omega) hx
  have hblock := block_fwd hf hbk
  rw [hbk] at hx
  have h8 : 8 ≤ b.size := by
    unfold blockE at hbk
    obtain ⟨_, _, _, g, _, z1⟩ := cat_ok hbk
    obtain ⟨_, _, g1, g, _, z2⟩ := cat_ok g
    obtain ⟨_, _, g2, g, _, z3⟩ := cat_ok g
    obtain ⟨_, _, g3, g, _, z4⟩ := cat_ok g
    obtain ⟨_, _, g4, g, _, z5⟩ := cat_ok g
    obtain ⟨_, _, g5, g, _, z6⟩ := cat_ok g
    unfold codesE extE at g5
    obtain ⟨_, _, g6, g, _, z7⟩ := cat_ok g5
    have l1 := congrArg ByteArray.size (ok_inj g1)
    have l2 := congrArg ByteArray.size (ok_inj g2)
    have l3 := congrArg ByteArray.size (ok_inj g3)
    have l4 := congrArg ByteArray.size (ok_inj g4)
    have l6 := congrArg ByteArray.size (ok_inj g6)
    rw [u16_size] at l1 l2 l4 l6
    rw [u8_size] at l3
    omega
  obtain ⟨rs, hrs, hrb⟩ := encAll_fwd (g := fun x => x) (spec := Tls.Spec.encodeExtension) _
    (fun _ _ _ h => h) hblock
  rw [List.map_id'] at hrs
  have hbody : Tls.Spec.encodeClientHelloBody (helloOf f) = .ok body := by
    unfold Tls.Spec.encodeClientHelloBody
    simp only [show (helloOf f).random.size = 32 from by simp [helloOf], ne_eq, not_true_eq_false,
      ite_false]
    refine bind_ok_fwd (uint_fwd (by omega)) (bind_ok_fwd (vector_fwd hs (by decide) (by omega)
      (by omega) (by omega) (by simp [helloOf])) (bind_ok_fwd (codes_fwd hc (by decide) (by omega) hf.suites)
      (bind_ok_fwd (vector_fwd hm (by decide) (by omega) (by omega)
        (show 1 ≤ (Tls.Spec.u8 0).size by rw [u8_size])
        (fun _ => show (Tls.Spec.u8 0).size ≤ 255 by rw [u8_size]; omega)) (bind_ok_fwd (a := z) ?_ ?_))))
    · unfold Tls.Spec.encodeExtensions
      refine bind_ok_fwd hrs ?_
      unfold Tls.Spec.Encoder.vectorOf
      rw [hrb]
      exact vector_fwd hx (by decide) (by omega) (by omega) h8 (by omega)
    · rw [q1, q2, q3, q4, q5, ← ok_inj hv, ← ok_inj hr]
      simp only [ByteArray.append_assoc]; rfl
  unfold Tls.Spec.encodeClientHello
  refine bind_ok_fwd hbody ?_
  unfold Tls.Spec.encodeHandshake
  refine bind_ok_fwd (uint_fwd (by decide)) (bind_ok_fwd (uint_fwd hlt) ?_)
  rw [← ok_inj ht, ← ByteArray.append_assoc]; rfl

end TlsClient.EncodeP
