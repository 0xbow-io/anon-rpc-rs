/-
# The client's CGO circuit

The client's `ClientCrypt` against proposal 359 over a whole circuit, through the mixed stack's
loops (`Proofs/Tor1Mixed.lean`) with `cgoIface P` as its CGO layer:

- `client_encrypt_cgo`: on a circuit of CGO hops only, `encrypt` to hop `d` is `ENC_OP` of the
  forward states, and the SENDME tag it records is the destination's tag from `ENC_OP_DEST`.
- `client_decrypt_cgo`: `decrypt` is `DEC_OP` of the backward states, with the recognizing hop,
  the tag the cell arrived with and the body.
- `client_encrypt_mixed`, `client_decrypt_mixed`: a circuit that mixes tor1 and CGO hops is the
  mixed stack's `wrapM` and `peelM` with `ops`, proposal 359's operations on each CGO hop.

`wrapM_cgo` and `peelM_cgo` are the spec-level steps: on CGO hops only, `wrapM ops` is `ENC_OP`
and `peelM ops` is `DEC_OP`.
-/
import AnonRpcTor.Proofs.CgoLayer
import AnonRpcTor.Proofs.Tor1Mixed

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Cgo

open Aead.Spec AnonRpcTor.Spec.Cgo AesGcm.GhashHash AnonRpcTor.Proofs

/-- Octets as numbers, as the stack carries them, as a byte string. -/
def bytesOfNats (b : List Nat) : ByteArray := ⟨(b.map UInt8.ofNat).toArray⟩

/-- A byte string's octets as numbers. -/
def natsOfBytes (b : ByteArray) : List Nat := b.data.toList.map UInt8.toNat

/-- A cell body, as the stack carries it, as the specification's tag and rest. -/
def cellOfNats (b : List Nat) : Cell := (take (bytesOfNats b) 0 16, (bytesOfNats b).extract 16 509)

/-- A cell as the stack carries it: the tag's octets, then the rest's. -/
def natsOfCell (c : Cell) : List Nat := natsOfBytes (toBytes c.1 ++ c.2)

/-- A block's octets as numbers. -/
def natsOfBlock (t : Block) : List Nat := t.toList.map UInt8.toNat

theorem ofNat_val (x : Std.U8) : UInt8.ofNat x.val = toU8 x := by
  apply UInt8.toNat_inj.mp
  have h := x.hBounds
  simp [toU8, UInt8.toNat_ofNat]

theorem bytesOfNats_nats (l : List Std.U8) : bytesOfNats (nats l) = bytesOf l := by
  simp only [bytesOfNats, nats, bytesOf, u8s, List.map_map]
  congr 2
  apply List.map_congr_left
  intro x _
  exact ofNat_val x

theorem natsOfBytes_bytesOf (l : List Std.U8) : natsOfBytes (bytesOf l) = nats l := by
  simp only [natsOfBytes, bytesOf, u8s, List.map_map, nats]
  apply List.map_congr_left
  intro x _
  rfl

theorem cellOfNats_nats (b : Std.Array Std.U8 509#usize) : cellOfNats (nats b.val) = cellOf b := by
  simp only [cellOfNats, cellOf, bytesOfNats_nats]

theorem take_extract_gen (B : ByteArray) (n : Nat) (h : B.size = n) (h16 : 16 ≤ n) :
    toBytes (take B 0 16) ++ B.extract 16 n = B := by
  have hs : B.data.size = n := h
  apply ByteArray.ext
  apply Array.ext
  · simp only [ByteArray.data_append, Array.size_append, toBytes, Vector.size_toArray,
      ByteArray.data_extract, Array.size_extract]
    omega
  · intro i h1 h2
    simp only [ByteArray.data_append, toBytes]
    by_cases hi : i < 16
    · rw [Array.getElem_append_left (by simpa using hi)]
      simp only [take, Vector.toArray_ofFn, Array.getElem_ofFn, Nat.zero_add, ByteArray.get!]
      exact getElem!_pos B.data i h2
    · rw [Array.getElem_append_right (by simp; omega)]
      simp only [ByteArray.data_extract, Array.getElem_extract, Vector.size_toArray]
      congr 1; omega

theorem take_extract (B : ByteArray) (h : B.size = 509) : toBytes (take B 0 16) ++ B.extract 16 509 = B :=
  take_extract_gen B 509 h (by omega)

theorem natsOfCell_cellOf (b : Std.Array Std.U8 509#usize) : natsOfCell (cellOf b) = nats b.val := by
  simp only [natsOfCell, cellOf]
  rw [take_extract _ (by simp [bytesOf_size'])]
  exact natsOfBytes_bytesOf b.val

theorem nats_of_cellOf {b : Std.Array Std.U8 509#usize} {C : Cell} (h : cellOf b = C) :
    nats b.val = natsOfCell C := by
  rw [← natsOfCell_cellOf, h]

theorem nats_blk (a : Std.Array Std.U8 16#usize) : nats a.val = natsOfBlock (blk a) := by
  simp [natsOfBlock, blk, nats, List.map_map, toU8]

theorem toU8_ofNat (ad : Std.U8) : toU8 ad = UInt8.ofNat ad.val := (ofNat_val ad).symm

theorem xorBytes_size (a k : ByteArray) : (xorBytes a k).size = a.size := by
  simp only [xorBytes, ByteArray.size, Array.size_ofFn]

theorem decUiv_size (k : UivKey) (H : ByteArray) (c : Cell) : (decUiv k H c).2.size = c.2.size := by
  show (xorBytes c.2 _).size = _
  exact xorBytes_size _ _

theorem bytesOfNats_natsOfBytes (X : ByteArray) : bytesOfNats (natsOfBytes X) = X := by
  apply ByteArray.ext
  simp [bytesOfNats, natsOfBytes, List.map_map, Function.comp_def]

theorem natsOfCell_length (c : Cell) (h : c.2.size = 493) : (natsOfCell c).length = 509 := by
  have : c.2.data.size = 493 := h
  simp only [natsOfCell, natsOfBytes, List.length_map, Array.length_toList, ByteArray.data_append,
    Array.size_append, toBytes, Vector.size_toArray, this]

theorem cellOfNats_size (b : List Nat) (h : b.length = 509) : (cellOfNats b).2.size = 493 := by
  simp [cellOfNats, bytesOfNats, ByteArray.size, h]

theorem cellOfNats_natsOfCell (c : Cell) (h : c.2.size = 493) : cellOfNats (natsOfCell c) = c := by
  simp only [cellOfNats, natsOfCell, bytesOfNats_natsOfBytes]
  obtain ⟨t, X⟩ := c
  congr 1
  · apply Vector.ext
    intro j hj
    simp only [take, Vector.getElem_ofFn, Nat.zero_add]
    rw [AnonRpcTor.Cgo.get!_append, if_pos (by simp [toBytes_size]; omega), toBytes_get! t j hj]
  · apply ByteArray.ext
    apply Array.ext
    · simp only [ByteArray.data_extract, Array.size_extract, ByteArray.data_append,
        Array.size_append, toBytes, Vector.size_toArray]
      have : X.data.size = 493 := h
      omega
    · intro i h1 h2
      simp only [ByteArray.data_extract, Array.getElem_extract, ByteArray.data_append]
      rw [Array.getElem_append_right (by simp [toBytes])]
      congr 1; simp [toBytes]

theorem encOp_zero (h : Hop) (hs : List Hop) (a : UInt8) (M : ByteArray) :
    encOp (h :: hs) 0 a M = ((encOpDest h a M).1 :: hs, (encOpDest h a M).2) := rfl

theorem encOp_succ (h : Hop) (hs : List Hop) (k : Nat) (a : UInt8) (M : ByteArray)
    (hk : k < hs.length) :
    encOp (h :: hs) (k + 1) a M =
      ((encOpMid h a (encOp hs k a M).2).1 :: (encOp hs k a M).1,
        (encOpMid h a (encOp hs k a M).2).2) := by
  have e : hs[k]? = some hs[k] := List.getElem?_eq_getElem hk
  unfold encOp
  rw [List.getElem?_cons_succ, e]
  rfl

theorem encOpDest_snd (h : Hop) (a : UInt8) (M : ByteArray) :
    (encOpDest h a M).2 = decUiv h.k (tweak h.t' a) (h.n, M) := rfl

theorem encOpMid_snd (h : Hop) (a : UInt8) (c : Cell) :
    (encOpMid h a c).2 = decUiv h.k (tweak h.t' a) c := rfl

theorem encOp_size (hs : List Hop) (k : Nat) (a : UInt8) (M : ByteArray) (hk : k < hs.length) :
    (encOp hs k a M).2.2.size = M.size := by
  induction hs generalizing k with
  | nil => simp at hk
  | cons h hs ih =>
    cases k with
    | zero => rw [encOp_zero, encOpDest_snd, decUiv_size]
    | succ k =>
      have hk' : k < hs.length := by simp at hk; omega
      rw [encOp_succ h hs k a M hk', encOpMid_snd, decUiv_size, ih k hk']

open AnonRpcTor.Spec.Tor1 (CgoOps MLayer MTag wrapM peelM maskOf)
open AnonRpcTor.Proofs.Tor1Stack (CgoIface Tor1Iface VRel tagOf)

/-- A CGO hop's client operations from proposal 359 on the stack's octets: `ENC_OP_DEST` with
the hop's tag, `ENC_OP_MID`, and `DEC_OP_INNER` with the tag of a recognized cell. A hop's state
is its forward and backward states. -/
def ops : CgoOps (Spec.Cgo.Hop × Spec.Cgo.Hop) where
  orig σ ad b :=
    (natsOfBlock (encOpDest σ.1 (UInt8.ofNat ad) (cellOfNats b).2).2.1,
      natsOfCell (encOpDest σ.1 (UInt8.ofNat ad) (cellOfNats b).2).2,
      ((encOpDest σ.1 (UInt8.ofNat ad) (cellOfNats b).2).1, σ.2))
  mid σ ad b :=
    (natsOfCell (encOpMid σ.1 (UInt8.ofNat ad) (cellOfNats b)).2,
      ((encOpMid σ.1 (UInt8.ofNat ad) (cellOfNats b)).1, σ.2))
  dec σ ad b :=
    ((match (decOpHop σ.2 (UInt8.ofNat ad) (cellOfNats b)).2 with
        | .mine t _ => some (natsOfBlock t)
        | .passed _ => none),
      natsOfCell (decUiv σ.2.k (tweak σ.2.t' (UInt8.ofNat ad)) (cellOfNats b)),
      (σ.1, (decOpHop σ.2 (UInt8.ofNat ad) (cellOfNats b)).1))

/-- The client's CGO layer as the mixed stack takes it: `LayerOk` and `ops`. -/
def cgoIface (P : Prims) : CgoIface (Spec.Cgo.Hop × Spec.Cgo.Hop) where
  R := LayerOk P
  ops := ops
  orig l s ad body h := by
    apply WP.spec_mono (originate_held_spec P l s h ad body)
    rintro r ⟨h1, h2, h3⟩
    dsimp only [ops]
    rw [cellOfNats_nats, ← toU8_ofNat]
    exact ⟨by rw [nats_blk, h2], nats_of_cellOf h1, h3⟩
  mid l s ad body h := by
    apply WP.spec_mono (encrypt_outbound_held_spec P l s h ad body)
    rintro r ⟨h1, h2⟩
    dsimp only [ops]
    rw [cellOfNats_nats, ← toU8_ofNat]
    exact ⟨nats_of_cellOf h1, h2⟩
  dec l s ad body h := by
    apply WP.spec_mono (decrypt_inbound_held_spec P l s h ad body)
    rintro r ⟨h1, h2, h3⟩
    dsimp only [ops]
    rw [cellOfNats_nats, ← toU8_ofNat]
    refine ⟨nats_of_cellOf h1, ?_, h2⟩
    have e : r.1.map (fun t => nats t.val) = (r.1.map blk).map natsOfBlock := by
      cases r.1 <;> simp [nats_blk]
    rw [e, h3]
    cases (decOpHop s.2 (toU8 ad) (cellOf body)).2 <;> rfl

theorem zip_fst_snd {α β : Type} (l : List (α × β)) : (l.map Prod.fst).zip (l.map Prod.snd) = l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]

/-- An all-CGO circuit's origination, as the mixed stack computes it, is proposal 359's
`ENC_OP` to hop `d` of the forward states, with the destination's tag. -/
theorem wrapM_cgo (σs : List (Spec.Cgo.Hop × Spec.Cgo.Hop)) (d ad : Nat) (b : List Nat)
    (hb : b.length = 509) (hd : d < σs.length) :
    wrapM ops ad (σs.map .cgo) d b = some
      (.cgo (natsOfBlock (encOpDest σs[d].1 (UInt8.ofNat ad) (cellOfNats b).2).2.1),
        natsOfCell (encOp (σs.map Prod.fst) d (UInt8.ofNat ad) (cellOfNats b).2).2,
        ((encOp (σs.map Prod.fst) d (UInt8.ofNat ad) (cellOfNats b).2).1.zip
          (σs.map Prod.snd)).map .cgo) := by
  induction σs generalizing d with
  | nil => simp at hd
  | cons σ rest ih =>
    cases d with
    | zero =>
      simp only [List.map_cons, wrapM, MLayer.origStep, ops, List.getElem_cons_zero, encOp_zero,
        List.zip_cons_cons, zip_fst_snd]
    | succ k =>
      have hk : k < rest.length := by simp at hd; omega
      have hk' : k < (rest.map Prod.fst).length := by simp; omega
      simp only [List.map_cons, wrapM, ih k hk, MLayer.midStep, List.getElem_cons_succ,
        encOp_succ _ _ k _ _ hk', List.zip_cons_cons, List.map_cons]
      have hc := cellOfNats_natsOfCell (encOp (rest.map Prod.fst) k (UInt8.ofNat ad) (cellOfNats b).2).2
        (by rw [encOp_size _ _ _ _ hk']; exact cellOfNats_size b hb)
      simp only [ops, hc]

theorem go_shift (ad : UInt8) (hs : List Hop) (i : Nat) (done : List Hop) (c : Cell) :
    decOp.go ad i done hs c = (done.reverse ++ (decOp.go ad 0 [] hs c).1,
      (decOp.go ad 0 [] hs c).2.map (fun p => (p.1 + i, p.2))) := by
  induction hs generalizing i done c with
  | nil => simp [decOp.go]
  | cons h hs ih =>
    simp only [decOp.go]
    rcases hd : decOpHop h ad c with ⟨h', s⟩
    cases s with
    | mine t body => simp
    | passed c' =>
      simp only
      rw [ih (i + 1) (h' :: done) c', ih 1 [h'] c']
      cases (decOp.go ad 0 [] hs c').2 <;> simp <;> omega

theorem decOpHop_cases (h : Hop) (a : UInt8) (c : Cell) :
    ((decUiv h.k (tweak h.t' a) c).1 = h.n ∧ decOpHop h a c =
      (⟨(updateUiv h.k c.1).1, (updateUiv h.k c.1).2, c.1⟩, .mine c.1 (decUiv h.k (tweak h.t' a) c).2)) ∨
    ((decUiv h.k (tweak h.t' a) c).1 ≠ h.n ∧ decOpHop h a c =
      ({ h with t' := c.1 }, .passed (decUiv h.k (tweak h.t' a) c))) := by
  by_cases e : (decUiv h.k (tweak h.t' a) c).1 = h.n
  · left; exact ⟨e, by simp only [decOpHop, e, if_true]⟩
  · right; exact ⟨e, by simp only [decOpHop, e, if_false]⟩

/-- An all-CGO circuit's reception, as the mixed stack computes it, is proposal 359's `DEC_OP`
of the backward states: the hop that recognizes the cell with the tag it arrived with, the
recognized body, and the new states. -/
theorem peelM_cgo (σs : List (Spec.Cgo.Hop × Spec.Cgo.Hop)) (ad : Nat) (b : List Nat)
    (hb : b.length = 509) :
    (peelM ops ad (σs.map .cgo) b).1 =
        (decOp (σs.map Prod.snd) (UInt8.ofNat ad) (cellOfNats b)).2.map
          (fun p => (p.1, MTag.cgo (natsOfBlock p.2.1))) ∧
      (peelM ops ad (σs.map .cgo) b).2.2 =
        ((σs.map Prod.fst).zip (decOp (σs.map Prod.snd) (UInt8.ofNat ad) (cellOfNats b)).1).map .cgo ∧
      ∀ i t body, (decOp (σs.map Prod.snd) (UInt8.ofNat ad) (cellOfNats b)).2 = some (i, t, body) →
        (cellOfNats (peelM ops ad (σs.map .cgo) b).2.1).2 = body := by
  induction σs generalizing b with
  | nil => simp [peelM, decOp, decOp.go]
  | cons σ rest ih =>
    have hsz := cellOfNats_size b hb
    have d2 : (ops.dec σ ad b).2.1 =
        natsOfCell (decUiv σ.2.k (tweak σ.2.t' (UInt8.ofNat ad)) (cellOfNats b)) := rfl
    have d3 : (ops.dec σ ad b).2.2 = (σ.1, (decOpHop σ.2 (UInt8.ofNat ad) (cellOfNats b)).1) := rfl
    rcases decOpHop_cases σ.2 (UInt8.ofNat ad) (cellOfNats b) with ⟨e, hd⟩ | ⟨e, hd⟩
    · have d1 : (ops.dec σ ad b).1 = some (natsOfBlock (cellOfNats b).1) := by
        show (match (decOpHop σ.2 (UInt8.ofNat ad) (cellOfNats b)).2 with
          | .mine t _ => some (natsOfBlock t) | .passed _ => none) = _
        rw [hd]
      simp only [List.map_cons, peelM, MLayer.decStep, d1, d2, d3, Option.map_some, decOp,
        decOp.go, hd, List.reverse_nil, List.nil_append, List.zip_cons_cons, zip_fst_snd]
      refine ⟨trivial, trivial, ?_⟩
      rintro i t body ⟨⟩
      rw [cellOfNats_natsOfCell _ (by rw [decUiv_size]; exact hsz)]
    · have d1 : (ops.dec σ ad b).1 = none := by
        show (match (decOpHop σ.2 (UInt8.ofNat ad) (cellOfNats b)).2 with
          | .mine t _ => some (natsOfBlock t) | .passed _ => none) = _
        rw [hd]
      have hb1 : (natsOfCell (decUiv σ.2.k (tweak σ.2.t' (UInt8.ofNat ad)) (cellOfNats b))).length = 509 :=
        natsOfCell_length _ (by rw [decUiv_size]; exact hsz)
      have hc := cellOfNats_natsOfCell (decUiv σ.2.k (tweak σ.2.t' (UInt8.ofNat ad)) (cellOfNats b))
        (by rw [decUiv_size]; exact hsz)
      obtain ⟨ih1, ih2, ih3⟩ := ih _ hb1
      rw [hc] at ih1 ih2 ih3
      simp only [decOp] at ih1 ih2 ih3
      simp only [List.map_cons, peelM, MLayer.decStep, d1, d2, d3, Option.map_none, decOp,
        decOp.go, hd]
      rw [go_shift]
      refine ⟨?_, ?_, ?_⟩
      · rw [ih1]; cases (decOp.go (UInt8.ofNat ad) 0 [] (rest.map Prod.snd)
          (decUiv σ.2.k (tweak σ.2.t' (UInt8.ofNat ad)) (cellOfNats b))).2 <;> simp
      · rw [ih2]; simp
      · intro i t body h
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨⟨j, t', body'⟩, hj, he⟩ := h
        simp only [Prod.mk.injEq] at he
        obtain ⟨-, rfl, rfl⟩ := he
        exact ih3 j t' body' hj


theorem cgoIface_ops (P : Prims) : (cgoIface P).ops = ops := rfl

theorem nats_length (b : Std.Array Std.U8 509#usize) : (nats b.val).length = 509 := by
  simp [nats]

theorem cellOf_size (b : Std.Array Std.U8 509#usize) : (cellOf b).2.size = 493 := by
  rw [← cellOfNats_nats]; exact cellOfNats_size _ (nats_length b)

/-- The client's `encrypt` to hop `hop` of a circuit whose hops are all CGO hops, with forward
and backward states `σs`, is proposal 359's `ENC_OP` of the forward states: the cell is
`ENC_OP`'s, the SENDME tag the client records is the tag `ENC_OP_DEST` leaves at the destination,
and the client then holds `ENC_OP`'s forward states. -/
theorem client_encrypt_cgo (P : Prims) (I : Tor1Iface) (c : crypt.ClientCrypt) (hop : Std.Usize)
    (ad : Std.U8) (body : Std.Array Std.U8 509#usize) (σs : List (Spec.Cgo.Hop × Spec.Cgo.Hop))
    (hR : VRel I (cgoIface P) c.tor1 c.cgo (σs.map .cgo))
    (hm : c.cgo_hops.val = maskOf (σs.map MLayer.cgo)) (h8 : σs.length ≤ 8)
    (hv : c.virtual_hop = none) (hd : hop.val < σs.length) :
    ∃ g c' body', crypt.ClientCrypt.encrypt c hop ad body = ok (.Ok g, c', body') ∧
      tagOf g = .cgo (natsOfBlock (encOpDest σs[hop.val].1 (toU8 ad) (cellOf body).2).2.1) ∧
      cellOf body' = (encOp (σs.map Prod.fst) hop.val (toU8 ad) (cellOf body).2).2 ∧
      c'.cgo_hops = c.cgo_hops ∧ c'.virtual_hop = c.virtual_hop ∧
      VRel I (cgoIface P) c'.tor1 c'.cgo
        (((encOp (σs.map Prod.fst) hop.val (toU8 ad) (cellOf body).2).1.zip
          (σs.map Prod.snd)).map .cgo) := by
  obtain ⟨r, c', body', he, hrest⟩ := Tor1Stack.encrypt_spec I (cgoIface P) c hop ad body _ hR hm
    (by simpa using h8) hv
  have hw : wrapM (cgoIface P).ops ad.val (σs.map .cgo) hop.val (nats body.val) = _ :=
    wrapM_cgo σs hop.val ad.val (nats body.val) (nats_length body) hd
  rw [hw] at hrest
  obtain ⟨⟨g, rfl, hg⟩, hb', h1, h2, h3⟩ := hrest
  rw [cellOfNats_nats, ← toU8_ofNat] at hg hb' h3
  refine ⟨g, c', body', he, hg, ?_, h1, h2, h3⟩
  rw [← cellOfNats_nats, hb', cellOfNats_natsOfCell _
    (by rw [encOp_size _ _ _ _ (by simpa using hd)]; exact cellOf_size body)]

/-- The client's `decrypt` of an inbound cell on a circuit whose hops are all CGO hops is proposal
359's `DEC_OP` of the backward states: when a hop recognizes the cell, the client reports that
hop, the SENDME tag is the tag the cell arrived with at it, and the body is `DEC_OP`'s; the client
then holds `DEC_OP`'s backward states. -/
theorem client_decrypt_cgo (P : Prims) (I : Tor1Iface) (c : crypt.ClientCrypt) (ad : Std.U8)
    (body : Std.Array Std.U8 509#usize) (σs : List (Spec.Cgo.Hop × Spec.Cgo.Hop))
    (hR : VRel I (cgoIface P) c.tor1 c.cgo (σs.map .cgo))
    (hm : c.cgo_hops.val = maskOf (σs.map MLayer.cgo)) (h8 : σs.length ≤ 8)
    (hv : c.virtual_hop = none) :
    ∃ r c' body', crypt.ClientCrypt.decrypt c ad body = ok (r, c', body') ∧
      (match (decOp (σs.map Prod.snd) (toU8 ad) (cellOf body)).2 with
        | none => r = none
        | some (i, t, M) => ∃ h g, r = some (h, g) ∧ h.val = i ∧
            tagOf g = .cgo (natsOfBlock t) ∧ (cellOf body').2 = M) ∧
      c'.cgo_hops = c.cgo_hops ∧ c'.virtual_hop = c.virtual_hop ∧
      VRel I (cgoIface P) c'.tor1 c'.cgo
        (((σs.map Prod.fst).zip (decOp (σs.map Prod.snd) (toU8 ad) (cellOf body)).1).map .cgo) := by
  obtain ⟨r, c', body', he, hb', hr, h1, h2, h3⟩ := Tor1Stack.decrypt_spec I (cgoIface P) c ad body _
    hR hm (by simpa using h8) hv
  obtain ⟨p1, p2, p3⟩ := peelM_cgo σs ad.val (nats body.val) (nats_length body)
  have q1 : (peelM (cgoIface P).ops ad.val (σs.map .cgo) (nats body.val)).1 = _ := p1
  have q2 : (peelM (cgoIface P).ops ad.val (σs.map .cgo) (nats body.val)).2.2 = _ := p2
  have q3 : (peelM (cgoIface P).ops ad.val (σs.map .cgo) (nats body.val)).2.1 =
    (peelM ops ad.val (σs.map .cgo) (nats body.val)).2.1 := rfl
  rw [cellOfNats_nats, ← toU8_ofNat] at q1 q2 p3
  rw [q2] at h3
  rw [q3] at hb'
  refine ⟨r, c', body', he, ?_, h1, h2, h3⟩
  rw [q1] at hr
  revert hr p3
  cases (decOp (σs.map Prod.snd) (toU8 ad) (cellOf body)).2 with
  | none => simp
  | some x =>
    obtain ⟨i, t, M⟩ := x
    intro hr p3
    obtain ⟨h, g, e1, e2, e3⟩ := hr
    refine ⟨h, g, e1, e2, e3, ?_⟩
    rw [← cellOfNats_nats, hb']
    exact p3 i t M rfl

/-- The client's `encrypt` on a circuit that mixes tor1 and CGO hops, with the CGO hops as
proposal 359 states them: the mixed stack's `wrapM`. -/
theorem client_encrypt_mixed (P : Prims) (I : Tor1Iface) (c : crypt.ClientCrypt) (hop : Std.Usize)
    (ad : Std.U8) (body : Std.Array Std.U8 509#usize)
    (hops : List (MLayer (Spec.Cgo.Hop × Spec.Cgo.Hop)))
    (hR : VRel I (cgoIface P) c.tor1 c.cgo hops) (hm : c.cgo_hops.val = maskOf hops)
    (h8 : hops.length ≤ 8) (hv : c.virtual_hop = none) :
    ∃ r c' body', crypt.ClientCrypt.encrypt c hop ad body = ok (r, c', body') ∧
      match wrapM ops ad.val hops hop.val (nats body.val) with
      | none => r = .Err .NoSuchHop ∧ c' = c ∧ body' = body
      | some (t, out, hops') =>
        (∃ g, r = .Ok g ∧ tagOf g = t) ∧ nats body'.val = out ∧
          c'.cgo_hops = c.cgo_hops ∧ c'.virtual_hop = c.virtual_hop ∧
          VRel I (cgoIface P) c'.tor1 c'.cgo hops' := by
  have h := Tor1Stack.encrypt_spec I (cgoIface P) c hop ad body hops hR hm h8 hv
  rw [cgoIface_ops] at h
  obtain ⟨r, c', body', he, hrest⟩ := h
  refine ⟨r, c', body', he, ?_⟩
  revert hrest
  rcases wrapM ops ad.val hops hop.val (nats body.val) with _ | ⟨t, out, hops'⟩ <;> exact id

/-- The client's `decrypt` on a circuit that mixes tor1 and CGO hops: the mixed stack's
`peelM`. -/
theorem client_decrypt_mixed (P : Prims) (I : Tor1Iface) (c : crypt.ClientCrypt) (ad : Std.U8)
    (body : Std.Array Std.U8 509#usize) (hops : List (MLayer (Spec.Cgo.Hop × Spec.Cgo.Hop)))
    (hR : VRel I (cgoIface P) c.tor1 c.cgo hops) (hm : c.cgo_hops.val = maskOf hops)
    (h8 : hops.length ≤ 8) (hv : c.virtual_hop = none) :
    ∃ r c' body', crypt.ClientCrypt.decrypt c ad body = ok (r, c', body') ∧
      nats body'.val = (peelM ops ad.val hops (nats body.val)).2.1 ∧
      (match (peelM ops ad.val hops (nats body.val)).1 with
        | none => r = none
        | some (i, t) => ∃ h g, r = some (h, g) ∧ h.val = i ∧ tagOf g = t) ∧
      c'.cgo_hops = c.cgo_hops ∧ c'.virtual_hop = c.virtual_hop ∧
      VRel I (cgoIface P) c'.tor1 c'.cgo (peelM ops ad.val hops (nats body.val)).2.2 := by
  have h := Tor1Stack.decrypt_spec I (cgoIface P) c ad body hops hR hm h8 hv
  rw [cgoIface_ops] at h
  obtain ⟨r, c', body', he, h1, h2, h3⟩ := h
  refine ⟨r, c', body', he, h1, ?_, h3⟩
  revert h2
  rcases (peelM ops ad.val hops (nats body.val)).1 with _ | ⟨i, t⟩ <;> exact id

end AnonRpcTor.Cgo
