/-
The tor1 relay cell crypto, written from tor-spec over any stream cipher keystream and any hash
function:

- "Relay cells" (`relay-cells.md`): the header is `Relay command` (octet 0), `Recognized`
  (octets 1 and 2), `StreamID` (3 and 4), `Digest` (5 to 8), `Length` (9 and 10), then data and
  padding, `CELL_BODY_LEN` octets in all. A sender sets `Recognized` to zero, adds the body with
  a zero `Digest` field to the hop's running digest and writes the first four octets of the digest
  into the field ("Calculating the 'Digest' field", `#digest-field`). A receiver that decrypts a
  body whose `Recognized` is zero adds it to a copy of the running digest with the `Digest` field
  zeroed; the cell is recognized when the first four octets of that digest match the field, and
  only then does the running digest keep the body.
- "Routing relay cells" (`routing-relay-cells.md`): the origin of a cell for hop N encrypts with
  the stream cipher of hops N, N-1, …, 1 (`#routing-from-the-origin`), and a relay that originates
  a backward cell encrypts it with its own and each relay toward the client adds its layer
  (`#relaying-backward-at-onion-routers`): both are `wrap`. A relay on the forward path
  decrypts with its key and passes on a cell it does not recognize
  (`#relaying-forward-at-onion-routers`), and the client decrypts with hops 1, 2, … checking for
  recognition after each layer (`#routing-to-the-origin`): both are `peel`.
- "Setting circuit keys" (`setting-circuit-keys.md`, `#kdf-rfc5869`): the key material is
  `Df | Db | Kf | Kb | nonce`, `SHA1_LEN` octets for each digest seed and the nonce and `KEY_LEN`
  for each key. `Df` and `Db` seed the forward and backward running digests and `Kf` and `Kb` key
  the forward and backward stream ciphers ("Preliminaries", `preliminaries.md`: `#ciphers` names
  AES-128 in counter mode with an all-zero IV, `#hash` SHA-1).

The keystream and the hash are parameters: `Stream.key` is any octet sequence and
`Running.hash` any function, which tor1 instantiates with AES-128-CTR and SHA-1. `peel_wrap`
states the round trip: the hop a cell was wrapped for recognizes it with the sender's digest and
body, leaving every hop's state as the sender's, unless a hop before it matches by chance first.
-/

namespace AnonRpcTor.Spec.Tor1

/-- `SHA1_LEN`. -/
def sha1Len : Nat := 20

/-- `KEY_LEN`. -/
def keyLen : Nat := 16

/-- A running digest: the hash function and every octet added since its seed, seed included. -/
structure Running where
  hash : List Nat → List Nat
  msg : List Nat

namespace Running

/-- The running digest after `m` is added to it. -/
def add (r : Running) (m : List Nat) : Running := { r with msg := r.msg ++ m }

/-- The current digest. -/
def digest (r : Running) : List Nat := r.hash r.msg

/-- Every digest covers the four octets of the `Digest` field. -/
def Wide (r : Running) : Prop := ∀ m, 4 ≤ (r.hash m).length

end Running

/-- A stream cipher in one direction of one hop: the keystream octet at each position and the
number of octets used so far. -/
structure Stream where
  key : Nat → Nat
  pos : Nat

/-- The octets of `b` with the keystream added from position `p` on. -/
def xorFrom (key : Nat → Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | p, x :: l => (x ^^^ key p) :: xorFrom key (p + 1) l

/-- Encrypting and decrypting are the same: add the next keystream octets. -/
def Stream.apply (s : Stream) (b : List Nat) : List Nat × Stream :=
  (xorFrom s.key s.pos b, { s with pos := s.pos + b.length })

/-- One hop's state in one direction: `Kf` and `Df`, or `Kb` and `Db`. -/
structure Hop where
  stream : Stream
  running : Running

/-- `b` with `d` in place of the `Digest` field. -/
def withDigest (b d : List Nat) : List Nat := b.take 5 ++ d ++ b.drop 9

/-- `b` with a zero `Recognized` field. -/
def clearRecognized (b : List Nat) : List Nat := b.take 1 ++ [0, 0] ++ b.drop 3

/-- `b` with a zero `Digest` field. -/
def clearDigest (b : List Nat) : List Nat := withDigest b [0, 0, 0, 0]

/-- The `Recognized` field. -/
def recognizedField (b : List Nat) : List Nat := (b.drop 1).take 2

/-- The `Digest` field. -/
def digestField (b : List Nat) : List Nat := (b.drop 5).take 4

/-- Sending: the digest, the body to encrypt and the running digest after it. -/
def sealBody (r : Running) (b : List Nat) : List Nat × List Nat × Running :=
  let z := clearDigest (clearRecognized b)
  let r' := r.add z
  (r'.digest, withDigest z (r'.digest.take 4), r')

/-- Receiving a decrypted body: its digest when the hop recognizes it, and the running digest
after it. -/
def recognize (r : Running) (b : List Nat) : Option (List Nat) × Running :=
  if recognizedField b = [0, 0] then
    let r' := r.add (clearDigest b)
    if digestField b = r'.digest.take 4 then (some r'.digest, r') else (none, r)
  else (none, r)

/-- Originating a cell for hop `k` (from 0) of `hops`: hop `k` seals it and encrypts it, then
each hop before it adds its layer. The digest, the encrypted body and the new states; `none`
when there is no hop `k`. -/
def wrap : List Hop → Nat → List Nat → Option (List Nat × List Nat × List Hop)
  | [], _, _ => none
  | h :: hs, 0, b =>
    let (tag, sealed, r) := sealBody h.running b
    let (out, s) := h.stream.apply sealed
    some (tag, out, { stream := s, running := r } :: hs)
  | h :: hs, k + 1, b =>
    match wrap hs k b with
    | none => none
    | some (tag, b1, hs') =>
      let (b2, s) := h.stream.apply b1
      some (tag, b2, { h with stream := s } :: hs')

/-- Passing on a cell another layer already sealed: each hop from the last to the first adds its
layer, and none seals it. The encrypted body and the new states. -/
def through : List Hop → List Nat → List Nat × List Hop
  | [], b => (b, [])
  | h :: hs, b =>
    let (b1, hs') := through hs b
    let (b2, s) := h.stream.apply b1
    (b2, { h with stream := s } :: hs')

/-- Receiving a cell through `hops` in order: each decrypts its layer and checks for recognition.
The recognizing hop's index and digest (`none` if no hop recognizes the cell), the body as the
last hop to decrypt it left it, and the new states. -/
def peel : List Hop → List Nat → Option (Nat × List Nat) × List Nat × List Hop
  | [], b => (none, b, [])
  | h :: hs, b =>
    let (b1, s) := h.stream.apply b
    match recognize h.running b1 with
    | (some t, r) => (some (0, t), b1, { stream := s, running := r } :: hs)
    | (none, _) =>
      let (res, b2, hs') := peel hs b1
      (res.map fun (i, t) => (i + 1, t), b2, { h with stream := s } :: hs')

/-- One hop's layer: its forward and backward states. -/
structure Layer where
  forward : Hop
  backward : Hop

/-- A layer from its key material, `Df | Db | Kf | Kb | nonce`, under the hash `hash` and the
keystream `keystream k` of each key `k`; the nonce is the material's last `SHA1_LEN` octets. -/
def layerOf (hash : List Nat → List Nat) (keystream : List Nat → Nat → Nat) (m : List Nat) :
    Layer × List Nat :=
  let df := m.take sha1Len
  let db := (m.drop sha1Len).take sha1Len
  let kf := (m.drop (2 * sha1Len)).take keyLen
  let kb := (m.drop (2 * sha1Len + keyLen)).take keyLen
  ({ forward := { stream := { key := keystream kf, pos := 0 }, running := { hash, msg := df } },
     backward := { stream := { key := keystream kb, pos := 0 }, running := { hash, msg := db } } },
   m.drop (2 * sha1Len + 2 * keyLen))

/-! ## The round trip -/

theorem xorFrom_length (key : Nat → Nat) (p : Nat) (b : List Nat) :
    (xorFrom key p b).length = b.length := by
  induction b generalizing p with
  | nil => rfl
  | cons x l ih => simp [xorFrom, ih]

theorem xorFrom_xorFrom (key : Nat → Nat) (p : Nat) (b : List Nat) :
    xorFrom key p (xorFrom key p b) = b := by
  induction b generalizing p with
  | nil => rfl
  | cons x l ih => simp [xorFrom, ih, Nat.xor_assoc]

/-- Decrypting what the same stream state encrypted gives the body back and the same state. -/
theorem apply_apply (s : Stream) (b : List Nat) :
    s.apply (s.apply b).1 = (b, (s.apply b).2) := by
  simp [Stream.apply, xorFrom_xorFrom, xorFrom_length]

/-- The fields of a sealed body: `d` in `Digest`, zero in `Recognized`, the rest as in `b`. -/
theorem sealed_shape (b d : List Nat) (hb : 9 ≤ b.length) (hd : d.length = 4) :
    let s := withDigest (clearDigest (clearRecognized b)) d
    s.length = b.length ∧ s.take 1 = b.take 1 ∧ recognizedField s = [0, 0] ∧
      (s.drop 3).take 2 = (b.drop 3).take 2 ∧ digestField s = d ∧ s.drop 9 = b.drop 9 ∧
      clearDigest s = clearDigest (clearRecognized b) := by
  rcases b with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ |
    ⟨x8, l⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hb
  rcases d with _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, m⟩⟩⟩⟩⟩ <;> simp at hd
  simp [withDigest, clearDigest, clearRecognized, recognizedField, digestField]

theorem digest_take_length (r : Running) (hw : r.Wide) (m : List Nat) :
    ((r.add m).digest.take 4).length = 4 := by
  have := hw (r.msg ++ m)
  simp [Running.add, Running.digest]
  omega

/-- The body a sender seals keeps every octet but `Recognized` and `Digest`: the relay command,
the stream ID, the length, the data and the padding. -/
theorem sealBody_keeps (r : Running) (b : List Nat) (hw : r.Wide) (hb : 9 ≤ b.length) :
    let sealed := (sealBody r b).2.1
    sealed.length = b.length ∧ sealed.take 1 = b.take 1 ∧ recognizedField sealed = [0, 0] ∧
      (sealed.drop 3).take 2 = (b.drop 3).take 2 ∧
      digestField sealed = (sealBody r b).1.take 4 ∧ sealed.drop 9 = b.drop 9 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, _⟩ :=
    sealed_shape b _ hb (digest_take_length r hw (clearDigest (clearRecognized b)))
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- The receiver of a sealed body, holding the sender's running digest before it, recognizes it
with the sender's digest and keeps the sender's running digest after it. -/
theorem recognize_sealBody (r : Running) (b : List Nat) (hw : r.Wide) (hb : 9 ≤ b.length) :
    recognize r (sealBody r b).2.1 = (some (sealBody r b).1, (sealBody r b).2.2) := by
  obtain ⟨_, _, h3, _, h5, _, h7⟩ :=
    sealed_shape b _ hb (digest_take_length r hw (clearDigest (clearRecognized b)))
  simp only [recognize, sealBody] at h3 h5 h7 ⊢
  simp [h3, h5, h7]

/-- The round trip. A cell wrapped for hop `k` of `hops` and peeled by receivers holding the same
states is recognized by hop `k`, with the sender's digest and sealed body, and leaves every
receiver in the sender's new state, or else a hop before `k` matches it first. Tor accepts that
chance: it needs a zero `Recognized` field and four matching digest octets. -/
theorem peel_wrap {hops : List Hop} {k : Nat} {hop : Hop} {b tag out : List Nat} {hops' : List Hop}
    (hk : hops[k]? = some hop) (hw : ∀ h ∈ hops, h.running.Wide) (hb : 9 ≤ b.length)
    (h : wrap hops k b = some (tag, out, hops')) :
    peel hops out = (some (k, tag), (sealBody hop.running b).2.1, hops') ∨
      ∃ j < k, ∃ t body rest, peel hops out = (some (j, t), body, rest) := by
  induction hops generalizing k out tag hops' with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      simp only [wrap, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      left
      have hr := recognize_sealBody x.running b (hw x (by simp)) hb
      simp only [peel, apply_apply, hr]
    | succ k =>
      simp only [List.getElem?_cons_succ] at hk
      simp only [wrap] at h
      cases hw' : wrap xs k b with
      | none => simp [hw'] at h
      | some v =>
        obtain ⟨tag1, b1, hs'⟩ := v
        simp only [hw', Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp only [peel, apply_apply]
        cases hr : recognize x.running b1 with
        | mk o r =>
          cases o with
          | some t =>
            right
            exact ⟨0, by omega, t, b1, { stream := (x.stream.apply b1).2, running := r } :: xs, by simp⟩
          | none =>
            rcases ih hk (fun h hm => hw h (by simp [hm])) hw' with e | ⟨j, hj, t, body, rest, e⟩
            · left
              simp [e]
            · right
              exact ⟨j + 1, by omega, t, body,
                { stream := (x.stream.apply b1).2, running := x.running } :: rest, by simp [e]⟩

end AnonRpcTor.Spec.Tor1
