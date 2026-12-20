/-
Relay cells and the relay messages a client builds and reads, written from tor-spec:
- "Relay cells" (`relay-cells.md`): the body of an unencrypted relay cell is `Relay command`
  (1 octet), `Recognized` (2), `StreamID` (2), `Digest` (4), `Length` (2), `Data` (`Length`
  octets) and `Padding` (`CELL_BODY_LEN - 11 - Length` octets), so `Length` is at most
  `CELL_BODY_LEN - 11`. A sender sets `Recognized` to zero, and its digest computation starts from
  the body with `Digest` zero. The table of relay commands. Padding: "four zero-valued bytes,
  followed by as many random bytes as will fit", all zeros when fewer than four fit.
- "Opening streams and transmitting data" (`opening-streams.md`): a BEGIN body is
  `ADDRESS | ':' | PORT | [00]` with PORT in decimal, then FLAGS (4 octets), omitted when 0; a
  CONNECTED body is empty, `IPv4 (4) | TTL (4)`, or `0 0 0 0 | 6 | IPv6 (16) | TTL (4)`.
- "Closing streams" (`closing-streams.md`): an END body starts with the reason octet; an empty one
  is treated as `REASON_MISC` (1).
- "Flow control", "SENDME Message Format" (`flow-control.md`): `VERSION (1) | DATA_LEN (2) |
  DATA`; version 0 means the rest is ignored, version 1 carries a 20-octet DIGEST, any other
  version tears the circuit down.
- "Create/created cells", "Extend and Extended messages" (`create-created-cells.md`): an EXTEND2
  body is `NSPEC (1)`, `NSPEC` link specifiers `LSTYPE (1) | LSLEN (1) | LSPEC`, then
  `HTYPE (2) | HLEN (2) | HDATA`; link specifier types 0 (IPv4 and port), 1 (IPv6 and port),
  2 (20-octet legacy identity), 3 (32-octet Ed25519 identity), and a relay passes on a type it
  doesn't recognize. `NSPEC` and `LSLEN` are one octet and `HLEN` two, so a body whose counts
  don't fit them can't be written. An EXTENDED2 body is a CREATED2 body, `HLEN (2) | HDATA`.
- "Remote hostname lookup" (`remote-hostname-lookup.md`): a RESOLVED body is any number of
  answers `Type (1) | Length (1) | Value (Length) | TTL (4)`, types 0 (hostname), 4 (IPv4),
  6 (IPv6), 0xF0 and 0xF1 (errors).

Each reader (`parse…`) states what a receiver gets from a body: the fields read from its front,
or the reason it is refused. Each writer (`encode…`) states the octets torspec lays out. tor-spec
gives each body's fields and says nothing of octets after them; the readers here read the fields
and leave any that follow, as `relay.rs` does, and the theorems at the end show that a reader
gives back what the writer wrote, whatever follows it.
-/
import AnonRpcTor.Spec.Cell

namespace AnonRpcTor.Spec

/-! ## The relay cell body -/

/-- The header's length: 1 + 2 + 2 + 4 + 2 octets. -/
def relayHeaderLen : Nat := 11

/-- The most `Data` a relay cell carries, `CELL_BODY_LEN - 11`. -/
def relayDataMax : Nat := cellBodyLen - relayHeaderLen

/-- The command values of torspec's relay command table; 16 to 18 are reserved, not commands. -/
def relayCommands : List Nat :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20, 21, 22,
    32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44]

/-- The header fields of a relay cell body. -/
structure RelayHeader where
  cmd : Nat
  recognized : Nat
  streamId : Nat
  digest : Nat
  length : Nat
  deriving DecidableEq, Repr

/-- The header's octets. -/
def relayHeaderOctets (h : RelayHeader) : List Nat :=
  [h.cmd] ++ beBytes 2 h.recognized ++ beBytes 2 h.streamId ++ beBytes 4 h.digest ++
    beBytes 2 h.length

/-- What a relay cell body says: its header and its `Data`, or `none` when `Length` exceeds
`CELL_BODY_LEN - 11`, which leaves the padding no room. -/
def parseRelay (b : List Nat) : Option (RelayHeader × List Nat) :=
  let len := be ((b.drop 9).take 2)
  if relayDataMax < len then none
  else some (⟨b.getD 0 0, be ((b.drop 1).take 2), be ((b.drop 3).take 2), be ((b.drop 5).take 4),
    len⟩, (b.drop relayHeaderLen).take len)

/-- The padding after `n` octets of room: four zeros, then `random`; only zeros when fewer than
four fit. -/
def relayPadding (n : Nat) (random : List Nat) : List Nat :=
  List.replicate (min 4 n) 0 ++ random

/-- The body a sender encrypts: `Recognized` and `Digest` zero, then `Data` and the padding, whose
random part is `random`. -/
def encodeRelay (cmd streamId : Nat) (data random : List Nat) : List Nat :=
  relayHeaderOctets ⟨cmd, 0, streamId, 0, data.length⟩ ++ data ++
    relayPadding (relayDataMax - data.length) random

theorem relayHeaderOctets_length (h : RelayHeader) : (relayHeaderOctets h).length = 11 := by
  simp [relayHeaderOctets, length_beBytes]

theorem encodeRelay_length (cmd streamId : Nat) (data random : List Nat)
    (hd : data.length ≤ relayDataMax) (hr : random.length = relayDataMax - data.length - 4) :
    (encodeRelay cmd streamId data random).length = cellBodyLen := by
  simp only [encodeRelay, relayPadding, List.length_append, relayHeaderOctets_length,
    List.length_replicate, hr]
  simp only [relayDataMax, relayHeaderLen, cellBodyLen] at hd ⊢
  omega

/-- Reading back an encoded body gives its command, StreamID and `Data`, with `Recognized` and
`Digest` zero. -/
theorem parseRelay_encodeRelay (cmd streamId : Nat) (data random : List Nat)
    (hs : streamId < 256 ^ 2) (hd : data.length ≤ relayDataMax) :
    parseRelay (encodeRelay cmd streamId data random) =
      some (⟨cmd, 0, streamId, 0, data.length⟩, data) := by
  have h2 := length_beBytes 2
  have h4 := length_beBytes 4
  have hl : data.length < 65536 := by
    simp [relayDataMax, relayHeaderLen, cellBodyLen] at hd; omega
  simp only [Nat.reducePow] at hs
  unfold parseRelay encodeRelay relayHeaderOctets
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hlen : be ((([cmd] ++ (beBytes 2 0 ++ (beBytes 2 streamId ++ (beBytes 4 0 ++
      (beBytes 2 data.length ++ (data ++ relayPadding (relayDataMax - data.length) random))))))
      |>.drop 9).take 2) = data.length := by
    simp [List.drop_append, h2, h4, be_beBytes, Nat.mod_eq_of_lt hl]
  simp only [List.singleton_append] at hlen
  simp only [hlen, show ¬ relayDataMax < data.length by omega, ↓reduceIte, Option.some.injEq,
    Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · simp [List.drop_append, h2, h4, be_beBytes, Nat.mod_eq_of_lt hs]
  · simp [relayHeaderLen, List.drop_append, h2, h4]

/-! ## Relay messages -/

/-- A CONNECTED address. -/
inductive Addr where
  | v4 (a : List Nat)
  | v6 (a : List Nat)
  deriving DecidableEq, Repr

/-- What reading a CONNECTED body gives. -/
inductive ConnectedParse where
  | ok (address : Option (Addr × Nat))
  | badType
  | short
  deriving DecidableEq, Repr

/-- A CONNECTED body: empty, an IPv4 address and TTL, or four zero octets, the address type 6,
an IPv6 address and TTL. Four zero octets followed by any other type are refused. -/
def parseConnected (b : List Nat) : ConnectedParse :=
  if b = [] then .ok none
  else if b.length < 4 then .short
  else if b.take 4 = [0, 0, 0, 0] then
    if b.length < 5 then .short
    else if b.getD 4 0 ≠ 6 then .badType
    else if b.length < 25 then .short
    else .ok (some (.v6 ((b.drop 5).take 16), be ((b.drop 21).take 4)))
  else if b.length < 8 then .short
  else .ok (some (.v4 (b.take 4), be ((b.drop 4).take 4)))

/-- The CONNECTED body for an address and TTL. -/
def encodeConnected : Option (Addr × Nat) → List Nat
  | none => []
  | some (.v4 a, ttl) => a ++ beBytes 4 ttl
  | some (.v6 a, ttl) => [0, 0, 0, 0, 6] ++ a ++ beBytes 4 ttl

/-- A CONNECTED address torspec's formats can carry: four octets that aren't all zero, or
sixteen octets. -/
def Addr.Valid : Addr → Prop
  | .v4 a => a.length = 4 ∧ Octets a ∧ a ≠ [0, 0, 0, 0]
  | .v6 a => a.length = 16

theorem parseConnected_encode (x : Addr × Nat) (rest : List Nat) (ha : x.1.Valid)
    (ht : x.2 < 256 ^ 4) : parseConnected (encodeConnected (some x) ++ rest) = .ok (some x) := by
  obtain ⟨a, ttl⟩ := x
  have h4 := length_beBytes 4 ttl
  simp only [Nat.reducePow] at ht
  cases a with
  | v4 a =>
    obtain ⟨hl, -, hz⟩ := ha
    simp [parseConnected, encodeConnected, hl, h4, hz, be_beBytes, Nat.mod_eq_of_lt ht]
    split_ifs with h1 h2
    · simp [h1.1] at hl
    · omega
    · rfl
  | v6 a =>
    have hl : a.length = 16 := ha
    simp [parseConnected, encodeConnected, List.drop_append, hl, h4, be_beBytes,
      Nat.mod_eq_of_lt ht]
    split_ifs <;> first | rfl | omega

theorem parseConnected_empty : parseConnected [] = .ok none := rfl

/-- `REASON_MISC`. -/
def reasonMisc : Nat := 1

/-- An END body's reason: its first octet, `REASON_MISC` for an empty body. -/
def endReason (b : List Nat) : Nat := b.headD reasonMisc

/-- What reading a SENDME body gives. -/
inductive SendmeParse where
  | ignore
  | v1 (data : List Nat)
  | short
  | unknown (version : Nat)
  deriving DecidableEq, Repr

/-- A SENDME body: version 0, and an empty body (a stream-level SENDME), are ignored; version 1
gives its `DATA`; any other version is refused. -/
def parseSendme : List Nat → SendmeParse
  | [] => .ignore
  | v :: r =>
    if v = 0 then .ignore
    else if v = 1 then
      if r.length < 2 then .short
      else
        let n := be (r.take 2)
        if r.length < 2 + n then .short else .v1 ((r.drop 2).take n)
    else .unknown v

/-- A version 1 SENDME body carrying `digest`. -/
def encodeSendmeV1 (digest : List Nat) : List Nat := [1] ++ beBytes 2 digest.length ++ digest

theorem parseSendme_encode (digest rest : List Nat) (hd : digest.length < 256 ^ 2) :
    parseSendme (encodeSendmeV1 digest ++ rest) = .v1 digest := by
  have h2 := length_beBytes 2 digest.length
  simp only [Nat.reducePow] at hd
  simp [parseSendme, encodeSendmeV1, h2, be_beBytes,
    Nat.mod_eq_of_lt hd]
  omega

/-- What reading an EXTENDED2 (a CREATED2) body gives: `HDATA`, or `none` when the body is
shorter than `HLEN` says. -/
def parseExtended2 (b : List Nat) : Option (List Nat) :=
  if b.length < 2 then none
  else
    let n := be (b.take 2)
    if b.length < 2 + n then none else some ((b.drop 2).take n)

/-- A CREATED2 body carrying `hdata`. -/
def encodeCreated2 (hdata : List Nat) : List Nat := beBytes 2 hdata.length ++ hdata

theorem parseExtended2_encode (hdata rest : List Nat) (hd : hdata.length < 256 ^ 2) :
    parseExtended2 (encodeCreated2 hdata ++ rest) = some hdata := by
  have h2 := length_beBytes 2 hdata.length
  simp only [Nat.reducePow] at hd
  simp [parseExtended2, encodeCreated2, h2, be_beBytes,
    Nat.mod_eq_of_lt hd]
  omega

/-- A link specifier: one of the four recognized types, or any type with its octets. -/
inductive LinkSpec where
  | ipv4 (addr : List Nat) (port : Nat)
  | ipv6 (addr : List Nat) (port : Nat)
  | rsaId (id : List Nat)
  | ed25519Id (id : List Nat)
  | unrecognized (type : Nat) (body : List Nat)
  deriving DecidableEq, Repr

/-- `LSTYPE`. -/
def LinkSpec.type : LinkSpec → Nat
  | .ipv4 .. => 0
  | .ipv6 .. => 1
  | .rsaId _ => 2
  | .ed25519Id _ => 3
  | .unrecognized t _ => t

/-- `LSPEC`. -/
def LinkSpec.body : LinkSpec → List Nat
  | .ipv4 a p => a ++ beBytes 2 p
  | .ipv6 a p => a ++ beBytes 2 p
  | .rsaId i => i
  | .ed25519Id i => i
  | .unrecognized _ b => b

/-- `LSTYPE | LSLEN | LSPEC`. -/
def LinkSpec.encode (s : LinkSpec) : List Nat := [s.type, s.body.length] ++ s.body

/-- A link specifier of the sizes torspec gives: a four-octet IPv4 or sixteen-octet IPv6 address
with a port, a 20-octet legacy identity, a 32-octet Ed25519 identity, or a one-octet type with
at most 255 octets. -/
def LinkSpec.Valid : LinkSpec → Prop
  | .ipv4 a p => a.length = 4 ∧ p < 256 ^ 2
  | .ipv6 a p => a.length = 16 ∧ p < 256 ^ 2
  | .rsaId i => i.length = 20
  | .ed25519Id i => i.length = 32
  | .unrecognized t b => t < 256 ∧ b.length < 256

/-- An EXTEND2 body. -/
def encodeExtend2 (specs : List LinkSpec) (htype : Nat) (hdata : List Nat) : List Nat :=
  [specs.length] ++ specs.flatMap LinkSpec.encode ++ beBytes 2 htype ++ beBytes 2 hdata.length ++
    hdata

/-- The EXTEND2 body, or `none` when a count doesn't fit its field: more than 255 link
specifiers, a link specifier of more than 255 octets, or more than 65535 octets of `HDATA`. -/
def extend2Body (specs : List LinkSpec) (htype : Nat) (hdata : List Nat) : Option (List Nat) :=
  if specs.length < 256 ∧ specs.all (·.body.length < 256) ∧ hdata.length < 256 ^ 2 then
    some (encodeExtend2 specs htype hdata)
  else none

/-- A RESOLVED answer. -/
inductive Answer where
  | hostname (v : List Nat)
  | v4 (a : List Nat)
  | v6 (a : List Nat)
  | transientError
  | nontransientError
  | unknown
  deriving DecidableEq, Repr

/-- What reading a RESOLVED body gives. -/
inductive ResolvedParse where
  | ok (answers : List (Answer × Nat))
  | short
  | badAddress
  deriving DecidableEq, Repr

/-- One answer's value by its type, or `none` for an address of the wrong length. -/
def answerOf (t : Nat) (v : List Nat) : Option Answer :=
  if t = 0 then some (.hostname v)
  else if t = 4 then (if v.length = 4 then some (.v4 v) else none)
  else if t = 6 then (if v.length = 16 then some (.v6 v) else none)
  else if t = 0xF0 then some .transientError
  else if t = 0xF1 then some .nontransientError
  else some .unknown

/-- A RESOLVED body, answer by answer until the body ends. An answer cut short refuses the body,
and so does an IPv4 or IPv6 value of the wrong length, read after the whole answer. -/
def parseResolved (b : List Nat) : ResolvedParse :=
  match b with
  | [] => .ok []
  | t :: r =>
    match r with
    | [] => .short
    | n :: r =>
      if r.length < n + 4 then .short
      else
        match answerOf t (r.take n) with
        | none => .badAddress
        | some a =>
          match parseResolved (r.drop (n + 4)) with
          | .ok l => .ok ((a, be ((r.drop n).take 4)) :: l)
          | e => e
termination_by b.length

/-- The decimal digits of `n` as ASCII octets. -/
def decimal (n : Nat) : List Nat := (Nat.toDigits 10 n).map Char.toNat

/-- A BEGIN body: `ADDRESS:PORT`, a NUL, and FLAGS unless they are 0. -/
def encodeBegin (address : List Nat) (port flags : Nat) : List Nat :=
  address ++ [58] ++ decimal port ++ [0] ++ (if flags = 0 then [] else beBytes 4 flags)

end AnonRpcTor.Spec
