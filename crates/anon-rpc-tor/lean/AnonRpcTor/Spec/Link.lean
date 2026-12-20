/-
The link handshake's cell bodies, written from tor-spec "Negotiating versions with VERSIONS
cells" (`negotiating-channels.md#VERSIONS-cells`), "CERTS cells" (`#CERTS-cells`),
"AUTH_CHALLENGE cells" (`#AUTH-CHALLENGE-cells`) and "NETINFO cells" (`#NETINFO-cells`).

- VERSIONS: a list of two-octet versions; the link protocol is the highest version both sides
  list, and with none in common the connection closes. tor-spec gives a body of odd length no
  meaning; the client refuses it.
- CERTS: `N` (one octet), then `N` certificates, each `CertType` (one octet), `CLEN` (two
  octets) and `CLEN` octets of certificate. A CERTS cell that holds more than one certificate
  of a type the handshake needs is malformed, as is one that lacks it.
- AUTH_CHALLENGE: `Challenge` (32 octets), `N_Methods` (two octets) and `2 * N_Methods` octets
  of methods.
- NETINFO: `TIME` (four octets), `OTHERADDR`, `NMYADDR` (one octet) and `NMYADDR` addresses.
  An address is `ATYPE` (one octet), `ALEN` (one octet) and `ALEN` octets of value. Type 4 is an
  IPv4 address of 4 octets and type 6 an IPv6 address of 16; a recipient ignores any other.
  A client sends `TIME` zero and no addresses of its own.

Each reader returns its value and the octets after it, or `none` when the body ends first.
Octets after the last field are left to the caller: tor-spec gives them no meaning.
-/
import AnonRpcTor.Spec.Octets

namespace AnonRpcTor.Spec.Link

open AnonRpcTor.Spec

/-- One certificate of a CERTS body: its type and its octets. -/
def readCert (b : List Nat) : Option ((Nat × List Nat) × List Nat) :=
  match b with
  | t :: rest =>
    if 2 ≤ rest.length ∧ be (rest.take 2) ≤ rest.length - 2 then
      some ((t, (rest.drop 2).take (be (rest.take 2))), (rest.drop 2).drop (be (rest.take 2)))
    else none
  | [] => none

/-- One certificate written as CERTS carries it. -/
def writeCert (t : Nat) (body : List Nat) : List Nat := [t] ++ beBytes 2 body.length ++ body

theorem readCert_writeCert (t : Nat) (body rest : List Nat) (hb : body.length < 256 ^ 2) :
    readCert (writeCert t body ++ rest) = some ((t, body), rest) := by
  have hl := length_beBytes 2 body.length
  have hv : be (beBytes 2 body.length) = body.length := by
    rw [be_beBytes]; exact Nat.mod_eq_of_lt hb
  simp only [writeCert, readCert, List.cons_append, List.nil_append, List.append_assoc]
  have ht : (beBytes 2 body.length ++ (body ++ rest)).take 2 = beBytes 2 body.length := by
    rw [List.take_append_of_le_length (by omega)]; simp [hl]
  have hd : (beBytes 2 body.length ++ (body ++ rest)).drop 2 = body ++ rest := by
    rw [List.drop_append_of_le_length (by omega)]; simp [hl]
  rw [ht, hv, hd]
  simp [hl]

/-- An AUTH_CHALLENGE body's challenge and method count. -/
def authChallenge (b : List Nat) : Option (List Nat × Nat) :=
  if 34 ≤ b.length ∧ 2 * be ((b.drop 32).take 2) ≤ b.length - 34 then
    some (b.take 32, be ((b.drop 32).take 2))
  else none

/-- A NETINFO address. -/
inductive Addr where
  | v4 (octets : List Nat)
  | v6 (octets : List Nat)
  | other
  deriving DecidableEq

/-- The address a recipient reads from a type and a value. -/
def classify (t : Nat) (v : List Nat) : Addr :=
  if t = 4 ∧ v.length = 4 then .v4 v else if t = 6 ∧ v.length = 16 then .v6 v else .other

/-- One address of a NETINFO body. -/
def readAddr (b : List Nat) : Option (Addr × List Nat) :=
  match b with
  | t :: l :: rest =>
    if l ≤ rest.length then some (classify t (rest.take l), rest.drop l) else none
  | _ => none

/-- An address written as NETINFO carries it; `other` is type 0 with no value. -/
def writeAddr : Addr → List Nat
  | .v4 o => [4, 4] ++ o
  | .v6 o => [6, 16] ++ o
  | .other => [0, 0]

/-- An address `writeAddr` can write: a v4 address has 4 octets and a v6 address 16. -/
def Addr.Valid : Addr → Prop
  | .v4 o => o.length = 4
  | .v6 o => o.length = 16
  | .other => True

theorem readAddr_writeAddr (a : Addr) (rest : List Nat) (ha : a.Valid) :
    readAddr (writeAddr a ++ rest) = some (a, rest) := by
  cases a with
  | v4 o =>
    simp only [Addr.Valid] at ha
    simp [writeAddr, readAddr, classify, ha]
  | v6 o =>
    simp only [Addr.Valid] at ha
    simp [writeAddr, readAddr, classify, ha]
  | other => simp [writeAddr, readAddr, classify]

/-- The NETINFO body a client sends: `TIME` zero, the relay's address, no addresses of its own. -/
def clientNetinfo (relay : Addr) : List Nat := beBytes 4 0 ++ writeAddr relay ++ [0]

/-- Why a VERSIONS body gives no link protocol. -/
inductive VersionsError where
  | oddLength
  | noCommon
  deriving DecidableEq

/-- The versions a VERSIONS body lists, in order. -/
def versionsOf : List Nat → List Nat
  | a :: b :: rest => be [a, b] :: versionsOf rest
  | _ => []

/-- The link protocol a VERSIONS body gives a client that supports `ours`. -/
def negotiate (ours body : List Nat) : Except VersionsError Nat :=
  if body.length % 2 ≠ 0 then .error .oddLength
  else
    match ((versionsOf body).filter (· ∈ ours)).max? with
    | some v => .ok v
    | none => .error .noCommon

/-- The VERSIONS body that lists `ours`. -/
def versionsBody (ours : List Nat) : List Nat := ours.flatMap (beBytes 2)

/-- `n` certificates of a CERTS body, and the octets after them. -/
def readCerts : Nat → List Nat → Option (List (Nat × List Nat) × List Nat)
  | 0, b => some ([], b)
  | n + 1, b => do
    let (c, rest) ← readCert b
    let (cs, rest') ← readCerts n rest
    some (c :: cs, rest')

/-- The certificates of a CERTS body, or `none` when it ends first. -/
def certs : List Nat → Option (List (Nat × List Nat))
  | n :: rest => (readCerts n rest).map Prod.fst
  | [] => none

/-- Why a CERTS body has no single certificate of a type. -/
inductive CertError where
  | missing
  | duplicate
  deriving DecidableEq

/-- The certificate of type `t` that the CERTS body must carry exactly once. -/
def onlyCert (cs : List (Nat × List Nat)) (t : Nat) : Except CertError (List Nat) :=
  match cs.filter (·.1 = t) with
  | [c] => .ok c.2
  | [] => .error .missing
  | _ => .error .duplicate

/-- `n` addresses of a NETINFO body, and the octets after them. -/
def readAddrs : Nat → List Nat → Option (List Addr × List Nat)
  | 0, b => some ([], b)
  | n + 1, b => do
    let (a, rest) ← readAddr b
    let (more, rest') ← readAddrs n rest
    some (a :: more, rest')

/-- A NETINFO body's `TIME` and `OTHERADDR`, or `none` when it ends first. -/
def netinfo (b : List Nat) : Option (Nat × Addr) :=
  if b.length < 4 then none
  else do
    let (theirs, rest) ← readAddr (b.drop 4)
    match rest with
    | n :: rest' => (readAddrs n rest').map fun _ => (be (b.take 4), theirs)
    | [] => none

end AnonRpcTor.Spec.Link
