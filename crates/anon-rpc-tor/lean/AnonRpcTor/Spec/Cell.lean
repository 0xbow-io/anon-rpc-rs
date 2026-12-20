/-
Cell framing, written from tor-spec "Cells (messages on channels)" (`cell-packet-format.md`) and
"Preliminaries" (`preliminaries.md`, `CELL_BODY_LEN` and `CIRCID_LEN(v)`).

A fixed-length cell is `CircID | Command | Body` with a `CELL_BODY_LEN` body padded with zeros; a
variable-length cell is `CircID | Command | Length | Body` with a two-octet big-endian `Length`.
Command 7 (`VERSIONS`) and every command of 128 or more are variable-length. Commands marked
C=Y must carry a nonzero CircID and those marked C=N a zero one. No other command values are
allowed.

`frame` reads one cell from the front of a channel's octets, the way a receiver must: it
answers `pending` until the whole cell has arrived, names an unknown command or a CircID that
breaks the C column, or returns the cell with the number of octets it used.
-/
import AnonRpcTor.Spec.Octets

namespace AnonRpcTor.Spec

/-- `CELL_BODY_LEN`. -/
def cellBodyLen : Nat := 509

/-- `CIRCID_LEN(v)`: 2 below link protocol 4, 4 from it on. -/
def circIdLen (v : Nat) : Nat := if v < 4 then 2 else 4

/-- The command values of the two tables. -/
def known (c : Nat) : Bool := c ≤ 12 || (128 ≤ c && c ≤ 132)

/-- Command 7 and every command of 128 or more. -/
def isVariable (c : Nat) : Bool := c == 7 || 128 ≤ c

/-- The commands marked C=Y. -/
def onCircuit (c : Nat) : Bool := c == 1 || c == 2 || c == 3 || c == 4 || c == 5 || c == 6 ||
  c == 9 || c == 10 || c == 11 || c == 12

/-- What reading one cell from the front of the octets gives. -/
inductive Frame where
  | pending
  | unknown (cmd : Nat)
  | circuitZero (cmd : Nat)
  | circuitNonzero (cmd : Nat)
  | cell (circ cmd : Nat) (body : List Nat) (used : Nat)
  deriving DecidableEq, Repr

/-- A whole cell, held to the C column. -/
def accept (circ cmd : Nat) (body : List Nat) (used : Nat) : Frame :=
  if onCircuit cmd ∧ circ = 0 then .circuitZero cmd
  else if !onCircuit cmd ∧ circ ≠ 0 then .circuitNonzero cmd
  else .cell circ cmd body used

/-- One cell from the front of `b`, whose CircID is `idLen` octets. -/
def frame (idLen : Nat) (b : List Nat) : Frame :=
  if b.length < idLen + 1 then .pending
  else
    let cmd := b.getD idLen 0
    if !known cmd then .unknown cmd
    else if isVariable cmd then
      if b.length < idLen + 3 then .pending
      else
        let n := be ((b.drop (idLen + 1)).take 2)
        if b.length < idLen + 3 + n then .pending
        else accept (be (b.take idLen)) cmd ((b.drop (idLen + 3)).take n) (idLen + 3 + n)
    else if b.length < idLen + 1 + cellBodyLen then .pending
    else accept (be (b.take idLen)) cmd ((b.drop (idLen + 1)).take cellBodyLen)
      (idLen + 1 + cellBodyLen)

/-- A fixed-length cell on a link of protocol 4 or later, its body padded with zeros. -/
def encodeFixed (circ cmd : Nat) (body : List Nat) : List Nat :=
  beBytes 4 circ ++ [cmd] ++ body ++ List.replicate (cellBodyLen - body.length) 0

/-- A variable-length cell whose CircID is `idLen` octets. -/
def encodeVar (idLen circ cmd : Nat) (body : List Nat) : List Nat :=
  beBytes idLen circ ++ [cmd] ++ beBytes 2 body.length ++ body

/-- A command and CircID that the C column allows. -/
def Allowed (circ cmd : Nat) : Prop := (onCircuit cmd = true ↔ circ ≠ 0)

theorem accept_allowed (circ cmd : Nat) (body : List Nat) (used : Nat) (h : Allowed circ cmd) :
    accept circ cmd body used = .cell circ cmd body used := by
  unfold accept Allowed at *
  by_cases hc : onCircuit cmd <;> simp_all

/-- Reading back a fixed-length cell gives its CircID, command and padded body, and uses 514
octets, whatever follows it. -/
theorem frame_encodeFixed (circ cmd : Nat) (body rest : List Nat) (hc : circ < 256 ^ 4)
    (hk : known cmd) (hv : isVariable cmd = false) (hb : body.length ≤ cellBodyLen)
    (ha : Allowed circ cmd) :
    frame 4 (encodeFixed circ cmd body ++ rest) =
      .cell circ cmd (body ++ List.replicate (cellBodyLen - body.length) 0) (5 + cellBodyLen) := by
  unfold frame encodeFixed
  have h4 := length_beBytes 4 circ
  have hcmd : (beBytes 4 circ ++ [cmd] ++ body ++ List.replicate (cellBodyLen - body.length) 0 ++
      rest).getD 4 0 = cmd := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_append, h4]
  have hlen : (beBytes 4 circ ++ [cmd] ++ body ++ List.replicate (cellBodyLen - body.length) 0 ++
      rest).length = 5 + cellBodyLen + rest.length := by
    simp [h4]; omega
  simp only [hcmd, hlen, hk, hv]
  have htake : (beBytes 4 circ ++ [cmd] ++ body ++ List.replicate (cellBodyLen - body.length) 0 ++
      rest).take 4 = beBytes 4 circ := by
    simp [List.take_append, h4]
  have hdrop : ((beBytes 4 circ ++ [cmd] ++ body ++ List.replicate (cellBodyLen - body.length) 0 ++
      rest).drop 5).take cellBodyLen = body ++ List.replicate (cellBodyLen - body.length) 0 := by
    simp [List.drop_append, h4, List.take_append]
    omega
  simp only [htake, be_beBytes, Nat.mod_eq_of_lt hc, show 4 + 1 = 5 from rfl, hdrop]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, show ¬ (5 + cellBodyLen +
    rest.length < 5) by omega, show ¬ (5 + cellBodyLen + rest.length < 5 + cellBodyLen) by omega]
  exact accept_allowed _ _ _ _ ha

/-- Reading back a variable-length cell gives its CircID, command and body, and uses its header
and body, whatever follows it. -/
theorem frame_encodeVar (idLen circ cmd : Nat) (body rest : List Nat) (hc : circ < 256 ^ idLen)
    (hk : known cmd) (hv : isVariable cmd) (hb : body.length < 256 ^ 2)
    (ha : Allowed circ cmd) :
    frame idLen (encodeVar idLen circ cmd body ++ rest) =
      .cell circ cmd body (idLen + 3 + body.length) := by
  unfold frame encodeVar
  have hi := length_beBytes idLen circ
  have h2 := length_beBytes 2 body.length
  have hcmd : (beBytes idLen circ ++ [cmd] ++ beBytes 2 body.length ++ body ++ rest).getD idLen 0
      = cmd := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_append, hi]
  have hlen : (beBytes idLen circ ++ [cmd] ++ beBytes 2 body.length ++ body ++ rest).length =
      idLen + 3 + body.length + rest.length := by
    simp [hi, h2]; omega
  simp only [hcmd, hlen, hk, hv]
  have htake : (beBytes idLen circ ++ [cmd] ++ beBytes 2 body.length ++ body ++ rest).take idLen =
      beBytes idLen circ := by
    simp [List.take_append, hi]
  have hn : ((beBytes idLen circ ++ [cmd] ++ beBytes 2 body.length ++ body ++ rest).drop
      (idLen + 1)).take 2 = beBytes 2 body.length := by
    simp [List.drop_append, hi, h2, List.take_append]
  have hbody : ((beBytes idLen circ ++ [cmd] ++ beBytes 2 body.length ++ body ++ rest).drop
      (idLen + 3)).take body.length = body := by
    simp [List.drop_append, hi, h2, List.take_append]
  simp only [htake, hn, be_beBytes, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hb, hbody]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    show ¬ (idLen + 3 + body.length + rest.length < idLen + 1) by omega,
    show ¬ (idLen + 3 + body.length + rest.length < idLen + 3) by omega,
    show ¬ (idLen + 3 + body.length + rest.length < idLen + 3 + body.length) by omega]
  exact accept_allowed _ _ _ _ ha

/-- A cell's frame uses no more octets than it was given. -/
theorem frame_used_le (idLen : Nat) (b : List Nat) (circ cmd : Nat) (body : List Nat) (used : Nat)
    (h : frame idLen b = .cell circ cmd body used) : used ≤ b.length := by
  unfold frame accept at h
  dsimp only at h
  split_ifs at h <;> cases h <;> omega

/-- Every strict prefix of a whole cell reads as `pending`: a receiver waits for the declared
length and never takes a cell from fewer octets. -/
theorem frame_prefix_pending (idLen : Nat) (b : List Nat) (circ cmd : Nat) (body : List Nat)
    (used j : Nat) (h : frame idLen b = .cell circ cmd body used) (hj : j < used) :
    frame idLen (b.take j) = .pending := by
  have hu := frame_used_le idLen b circ cmd body used h
  have hl : (b.take j).length = j := by simp; omega
  unfold frame accept at h
  unfold frame
  dsimp only at h ⊢
  rw [hl]
  split_ifs at h with h1 h2 h3 h4 h5 <;> cases h
  · by_cases hj1 : j < idLen + 1
    · simp [hj1]
    have hg : (b.take j).getD idLen 0 = b.getD idLen 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_take, show idLen < j by omega]
    simp only [hj1, ↓reduceIte, hg]
    simp only [h2, Bool.false_eq_true, ↓reduceIte, h3]
    by_cases hj3 : j < idLen + 3
    · simp [hj3]
    have ht : (b.take j |>.drop (idLen + 1)).take 2 = (b.drop (idLen + 1)).take 2 := by
      rw [List.drop_take, List.take_take]; congr 1; omega
    simp only [hj3, ↓reduceIte, ht]
    simp [hj]
  · by_cases hj1 : j < idLen + 1
    · simp [hj1]
    have hg : (b.take j).getD idLen 0 = b.getD idLen 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_take, show idLen < j by omega]
    simp only [hj1, ↓reduceIte, hg]
    simp only [h2, Bool.false_eq_true, ↓reduceIte, h3]
    simp [hj]

/-- Once the octets settle a verdict, octets that arrive after them don't change it: a cell, an
unknown command or a CircID refusal is decided by the cell's own octets. -/
theorem frame_append (idLen : Nat) (b rest : List Nat) (h : frame idLen b ≠ .pending) :
    frame idLen (b ++ rest) = frame idLen b := by
  unfold frame at h ⊢
  dsimp only at h ⊢
  have hg : idLen < b.length → (b ++ rest).getD idLen 0 = b.getD idLen 0 := by
    intro hl; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hl]
  have ht : ∀ k, k ≤ b.length → (b ++ rest).take k = b.take k := by
    intro k hk; simp [List.take_append, show k - b.length = 0 by omega]
  have hd : ∀ k n, k + n ≤ b.length → ((b ++ rest).drop k).take n = (b.drop k).take n := by
    intro k n hk; rw [List.drop_append_of_le_length (by omega), List.take_append]
    simp [show n - (b.length - k) = 0 by omega]
  simp only [List.length_append]
  split_ifs at h with h1 h2 h3 h4 h5 h6 h7
  all_goals first | (exact absurd rfl h) | skip
  all_goals rw [hg (by omega)]
  · simp only [show ¬ (b.length + rest.length < idLen + 1) by omega, h1, h2, ↓reduceIte]
  · simp only [show ¬ (b.length + rest.length < idLen + 1) by omega, h2, h3, ↓reduceIte,
      Bool.false_eq_true, show ¬ (b.length + rest.length < idLen + 3) by omega,
      hd (idLen + 1) 2 (by omega), ht idLen (by omega)]
    rw [hd (idLen + 3) _ (by omega)]
    simp only [show ¬ (b.length + rest.length < idLen + 3 +
      be (List.take 2 (List.drop (idLen + 1) b))) by omega, ↓reduceIte, h1, h4, h5]
  · simp only [show ¬ (b.length + rest.length < idLen + 1) by omega, h2, h3, ↓reduceIte,
      Bool.false_eq_true, show ¬ (b.length + rest.length < idLen + 1 + cellBodyLen) by omega,
      ht idLen (by omega)]
    rw [hd (idLen + 1) _ (by omega)]
    simp only [h1, h6, ↓reduceIte]
