import X509.Spec.Extensions

/-!
# Names: distinguished names, DNS names and IP addresses

* Distinguished name matching (RFC 5280 §7.1), for name chaining (§6.1.3 a 4) and
  `directoryName` constraints.
* DNS identifiers: their syntax (RFC 1034 §3.5 with RFC 1123 §2.1), the client's match of a
  reference identifier (RFC 9525 §6.3, which obsoletes RFC 6125 §6.4) and `dNSName`
  constraints (RFC 5280 §4.2.1.10).
* IP addresses: RFC 9525 §6.4's octet comparison and RFC 5280 §4.2.1.10's address and mask.
-/

namespace X509.Spec

open Der

/-! ## Distinguished names (RFC 5280 §7.1) -/

/-- RFC 4518 §2.2's map and RFC 3454 Appendix B.2's case folding, on the code points below 128:
control characters other than the white space ones map to nothing, U+0009 to U+000D map to
SPACE, and A to Z fold to a to z. Code points from 128 up are kept as they are: this
specification carries no Unicode tables, so non-ASCII text matches only code point for code
point (NFKC and non-ASCII case folding of RFC 4518 §2.3 are not applied). -/
def mapAscii (cp : Nat) : List Nat :=
  if cp ≤ 8 ∨ (14 ≤ cp ∧ cp ≤ 31) ∨ cp = 127 then []
  else if 9 ≤ cp ∧ cp ≤ 13 then [32]
  else if 65 ≤ cp ∧ cp ≤ 90 then [cp + 32]
  else [cp]

/-- RFC 4518 §2.6.1 insignificant space handling, as an equality: leading and trailing spaces
dropped and each inner run of spaces made one. -/
def compressSpaces (cps : List Nat) : List Nat :=
  let words := (cps.splitBy (fun a b => (a = 32) = (b = 32))).filter (fun w => w.head? ≠ some 32)
  (words.intersperse [32]).flatten

/-- A DirectoryString value prepared for `caseIgnoreMatch` (RFC 5280 §7.1, RFC 4518 §2). -/
def prepare (cps : List Nat) : List Nat := compressSpaces (cps.flatMap mapAscii)

/-- `domainComponent` (RFC 4519 §2.4), compared as RFC 5280 §7.3 says: case-insensitive ASCII. -/
def idDomainComponent : List Nat := [0, 9, 2342, 19200300, 100, 1, 25]

/-- RFC 5280 §7.1: two attributes match when their types are equal and their values are equal
after string preparation. PrintableString (19) and UTF8String (12) values are prepared and then
compared as code points, so the two types compare equal on the same text; other values compare as
DER encodings (§7.1 makes TeletexString, BMPString and UniversalString optional), except
`domainComponent`'s IA5String, compared case-insensitively (§7.3). -/
def Attribute.matches (a b : Attribute) : Bool :=
  a.type == b.type &&
    match a.value, b.value with
    | .string na ca, .string nb cb =>
      if (na = 12 ∨ na = 19) ∧ (nb = 12 ∨ nb = 19) then prepare ca == prepare cb
      else if a.type = idDomainComponent ∧ na = 22 ∧ nb = 22 then
        ca.map (fun c => if 65 ≤ c ∧ c ≤ 90 then c + 32 else c) ==
          cb.map (fun c => if 65 ≤ c ∧ c ≤ 90 then c + 32 else c)
      else a.valueEncoding == b.valueEncoding
    | _, _ => a.valueEncoding == b.valueEncoding

/-- Whether two RDNs have the same encoding: the same attributes in the same order. -/
def Rdn.sameEncoding (a b : Rdn) : Bool :=
  a.length == b.length &&
    (a.zip b).all fun (x, y) => x.type == y.type && x.valueEncoding == y.valueEncoding

/-- RFC 5280 §7.1: two RDNs match when they have the same number of attributes and each
attribute of the first matches one of the second. Each attribute is compared with each of the
other RDN's, so `maxAttributes` bounds that work: an RDN of more attributes matches only an RDN
with the same encoding. `none` is §7.1 without a bound. -/
def Rdn.matchesUpTo (maxAttributes : Option Nat) (a b : Rdn) : Bool :=
  a.sameEncoding b ||
    (maxAttributes.all (a.length ≤ ·) && a.length == b.length &&
      a.all fun x => b.any (Attribute.matches x))

/-- RFC 5280 §7.1: two names match when they have the same number of RDNs and the RDNs match in
order, each under `Rdn.matchesUpTo maxAttributes`. -/
def Name.matchesUpTo (maxAttributes : Option Nat) (a b : Name) : Bool :=
  a.rdns.length == b.rdns.length &&
    (a.rdns.zip b.rdns).all fun (x, y) => Rdn.matchesUpTo maxAttributes x y

/-- RFC 5280 §7.1: "DN1 is within the subtree defined by DN2 if DN1 contains at least as many
RDNs as DN2, and DN1 and DN2 are a match when trailing RDNs in DN1 are ignored", each RDN under
`Rdn.matchesUpTo maxAttributes`. -/
def Name.withinUpTo (maxAttributes : Option Nat) (dn base : Name) : Bool :=
  base.rdns.length ≤ dn.rdns.length &&
    (dn.rdns.zip base.rdns).all fun (x, y) => Rdn.matchesUpTo maxAttributes x y

/-- §7.1's name match without a bound. -/
def Name.matches : Name → Name → Bool := Name.matchesUpTo none

/-- §7.1's subtree test without a bound. -/
def Name.within : Name → Name → Bool := Name.withinUpTo none

/-! ## DNS identifiers -/

def lower (b : UInt8) : UInt8 := if 0x41 ≤ b ∧ b ≤ 0x5a then b + 0x20 else b

def isAlpha (b : UInt8) : Bool := (0x41 ≤ b ∧ b ≤ 0x5a) ∨ (0x61 ≤ b ∧ b ≤ 0x7a)
def isDigit (b : UInt8) : Bool := 0x30 ≤ b ∧ b ≤ 0x39

/-- Labels: the octets between dots. -/
def labels (s : Bytes) : List Bytes := s.splitOn 0x2e

/-- A label of RFC 1034 §3.5's preferred name syntax as RFC 1123 §2.1 relaxes it (a digit may
lead): 1 to 63 letters, digits and hyphens, neither starting nor ending with a hyphen. An
underscore is accepted as a letter: deployed certificates carry it, and mozilla::pkix and
rustls-webpki (the TLS lane's differential oracle) accept it. -/
def validLabel (l : Bytes) : Bool :=
  1 ≤ l.length ∧ l.length ≤ 63 ∧ l.head? ≠ some 0x2d ∧ l.getLast? ≠ some 0x2d ∧
    l.all fun b => isAlpha b ∨ isDigit b ∨ b = 0x2d ∨ b = 0x5f

/-- A DNS name of at most 253 octets (RFC 1034 §3.1) whose labels are `validLabel`s and whose
last label isn't all digits (RFC 3696 §2: a top-level label isn't numeric, which keeps an IPv4
literal from reading as a name). -/
def validDnsName (s : Bytes) : Bool :=
  let ls := labels s
  s.length ≤ 253 ∧ ls.all validLabel ∧ !(ls.getLastD []).all isDigit

/-- A presented `dNSName` (RFC 9525 §6.3): a `validDnsName`, or `*.` followed by one, where the
wildcard is the whole left-most label and at least two labels follow it. The two labels are the
profile's (NSS, rustls-webpki and Chromium refuse `*.tld`); RFC 9525 §7.1 leaves the limit to the
client. -/
def validPresentedDns (s : Bytes) : Bool :=
  match s with
  | 0x2a :: 0x2e :: rest => validDnsName rest ∧ (labels rest).length ≥ 2
  | _ => validDnsName s

/-- A reference DNS identifier: a `validDnsName`, optionally absolute (one trailing dot). -/
def referenceDnsName? (s : Bytes) : Option Bytes :=
  let s := if s.getLast? = some 0x2e then s.dropLast else s
  if validDnsName s then some s else none

/-- RFC 9525 §6.3: the presented identifier matches the reference identifier when their labels
match in order under case-insensitive ASCII comparison, and a presented `*` label matches any one
label. An invalid presented identifier "MUST be ignored": it matches nothing. -/
def dnsMatches (presented reference : Bytes) : Bool :=
  validPresentedDns presented &&
    let ps := labels (presented.map lower)
    let rs := labels (reference.map lower)
    ps.length == rs.length && (ps.zip rs).zipIdx.all fun ((p, r), i) => (i = 0 ∧ p = [0x2a]) ∨ p = r

/-- RFC 5280 §4.2.1.10's `dNSName` constraint: "Any DNS name that can be constructed by simply
adding zero or more labels to the left-hand side of the name satisfies the name constraint",
compared case-insensitively. The empty constraint matches every name. A constraint with a leading
dot matches only names with at least one more label, as mozilla::pkix, NSS and rustls-webpki
(the TLS lane's differential oracle) read it: deployed roots carry such constraints and RFC 5280
doesn't define them. A wildcard name's `*` stands for one label: against an excluded subtree it
matches when some name it stands for would (CVE-2025-61727), and against a permitted subtree only
through the suffix rule, which holds for every name it stands for. A wildcard name no longer than
a constraint with a leading dot stands for no name within it, as the constraint's leading dot
would have to fall within the one label the `*` stands for. -/
def dnsWithin (permittedRole : Bool) (n base : Bytes) : Bool :=
  let n := n.map lower
  let base := base.map lower
  if n.length > base.length then
    if base.isEmpty then true
    else if base.head? = some 0x2e then n.drop (n.length - base.length) == base
    else
      let k := n.length - base.length - 1
      n.getD k 0 == 0x2e && n.drop (k + 1) == base
  else
    match n with
    | 0x2a :: rest =>
      !permittedRole && base.head? != some 0x2e &&
        match ((base.drop 1).findIdx? (· = 0x2e)) with
        | some i => rest == base.drop (i + 1)
        | none => false
    | _ => n == base

/-- A `dNSName` constraint's syntax: empty, a `validDnsName`, or `.` followed by one. -/
def validDnsConstraint (base : Bytes) : Bool :=
  base.isEmpty ∨ validDnsName base ∨ (base.head? = some 0x2e ∧ validDnsName (base.drop 1))

/-! ## IP addresses -/

/-- RFC 5280 §4.2.1.10: an address (4 or 16 octets) is within an address-and-mask constraint
(8 or 32 octets) of the same family when the two agree on every bit the mask sets. -/
def ipWithin (addr base : Bytes) : Bool :=
  2 * addr.length == base.length &&
    let a := base.take addr.length
    let m := base.drop addr.length
    ((addr.zip a).zip m).all fun ((x, y), k) => x &&& k == y &&& k

end X509.Spec
