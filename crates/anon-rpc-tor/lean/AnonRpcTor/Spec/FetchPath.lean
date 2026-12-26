/-
The path a client fetches an onion service's descriptor from, written from rend-spec-v3 (section
2.2.6, "Publishing and fetching descriptors", now `rend-spec/deriving-keys.md`) and RFC 4648:

- The descriptor is fetched with an HTTP GET of `/tor/hs/<version>/<z>`, with `<version>` 3 and
  `<z>` "a base64 encoding of the hidden service's blinded public key".
- RFC 4648 section 4: each 24-bit group of three octets becomes four characters of the alphabet
  `A`-`Z`, `a`-`z`, `0`-`9`, `+`, `/`, each the value of six bits, most significant first; a final
  group of two octets becomes three characters and one octet two, with zero bits filling the last
  character. Section 3.2 lets a specification leave out the `=` padding; tor writes the key
  without it (`ed25519_public_to_base64`), so the 32-octet key is 43 characters.
-/
namespace AnonRpcTor.Spec.FetchPath

/-- RFC 4648 section 4, Table 1. -/
def ALPHABET : String := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"

/-- The character for a six-bit value, as an octet. -/
def symbol (v : Nat) : Nat := (ALPHABET.toList.getD v 'A').toNat

/-- Base64 without padding. -/
def encode : List Nat → List Nat
  | a :: b :: c :: rest =>
    symbol (a / 4) :: symbol (a % 4 * 16 + b / 16) :: symbol (b % 16 * 4 + c / 64) ::
      symbol (c % 64) :: encode rest
  | [a, b] => [symbol (a / 4), symbol (a % 4 * 16 + b / 16), symbol (b % 16 * 4)]
  | [a] => [symbol (a / 4), symbol (a % 4 * 16)]
  | [] => []

def PREFIX : String := "/tor/hs/3/"

/-- The fetch path's octets for a blinded key. -/
def fetchPath (key : List Nat) : List Nat := PREFIX.toList.map Char.toNat ++ encode key

end AnonRpcTor.Spec.FetchPath
