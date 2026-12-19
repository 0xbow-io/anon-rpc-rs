# X.509 path validation specification

`x509_lean` is an executable Lean specification of X.509 certificate decoding, RFC 5280 path
validation and the TLS server profile that `verifyServer` applies. The `x509-vectors` runner
evaluates it on the suites under `vectors/`, and on C2SP x509-limbo's server cases when its first
argument is `vectors-official` or `vectors-full`.

```sh
lake build
.lake/build/bin/x509-vectors vectors
.lake/build/bin/x509-vectors vectors-official
```

## Work bounds

RFC 5280's path validation and RFC 4158's search set no bound on the work one verification
takes. `Bounds` in `X509/Spec/Path.lean` names four, each an explicit parameter over the
unbounded algorithm, which `Bounds.rfc5280` leaves out: the decodable intermediates presented
(16), the partial chains the search visits (65,536), the comparisons of a name with a name
constraint subtree (250,000), and the attributes of one RDN compared one by one (16; a larger RDN
matches only an RDN with the same encoding). `validatePath` and `verifyServer` apply
`Bounds.profile`, the values x509-verify uses, so the two refuse the same inputs.
`vectors/generated-bounds.txt` pins each bound at its limit and one past it.

Without the bounds, x509-limbo's chains of 100 same-subject intermediates would ask for
about 10^12 partial chains. limbo flags those cases `denial-of-service`;
`vectors-official/official.py` leaves them out, and `X509OfficialVectors.lean`'s `dosList` keeps
them out by name. x509-verify's `tests/limbo/dos.txt` runs them under a time limit.
