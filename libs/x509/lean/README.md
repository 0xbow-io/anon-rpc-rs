# X.509 path validation specification

`x509_lean` is an executable Lean specification of X.509 certificate decoding, RFC 5280 path
validation and the TLS server profile that `verifyServer` applies. The `x509-vectors` runner
evaluates it on the suites under `vectors/`, and on C2SP x509-limbo's server cases when its first
argument is `vectors-official` or `vectors-full`. `check.sh` builds the specification and runs it
on `vectors` and `vectors-official`, through the repository's Lean harness, which unsets git's
variables before Lake runs:

```sh
bash libs/x509/lean/check.sh
```

With `--full`, `check.sh` first has `vectors-official/official.py --full` write `vectors-full/`
from the downloads in the directory that `LEAN_CHECK_OFFICIAL_SOURCES` names, then runs all three.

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
`vectors-official/official.py` leaves them out, and `dosList` in `X509OfficialVectors.lean` keeps
them out by name. x509-verify's `tests/limbo/dos.txt` runs them under a time limit.
