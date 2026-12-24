# TLS 1.3 client specification

`tls_lean` is an executable Lean specification of a TLS 1.3 client. It covers the key schedule,
the record layer, the handshake messages and the client's checks on the server's flight. It also
covers the client state machine of RFC 9846 appendix A.1 and the hybrid ML-KEM key shares.
`Tls.Spec.Tls12` adds the TLS 1.2 key schedule: RFC 5246's PRF, key block and verify_data, and RFC
7627's extended master secret. The `tls-vectors` runner evaluates the specification on the traces,
refusal vectors and TLS 1.2 key schedules under `vectors/`, and on the official sets under
`vectors-official/` when that is its argument. `check.sh` builds the specification and runs both,
through the repository's Lean harness, which unsets git's variables before Lake runs:

```sh
bash libs/tls/lean/check.sh
```

## Which RFCs the section numbers cite

The specification cites RFC 9846, which obsoletes RFC 8446 and renumbers its section 4: RFC
8446's sections 4.1 to 4.6 are RFC 9846's 4.2 to 4.7, except that the transcript hash moves from
4.4.1 to 4.1, and appendices D and E become E and F. RFC 8448's traces and older implementations
cite RFC 8446's numbers. The codepoints, labels, lengths and alerts the specification uses are the
same in both.

The hybrid key shares cite RFC 10024, the published form of draft-ietf-tls-ecdhe-mlkem-05. Its
MUST requirements are the draft's.
