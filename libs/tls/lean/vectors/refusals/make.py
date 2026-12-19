#!/usr/bin/env python3
"""Writes the refusal vectors: what a TLS 1.3 client accepts and the alert it sends for what it
refuses, per RFC 9846 (and RFC 10024 for the hybrid key shares). Each case starts from a message,
record or key of a committed trace (RFC 8448 section 3 or 4, or a generated trace) and changes one
thing; the expected verdict is written here by hand, with the section that sets it.

    python3 vectors/refusals/make.py      # from libs/tls/lean; rewrites vectors/refusals/*.txt
"""
import hashlib
import hmac
import os

HERE = os.path.dirname(os.path.abspath(__file__))
VECTORS = os.path.dirname(HERE)


def trace(path):
    out = []
    for line in open(os.path.join(VECTORS, path)):
        line = line.strip()
        if not line or line.startswith('#'):
            continue
        action, *words = line.split(' ')
        out.append((action, dict(w.split('=', 1) for w in words)))
    return out


def handshakes(steps, side):
    """The handshake messages a side's records carry, in order."""
    msgs = []
    for action, f in steps:
        if action == 'record' and f['content'] == 'handshake' and f['side'] == side:
            b = bytes.fromhex(f['payload'])
            while b:
                n = 4 + int.from_bytes(b[1:4], 'big')
                msgs.append(b[:n])
                b = b[n:]
    return msgs


def u8(n): return n.to_bytes(1, 'big')
def u16(n): return n.to_bytes(2, 'big')
def u24(n): return n.to_bytes(3, 'big')
def vec(w, b): return len(b).to_bytes(w, 'big') + b
def hs(t, body): return u8(t) + u24(len(body)) + body


def parse_exts(b):
    out = []
    while b:
        t, n = int.from_bytes(b[:2], 'big'), int.from_bytes(b[2:4], 'big')
        out.append((t, b[4:4 + n]))
        b = b[4 + n:]
    return out


def exts(es): return vec(2, b''.join(u16(t) + vec(2, d) for t, d in es))


def parse_sh(m):
    body = m[4:]
    sid_len = body[34]
    p = 35 + sid_len
    return dict(random=body[2:34], sid=body[35:p], suite=int.from_bytes(body[p:p + 2], 'big'),
                comp=body[p + 2], exts=parse_exts(body[p + 5:]))


def sh(random, sid, suite, comp, es):
    return hs(2, u16(0x0303) + random + vec(1, sid) + u16(suite) + u8(comp) + exts(es))


def parse_ch(m):
    body = m[4:]
    p = 34
    sid = body[p + 1:p + 1 + body[p]]
    p += 1 + body[p]
    n = int.from_bytes(body[p:p + 2], 'big')
    suites = body[p:p + 2 + n]
    p += 2 + n
    comp = body[p:p + 1 + body[p]]
    p += 1 + body[p]
    return dict(head=body[:34], sid=sid, suites=suites, comp=comp, exts=parse_exts(body[p + 2:]))


def ch(c, es): return hs(1, c['head'] + vec(1, c['sid']) + c['suites'] + c['comp'] + exts(es))


def replace(es, t, d): return [(t2, d if t2 == t else d2) for t2, d2 in es]
def drop(es, t): return [(t2, d2) for t2, d2 in es if t2 != t]


HRR_RANDOM = bytes.fromhex('cf21ad74e59a6111be1d8c021e65b891c2a211167abb8c5e079e09e2c8a8339c')
KEY_SHARE, SUPPORTED_VERSIONS, PRE_SHARED_KEY, ALPN, EARLY_DATA, COOKIE = 51, 43, 41, 16, 42, 44
SUPPORTED_GROUPS, SIGNATURE_ALGORITHMS = 10, 13

sec3 = trace('rfc8448/sec3-simple-1rtt.txt')
sec4 = trace('rfc8448/sec4-resumed-0rtt.txt')
c3, s3 = handshakes(sec3, 'client'), handshakes(sec3, 'server')
CH, SH, EE, CERT, CV, FIN = c3[0], s3[0], s3[1], s3[2], s3[3], s3[4]
NST = s3[5]
SH_P, CH_P = parse_sh(SH), parse_ch(CH)
files = {}


def line(f, action, **fields):
    files.setdefault(f, []).append(
        action + ''.join(f' {k}={v.hex() if isinstance(v, bytes) else v}' for k, v in fields.items()))


def comment(f, text): files.setdefault(f, []).append('# ' + text)


# --- codec.txt: section 3's syntax and section 4's messages; section 6: a message "which cannot be
# parsed according to the syntax" is decode_error, one "syntactically correct but semantically
# invalid" is illegal_parameter.
F = 'codec.txt'
comment(F, 'decode: a handshake message of type `type`, from RFC 8448 section 3 with one change.')
for t, m in [(1, CH), (2, SH), (8, EE), (11, CERT), (15, CV), (20, FIN), (4, NST)]:
    line(F, 'decode', type=t, msg=m, expect='ok')
line(F, 'decode', type=1, msg=CH[:-1], expect='decode_error')  # a field past the end
line(F, 'decode', type=1, msg=hs(1, CH[4:] + b'\0'), expect='decode_error')  # a trailing byte
line(F, 'decode', type=2, msg=SH[:3] + u8(SH[3] + 1) + SH[4:], expect='decode_error')  # length past the end
# Section 4.2.2: supported_groups is uint16 NamedGroup<2..2^16-1>, so an odd length is a syntax error.
odd = [(t, (vec(2, d[2:] + b'\0') if t == SUPPORTED_GROUPS else d)) for t, d in CH_P['exts']]
line(F, 'decode', type=1, msg=ch(CH_P, odd), expect='decode_error')
# Section 4.3: an extension "not specified for the message in which it appears" is
# illegal_parameter: ALPN in a ServerHello, key_share in EncryptedExtensions.
line(F, 'decode', type=2, msg=sh(SH_P['random'], SH_P['sid'], SH_P['suite'], 0,
                                 SH_P['exts'] + [(ALPN, vec(2, vec(1, b'h2')))]), expect='illegal_parameter')
line(F, 'decode', type=8, msg=hs(8, exts(parse_exts(EE[6:]) + [(KEY_SHARE, SH_P['exts'][0][1])])),
     expect='illegal_parameter')
# Section 4.3: "There MUST NOT be more than one extension of the same type in a given extension
# block"; a duplicate parses, so section 6 makes it illegal_parameter.
line(F, 'decode', type=2, msg=sh(SH_P['random'], SH_P['sid'], SH_P['suite'], 0,
                                 SH_P['exts'] + SH_P['exts'][:1]), expect='illegal_parameter')
# The same block with a truncated extension after the duplicate doesn't parse: decode_error.
dup_cut = b''.join(u16(t) + vec(2, d) for t, d in SH_P['exts'] + SH_P['exts'][:1]) + u16(0x1234) + u16(1)
line(F, 'decode', type=2, msg=hs(2, u16(0x0303) + SH_P['random'] + vec(1, SH_P['sid']) + u16(SH_P['suite']) + u8(0) + vec(2, dup_cut)),
     expect='decode_error')
# Section 4.3.11: pre_shared_key "MUST be the last extension in the ClientHello ... otherwise fail
# the handshake with an "illegal_parameter" alert".
c4 = handshakes(sec4, 'client')
CH4 = parse_ch(c4[0])
psk_first = [e for e in CH4['exts'] if e[0] == PRE_SHARED_KEY] + [e for e in CH4['exts'] if e[0] != PRE_SHARED_KEY]
line(F, 'decode', type=1, msg=ch(CH4, psk_first), expect='illegal_parameter')
line(F, 'decode', type=1, msg=c4[0], expect='ok')
# Section 4.5.3: verify_data is Hash.length bytes.
line(F, 'decode', type=20, msg=hs(20, FIN[4:-1]), expect='decode_error')
# Section 4.5.1: cert_data is opaque<1..2^24-1>.
line(F, 'decode', type=11, msg=hs(11, vec(1, b'') + vec(3, vec(3, b'') + vec(2, b''))), expect='decode_error')
# Section 4.5.1's entries come before the end of the message: key_share in a CertificateEntry is
# illegal_parameter even with a trailing byte, which alone is decode_error.
entry = vec(3, b'0') + vec(2, u16(KEY_SHARE) + vec(2, u16(0x001d) + vec(2, b'k')))
line(F, 'decode', type=11, msg=hs(11, vec(1, b'') + vec(3, entry) + b'\0'), expect='illegal_parameter')
line(F, 'decode', type=11, msg=hs(11, CERT[4:] + b'\0'), expect='decode_error')
# Section 4.4.2: CertificateRequest's extensions are Extension<0..2^16-1>, where RFC 8446 had a
# lower bound of 2 (RFC 9846 section 1.2), so a request with no extensions decodes; the handshake
# then refuses it for its missing signature_algorithms.
line(F, 'decode', type=13, msg=hs(13, vec(1, b'') + vec(2, b'')), expect='ok')
line(F, 'decode', type=13, msg=hs(13, vec(1, b'') + exts([(SIGNATURE_ALGORITHMS, vec(2, u16(0x0804)))])),
     expect='ok')
line(F, 'decode', type=13, msg=hs(13, vec(1, b'') + vec(2, b'') + b'\0'), expect='decode_error')
# Section 4.3's table lists server_name for CR, but RFC 9261 section 8.1's registry note limits that
# "CR" to a ClientCertificateRequest of a client-generated authenticator request, so a server's
# CertificateRequest that carries server_name is illegal_parameter.
line(F, 'decode', type=13,
     msg=hs(13, vec(1, b'') + exts([(SIGNATURE_ALGORITHMS, vec(2, u16(0x0804))), (0, b'')])),
     expect='illegal_parameter')
# Section 4.7.1: ticket is opaque<1..2^16-1>.
nst = NST[4:]
nonce_len = nst[8]
line(F, 'decode', type=4, msg=hs(4, nst[:9 + nonce_len] + vec(2, b'') + vec(2, b'')), expect='decode_error')
# Section 4.7.3: request_update other than 0 or 1 is illegal_parameter.
line(F, 'decode', type=24, msg=hs(24, u8(0)), expect='ok')
line(F, 'decode', type=24, msg=hs(24, u8(1)), expect='ok')
line(F, 'decode', type=24, msg=hs(24, u8(2)), expect='illegal_parameter')
line(F, 'decode', type=24, msg=hs(24, b''), expect='decode_error')
# The value is read before the end of the message, so a bad one with a trailing byte is
# illegal_parameter; a good one is decode_error.
line(F, 'decode', type=24, msg=hs(24, b'\2\0'), expect='illegal_parameter')
line(F, 'decode', type=24, msg=hs(24, b'\1\0'), expect='decode_error')

# --- server-hello.txt: the client's checks of ServerHello, HelloRetryRequest and EncryptedExtensions.
F = 'server-hello.txt'
r, sid, suite, es = SH_P['random'], SH_P['sid'], SH_P['suite'], SH_P['exts']
comment(F, 'server-hello: RFC 8448 section 3\'s ServerHello with one change, against its ClientHello.')
line(F, 'server-hello', client_hello=CH, server_hello=SH, expect='ok')
# Section 4.2.3: a legacy_session_id_echo "that does not match what it sent", a cipher suite
# "that was not offered", a legacy_compression_method other than 0: illegal_parameter.
line(F, 'server-hello', client_hello=CH, server_hello=sh(r, b'\x01', suite, 0, es), expect='illegal_parameter')
line(F, 'server-hello', client_hello=CH, server_hello=sh(r, sid, 0x1304, 0, es), expect='illegal_parameter')
line(F, 'server-hello', client_hello=CH, server_hello=sh(r, sid, suite, 1, es), expect='illegal_parameter')
# Section 4.3.1: a selected version "not offered by the client or ... prior to TLS 1.3":
# illegal_parameter.
line(F, 'server-hello', client_hello=CH, server_hello=sh(r, sid, suite, 0, replace(es, SUPPORTED_VERSIONS, u16(0x0303))),
     expect='illegal_parameter')
# Without supported_versions the server negotiated TLS 1.2: a TLS 1.3-only client refuses the
# version (protocol_version), unless the random carries section 4.2.3's downgrade sentinel, which
# is illegal_parameter.
no_sv = drop(es, SUPPORTED_VERSIONS)
line(F, 'server-hello', client_hello=CH, server_hello=sh(r, sid, suite, 0, no_sv), expect='protocol_version')
line(F, 'server-hello', client_hello=CH, server_hello=sh(r[:24] + b'DOWNGRD\x01', sid, suite, 0, no_sv),
     expect='illegal_parameter')
line(F, 'server-hello', client_hello=CH, server_hello=sh(r[:24] + b'DOWNGRD\x00', sid, suite, 0, no_sv),
     expect='illegal_parameter')
# Section 4.3.8: the server's share must be "in the same group as the KeyShareEntry value offered
# by the client": secp256r1 is in supported_groups but has no share.
ks = dict(es)[KEY_SHARE]
line(F, 'server-hello', client_hello=CH, server_hello=sh(r, sid, suite, 0, replace(es, KEY_SHARE, u16(0x0017) + ks[2:])),
     expect='illegal_parameter')
# Section 4.3: an extension the client did not offer is unsupported_extension.
line(F, 'server-hello', client_hello=CH, server_hello=sh(r, sid, suite, 0, es + [(0x1234, b'')]),
     expect='unsupported_extension')
line(F, 'server-hello', client_hello=CH, server_hello=sh(r, sid, suite, 0, es + [(PRE_SHARED_KEY, u16(0))]),
     expect='unsupported_extension')
# Neither key_share nor pre_shared_key: section 6.2's missing_extension.
line(F, 'server-hello', client_hello=CH, server_hello=sh(r, sid, suite, 0, drop(es, KEY_SHARE)),
     expect='missing_extension')
# Section 4.3.11: selected_identity out of range is illegal_parameter (section 4's ClientHello
# offers one identity).
s4 = handshakes(sec4, 'server')
SH4 = parse_sh(s4[0])
line(F, 'server-hello', client_hello=c4[0], server_hello=s4[0], expect='ok')
line(F, 'server-hello', client_hello=c4[0],
     server_hello=sh(SH4['random'], SH4['sid'], SH4['suite'], 0, replace(SH4['exts'], PRE_SHARED_KEY, u16(1))),
     expect='illegal_parameter')
# A HelloRetryRequest (section 4.2.4) against the first ClientHello: a group the client "provided
# in the "key_share" extension" or did not offer in supported_groups is illegal_parameter, and so
# is one that "would not result in any change in the ClientHello".
def hrr(es): return sh(HRR_RANDOM, sid, suite, 0, es)
sv = (SUPPORTED_VERSIONS, u16(0x0304))
line(F, 'hello-retry-request', client_hello=CH, hrr=hrr([sv, (KEY_SHARE, u16(0x0017))]), expect='ok')
line(F, 'hello-retry-request', client_hello=CH, hrr=hrr([sv, (KEY_SHARE, u16(0x001d))]), expect='illegal_parameter')
line(F, 'hello-retry-request', client_hello=CH, hrr=hrr([sv, (KEY_SHARE, u16(0x11ec))]), expect='illegal_parameter')
line(F, 'hello-retry-request', client_hello=CH, hrr=hrr([sv]), expect='illegal_parameter')
line(F, 'hello-retry-request', client_hello=CH, hrr=hrr([sv, (COOKIE, vec(2, b'c'))]), expect='ok')
line(F, 'hello-retry-request', client_hello=CH, hrr=hrr([sv, (KEY_SHARE, u16(0x0017)), (0x1234, b'')]),
     expect='unsupported_extension')
# EncryptedExtensions (sections 4.3 and 4.3.10): an unoffered extension is unsupported_extension;
# early_data needs the first PSK selected.
line(F, 'encrypted-extensions', client_hello=CH, ee=EE, expect='ok')
line(F, 'encrypted-extensions', client_hello=CH, ee=hs(8, exts(parse_exts(EE[6:]) + [(ALPN, vec(2, vec(1, b'h2')))])),
     expect='unsupported_extension')
ee_early = hs(8, exts([(EARLY_DATA, b'')]))
line(F, 'encrypted-extensions', client_hello=c4[0], ee=ee_early, selected_psk=0, expect='ok')
line(F, 'encrypted-extensions', client_hello=c4[0], ee=ee_early, expect='illegal_parameter')

# --- record.txt: sections 5.1 to 5.4.
F = 'record.txt'
comment(F, 'inner: section 5.4\'s scan of a decrypted TLSInnerPlaintext.')
line(F, 'inner', plaintext=bytes.fromhex('010203160000'), expect='ok', type=22, content=bytes.fromhex('010203'))
line(F, 'inner', plaintext=bytes.fromhex('17'), expect='ok', type=23, content=b'')
line(F, 'inner', plaintext=b'A' * 2**14 + b'\x17' + b'\0' * 200, expect='ok', type=23, content=b'A' * 2**14)
line(F, 'inner', plaintext=b'\0\0\0', expect='unexpected_message')
line(F, 'inner', plaintext=b'', expect='unexpected_message')
line(F, 'inner', plaintext=b'\x16', expect='unexpected_message')  # empty handshake
line(F, 'inner', plaintext=b'\x15\0', expect='unexpected_message')  # empty alert
line(F, 'inner', plaintext=b'\x01\x18', expect='unexpected_message')  # heartbeat: not TLS 1.3's
line(F, 'inner', plaintext=b'\x01\x14', expect='ok', type=20, content=b'\x01')
line(F, 'inner', plaintext=b'A' * (2**14 + 1) + b'\x17', expect='record_overflow')
comment(F, 'plaintext: section 5.1\'s TLSPlaintext checks.')
line(F, 'plaintext', record=bytes.fromhex('160303000401020304'), expect='ok')
line(F, 'plaintext', record=bytes.fromhex('160301000101'), expect='ok')
line(F, 'plaintext', record=b'\x16\x03\x03' + u16(2**14) + b'\0' * 2**14, expect='ok')
line(F, 'plaintext', record=b'\x16\x03\x03' + u16(2**14 + 1) + b'\0' * (2**14 + 1), expect='record_overflow')
line(F, 'plaintext', record=bytes.fromhex('1903030000'), expect='unexpected_message')
line(F, 'plaintext', record=bytes.fromhex('0003030000'), expect='unexpected_message')
line(F, 'plaintext', record=bytes.fromhex('1603'), expect='decode_error')
line(F, 'plaintext', record=bytes.fromhex('16030300050102'), expect='decode_error')
comment(F, 'deprotect: section 5.2 under RFC 8448 section 3\'s server handshake key and IV.')
keys = [f for a, f in sec3 if a == 'keys' and f['side'] == 'server' and f['direction'] == 'write'
        and f['purpose'] == 'handshake'][0]
prot = [f for a, f in sec3 if a == 'record' and f['side'] == 'server' and 'record' in f
        and f['record'].startswith('17')][0]
rec, payload = bytes.fromhex(prot['record']), bytes.fromhex(prot['payload'])
k = dict(suite=0x1301, key=bytes.fromhex(keys['key']), iv=bytes.fromhex(keys['iv']))
line(F, 'deprotect', **k, seq=0, record=rec, expect='ok', type=22, content=payload)
line(F, 'deprotect', **k, seq=1, record=rec, expect='bad_record_mac')
line(F, 'deprotect', **k, seq=0, record=rec[:-1] + bytes([rec[-1] ^ 1]), expect='bad_record_mac')
line(F, 'deprotect', **k, seq=0, record=rec[:5] + bytes([rec[5] ^ 1]) + rec[6:], expect='bad_record_mac')
line(F, 'deprotect', **k, seq=0, record=b'\x16' + rec[1:], expect='unexpected_message')
comment(F, 'Section 5.2\'s additional data is the received header, and Appendix E lets a receiver')
comment(F, 'ignore TLSCiphertext.legacy_record_version apart from it: a record sealed under 0x0301')
comment(F, 'deprotects, and a version rewritten after sealing, either way, fails the AEAD.')
# The 0x0301 record is ring's, from the same key and IV:
#   generator/target/release/tls-vectors-generator seal 0301 <key> <iv> 0 68656c6c6f17
legacy = bytes.fromhex('1703010016b19a5f0239c0cfb1a00481ad942fecf6cc5972f7b0cc')
line(F, 'deprotect', **k, seq=0, record=legacy, expect='ok', type=23, content=b'hello')
line(F, 'deprotect', **k, seq=0, record=legacy[:1] + b'\x03\x03' + legacy[3:], expect='bad_record_mac')
line(F, 'deprotect', **k, seq=0, record=rec[:1] + b'\x03\x01' + rec[3:], expect='bad_record_mac')
line(F, 'deprotect', **k, seq=0, record=b'\x17\x03\x03' + u16(2**14 + 256) + b'\0' * (2**14 + 256),
     expect='bad_record_mac')
line(F, 'deprotect', **k, seq=0, record=b'\x17\x03\x03' + u16(2**14 + 257) + b'\0' * (2**14 + 257),
     expect='record_overflow')
comment(F, 'After the record numbered 2^64 - 1 (section 5.3) no record can be deprotected, and section 6.2')
comment(F, 'uses bad_record_mac for all deprotection failures.')
line(F, 'deprotect', **k, seq=2**64, record=rec, expect='bad_record_mac')
comment(F, 'protect: section 5.2 with padding, deprotected again; over 2^14 + 1 inner bytes or a 65-bit')
comment(F, 'sequence number is refused.')
line(F, 'protect', **k, seq=0, type=23, content=b'hello', padding=7, expect='ok')
line(F, 'protect', **k, seq=2**64 - 1, type=22, content=b'\x14\x00\x00\x00', padding=0, expect='ok')
line(F, 'protect', **k, seq=2**64, type=22, content=b'\x14\x00\x00\x00', padding=0, expect='refused')
line(F, 'protect', **k, seq=5, type=23, content=b'B' * 2**14, padding=0, expect='ok')
line(F, 'protect', **k, seq=5, type=23, content=b'B' * 2**14, padding=1, expect='refused')
# Section 5.4: the inner plaintext, content plus type plus padding, is at most 2^14 + 1 bytes.
line(F, 'protect', **k, seq=5, type=21, content=b'\x01\x00', padding=2**14 - 2, expect='ok')
line(F, 'protect', **k, seq=5, type=21, content=b'\x01\x00', padding=2**14 - 1, expect='refused')

# --- key-share.txt: section 7.4's (EC)DHE checks and RFC 10024's hybrid checks.
F = 'key-share.txt'
comment(F, 'ecdhe: the client\'s shared secret from its private key and the server\'s share.')
cpriv = [f for a, f in sec3 if a == 'keypair' and f['side'] == 'client'][0]['private']
spub = [f for a, f in sec3 if a == 'keypair' and f['side'] == 'server'][0]['public']
ss = [f for a, f in sec3 if a == 'extract' and f['label'] == 'handshake'][0]['ikm']
line(F, 'ecdhe', group='x25519', private=cpriv, peer=spub, expect='ok', shared=ss)
# Section 7.4.2: "check whether the computed Diffie-Hellman shared secret is the all-zero value and
# abort if so": u = 0 and u = 1 give the all-zero value.
line(F, 'ecdhe', group='x25519', private=cpriv, peer=b'\0' * 32, expect='illegal_parameter')
line(F, 'ecdhe', group='x25519', private=cpriv, peer=b'\x01' + b'\0' * 31, expect='illegal_parameter')
line(F, 'ecdhe', group='x25519', private=cpriv, peer=bytes.fromhex(spub)[:31], expect='illegal_parameter')


def gen(name):
    steps = trace(f'generated/{name}')
    kp = {(f['side']): f for a, f in steps if a == 'keypair'}
    return kp['client'], kp['server']


for g, file, size in [('secp256r1', 'secp256r1-aes128gcm.txt', 32), ('secp384r1', 'secp384r1-aes256gcm.txt', 48)]:
    c, s = gen(file)
    peer = bytes.fromhex(s['public'])
    line(F, 'ecdhe', group=g, private=c['private'], peer=peer, expect='ok')
    # Section 4.3.8.2: the uncompressed point form only, and the point "MUST" pass the SEC 1
    # validation; a failure is illegal_parameter (section 4.3.8.2's peers and section 6).
    line(F, 'ecdhe', group=g, private=c['private'], peer=peer[:-1] + bytes([peer[-1] ^ 1]), expect='illegal_parameter')
    line(F, 'ecdhe', group=g, private=c['private'], peer=b'\x02' + peer[1:1 + size], expect='illegal_parameter')
    line(F, 'ecdhe', group=g, private=c['private'], peer=b'\x00', expect='illegal_parameter')
    line(F, 'ecdhe', group=g, private=c['private'], peer=b'\x04' + b'\xff' * (2 * size), expect='illegal_parameter')
    line(F, 'ecdhe', group=g, private=c['private'], peer=b'\x04' + b'\0' * (2 * size), expect='illegal_parameter')
comment(F, 'client-kex and server-kex: the hybrids of RFC 10024 section 4.')
for g, file, mlkem_first, ec_len, q_off in [
        ('X25519MLKEM768', 'X25519MLKEM768-aes128gcm.txt', True, 32, 0),
        ('SecP256r1MLKEM768', 'SecP256r1MLKEM768-aes128gcm.txt', False, 65, 65),
        ('SecP384r1MLKEM1024', 'SecP384r1MLKEM1024-aes128gcm.txt', False, 97, 97)]:
    c, s = gen(file)
    sshare, cshare = bytes.fromhex(s['public']), bytes.fromhex(c['public'])
    ck = dict(group=g, private=c['private'], seed=c['seed'])
    sk = dict(group=g, private=s['private'], randomness=s['randomness'])
    line(F, 'client-kex', **ck, server_share=sshare, expect='ok')
    # RFC 10024 section 4.2: "the client MUST check if the ciphertext length matches the selected
    # group and abort with an illegal_parameter alert if it fails".
    line(F, 'client-kex', **ck, server_share=sshare[:-1], expect='illegal_parameter')
    line(F, 'client-kex', **ck, server_share=sshare + b'\0', expect='illegal_parameter')
    # The ECDHE part follows the plain group's checks.
    bad_ec = b'\0' * 32 if g.startswith('X') else b'\x04' + b'\xff' * (ec_len - 1)
    bad = (sshare[:-32] + bad_ec) if mlkem_first else (bad_ec + sshare[ec_len:])
    line(F, 'client-kex', **ck, server_share=bad, expect='illegal_parameter')
    line(F, 'server-kex', **sk, client_share=cshare, expect='ok', server_share=sshare)
    # RFC 10024 section 4.2: "the server MUST perform the encapsulation key check described in
    # Section 7.2 of [NIST-FIPS-203] on the client's encapsulation key and abort with an
    # illegal_parameter alert if it fails": the first coefficient set to 4095, above q = 3329.
    ek_at = 0 if mlkem_first else ec_len
    bad_ek = cshare[:ek_at] + b'\xff' + bytes([cshare[ek_at + 1] | 0x0f]) + cshare[ek_at + 2:]
    line(F, 'server-kex', **sk, client_share=bad_ek, expect='illegal_parameter')
    line(F, 'server-kex', **sk, client_share=cshare[:-1], expect='illegal_parameter')

# --- key-schedule.txt: section 7.5's exporter at the lengths HKDF-Expand allows and refuses. The
# client's export takes key_length from its caller, so a length the schedule cannot produce is a
# refusal, not a panic.
F = 'key-schedule.txt'


def hkdf_expand(h, prk, info, n):
    """RFC 5869 section 2.3; None past its bound L <= 255*HashLen."""
    if n > 255 * h().digest_size:
        return None
    t, out, i = b'', b'', 1
    while len(out) < n:
        t = hmac.new(prk, t + info + bytes([i]), h).digest()
        out += t
        i += 1
    return out[:n]


def hkdf_label(n, label, context):
    """Section 7.1's HkdfLabel; None without an encoding."""
    full = b'tls13 ' + label
    if n > 0xffff or not 7 <= len(full) <= 255 or len(context) > 255:
        return None
    return u16(n) + vec(1, full) + vec(1, context)


def expand_label(h, secret, label, context, n):
    info = hkdf_label(n, label, context)
    return None if info is None else hkdf_expand(h, secret, info, n)


def exporter(h, secret, label, context, n):
    """Section 7.5: HKDF-Expand-Label(Derive-Secret(Secret, label, ""), "exporter",
    Hash(context_value), key_length)."""
    s = expand_label(h, secret, label, h(b'').digest(), h().digest_size)
    return None if s is None else expand_label(h, s, b'exporter', h(context).digest(), n)


EXPORTER_SECRETS = [
    # RFC 8448 section 3's exporter_master_secret (TLS_AES_128_GCM_SHA256).
    (0x1301, hashlib.sha256, bytes.fromhex(
        [f for a, f in trace('rfc8448/sec3-simple-1rtt.txt')
         if a == 'derive' and f['label'] == 'tls13_exp_master'][0]['expanded'])),
    # The generated secp384r1 trace's exporter secret (TLS_AES_256_GCM_SHA384).
    (0x1302, hashlib.sha384, bytes.fromhex(
        [f for a, f in trace('generated/secp384r1-aes256gcm.txt')
         if a == 'secret' and f['label'] == 'EXPORTER_SECRET'][0]['value'])),
]
# The generated trace's own exporter lines check this file's exporter.
for a, f in trace('generated/secp384r1-aes256gcm.txt'):
    if a == 'exporter':
        got = exporter(hashlib.sha384, EXPORTER_SECRETS[1][2], bytes.fromhex(f['label']),
                       bytes.fromhex(f.get('context', '')), int(f['length']))
        assert got.hex() == f['output'], 'the exporter differs from the generated trace'
comment(F, 'exporter: section 7.5; RFC 5869 section 2.3 bounds the length at 255*HashLen and '
        'section 7.1\'s uint16 at 65535.')
for suite, h, secret in EXPORTER_SECRETS:
    bound = 255 * h().digest_size
    for n, label, context in [(32, b'EXPORTER-refusals', b'context'), (bound, b'EXPORTER-refusals', b''),
                              (bound + 1, b'EXPORTER-refusals', b''), (65535, b'EXPORTER-refusals', b''),
                              (65536, b'EXPORTER-refusals', b''), (32, b'', b''), (32, b'x' * 250, b'')]:
        out = exporter(h, secret, label, context, n)
        fields = dict(suite=suite, secret=secret, label=label, context=context, length=n)
        if out is None:
            line(F, 'exporter', **fields, expect='refused')
        else:
            line(F, 'exporter', **fields, expect='ok', output=out)

# --- state-machine.txt: every client state against every event, from appendix A.1's diagram.
# A message that is not the next one the diagram allows is unexpected_message (section 6.2:
# "An inappropriate message (e.g., the wrong handshake message, premature Application Data,
# etc.) was received"), as is a second HelloRetryRequest (section 4.2.4).
F = 'state-machine.txt'
STATES = ['start', 'start-retried', 'wait-sh', 'wait-sh-retried', 'wait-ee', 'wait-ee-psk', 'wait-cert-cr',
          'wait-cert', 'wait-cv', 'wait-finished', 'connected']
EVENTS = ['send-client-hello', 'hello-retry-request', 'server-hello', 'server-hello-psk', 'encrypted-extensions',
          'certificate-request', 'certificate', 'certificate-verify', 'finished', 'new-session-ticket',
          'key-update', 'end-of-early-data', 'application-data']
NEXT = {
    ('start', 'send-client-hello'): 'wait-sh',
    ('start-retried', 'send-client-hello'): 'wait-sh-retried',
    ('wait-sh', 'hello-retry-request'): 'start-retried',
    ('wait-sh', 'server-hello'): 'wait-ee',
    ('wait-sh', 'server-hello-psk'): 'wait-ee-psk',
    ('wait-sh-retried', 'server-hello'): 'wait-ee',
    ('wait-sh-retried', 'server-hello-psk'): 'wait-ee-psk',
    ('wait-ee', 'encrypted-extensions'): 'wait-cert-cr',
    ('wait-ee-psk', 'encrypted-extensions'): 'wait-finished',
    ('wait-cert-cr', 'certificate-request'): 'wait-cert',
    ('wait-cert-cr', 'certificate'): 'wait-cv',
    ('wait-cert', 'certificate'): 'wait-cv',
    ('wait-cv', 'certificate-verify'): 'wait-finished',
    ('wait-finished', 'finished'): 'connected',
    ('connected', 'new-session-ticket'): 'connected',
    ('connected', 'key-update'): 'connected',
    ('connected', 'application-data'): 'connected',
}
comment(F, 'transition: appendix A.1 without and with post-handshake authentication (section 4.7.2).')
for pha in (0, 1):
    for st in STATES:
        for ev in EVENTS:
            nxt = NEXT.get((st, ev))
            if pha and (st, ev) == ('connected', 'certificate-request'):
                nxt = 'connected'
            line(F, 'transition', pha=pha, state=st, event=ev, expect=nxt or 'unexpected_message')

# Section 4.7.3 at the client's KeyUpdate limit, from RFC 8448 section 3's application traffic
# secrets: "sending implementations MUST NOT allow the epoch -- and hence the number of key
# updates -- to exceed 2^48-1", and a sender at the limit "SHOULD instead ignore the
# "update_requested" flag". The server's secret moves to its next generation (section 7.2) whatever
# the flag, and a request_update other than 0 or 1 is illegal_parameter.
MAX_KEY_UPDATES = 2**48 - 1


def ap_secret(label):
    return bytes.fromhex([f for a, f in sec3 if a == 'derive' and f['label'] == label][0]['expanded'])


def traffic_upd(secret): return expand_label(hashlib.sha256, secret, b'traffic upd', b'', 32)


CAP, SAP = ap_secret('tls13_c_ap_traffic'), ap_secret('tls13_s_ap_traffic')
comment(F, 'post-handshake: a KeyUpdate for a connected client that has sent `sent` KeyUpdates of its own;')
comment(F, 'answer=1 when it sends one back.')
for sent, update, answer in [(0, 1, 1), (0, 0, 0), (MAX_KEY_UPDATES - 1, 1, 1), (MAX_KEY_UPDATES, 1, 0),
                             (MAX_KEY_UPDATES, 0, 0)]:
    line(F, 'post-handshake', suite=0x1301, client_app=CAP, server_app=SAP, sent=sent, msg=hs(24, u8(update)),
         expect='ok', answer=answer, server_app_next=traffic_upd(SAP))
line(F, 'post-handshake', suite=0x1301, client_app=CAP, server_app=SAP, sent=MAX_KEY_UPDATES, msg=hs(24, u8(2)),
     expect='illegal_parameter')
comment(F, 'update-client: the client\'s own KeyUpdate moves its secret on; none is left after 2^48-1.')
for sent in [0, MAX_KEY_UPDATES - 1]:
    line(F, 'update-client', suite=0x1301, client_app=CAP, sent=sent, expect='ok', client_app_next=traffic_upd(CAP))
line(F, 'update-client', suite=0x1301, client_app=CAP, sent=MAX_KEY_UPDATES, expect='refused')

for name, lines in files.items():
    with open(os.path.join(HERE, name), 'w') as f:
        f.write(f'# {name}: written by make.py from the RFC 8448 and generated traces; each expected\n'
                '# verdict is set by hand in make.py, with the section that sets it.\n')
        f.write('\n'.join(lines) + '\n')
    print(name, sum(1 for l in lines if not l.startswith('#')))
