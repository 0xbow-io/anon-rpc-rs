# Security policy

## Supported versions

Security fixes go to the newest 0.1 release.

## Report a vulnerability

Report a vulnerability through GitHub's private vulnerability reporting: on the repository's **Security** tab, click **Report a vulnerability**. Do not open a public issue for it. Include the affected version, the frame that triggers the problem, and what it causes.

## Scope

These reports are in scope:

- Undefined behavior, or a read or write outside the decoder's memory, on any input.
- Memory use past the length the caller passes and 128 bytes more, plus the decoder's tables and a literals buffer of at most 32 KiB.
- A panic on any input.
- A frame that the decoder accepts and decodes to bytes other than those libzstd decodes it to, for a frame without a checksum.

These reports are out of scope:

- A frame whose checksum does not match its bytes, which the decoder does not verify.
- A frame that needs a dictionary, which the decoder refuses.
