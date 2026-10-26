// The guest prelude, part 10: text encoding. The parts are one script,
// joined in order by thread.rs; this one is not valid on its own.
  /* --- text encoding ----------------------------------------------------- */

  class TextEncoder {
    get encoding() {
      return "utf-8";
    }
    encode(input) {
      const s = String(input === undefined ? "" : input);
      const out = [];
      for (let i = 0; i < s.length; i++) {
        let c = s.charCodeAt(i);
        // Combine a surrogate pair into one code point; a lone surrogate
        // becomes U+FFFD, which is what the platform does.
        if (c >= 0xd800 && c <= 0xdbff) {
          const next = i + 1 < s.length ? s.charCodeAt(i + 1) : 0;
          if (next >= 0xdc00 && next <= 0xdfff) {
            c = 0x10000 + ((c - 0xd800) << 10) + (next - 0xdc00);
            i++;
          } else {
            c = 0xfffd;
          }
        } else if (c >= 0xdc00 && c <= 0xdfff) {
          c = 0xfffd;
        }
        if (c < 0x80) out.push(c);
        else if (c < 0x800) out.push(0xc0 | (c >> 6), 0x80 | (c & 0x3f));
        else if (c < 0x10000) out.push(0xe0 | (c >> 12), 0x80 | ((c >> 6) & 0x3f), 0x80 | (c & 0x3f));
        else
          out.push(
            0xf0 | (c >> 18),
            0x80 | ((c >> 12) & 0x3f),
            0x80 | ((c >> 6) & 0x3f),
            0x80 | (c & 0x3f),
          );
      }
      return new Uint8Array(out);
    }
    encodeInto(source, dest) {
      const bytes = this.encode(source);
      const n = Math.min(bytes.length, dest.length);
      dest.set(bytes.subarray(0, n));
      return { read: source.length, written: n };
    }
  }

  class TextDecoder {
    constructor(label, opts) {
      const enc = String(label || "utf-8").toLowerCase();
      if (enc !== "utf-8" && enc !== "utf8" && enc !== "unicode-1-1-utf-8") {
        // Better a clear error than silently mis-decoding: this platform is
        // UTF-8 only, and a worker asking for latin1 should find out.
        throw new RangeError(`TextDecoder: only utf-8 is supported here (got ${label})`);
      }
      this.fatal = !!(opts && opts.fatal);
      this.ignoreBOM = !!(opts && opts.ignoreBOM);
    }
    get encoding() {
      return "utf-8";
    }
    decode(input) {
      if (input === undefined) return "";
      const b =
        input instanceof Uint8Array
          ? input
          : input instanceof ArrayBuffer
            ? new Uint8Array(input)
            : new Uint8Array(input.buffer, input.byteOffset, input.byteLength);
      let out = "";
      let i = 0;
      // Built in chunks: string += in a tight loop over a megabyte body is the
      // difference between milliseconds and seconds in QuickJS.
      let parts = [];
      while (i < b.length) {
        const c = b[i];
        let cp;
        let len;
        if (c < 0x80) {
          cp = c;
          len = 1;
        } else if ((c & 0xe0) === 0xc0) {
          cp = c & 0x1f;
          len = 2;
        } else if ((c & 0xf0) === 0xe0) {
          cp = c & 0x0f;
          len = 3;
        } else if ((c & 0xf8) === 0xf0) {
          cp = c & 0x07;
          len = 4;
        } else {
          cp = 0xfffd;
          len = 1;
        }
        if (len > 1) {
          if (i + len > b.length) {
            cp = 0xfffd;
            len = b.length - i;
          } else {
            let ok = true;
            for (let k = 1; k < len; k++) {
              if ((b[i + k] & 0xc0) !== 0x80) {
                ok = false;
                break;
              }
              cp = (cp << 6) | (b[i + k] & 0x3f);
            }
            if (!ok) {
              cp = 0xfffd;
              len = 1;
            }
          }
        }
        if (cp === 0xfffd && this.fatal) throw new TypeError("TextDecoder: invalid UTF-8");
        if (cp > 0xffff) {
          cp -= 0x10000;
          parts.push(String.fromCharCode(0xd800 + (cp >> 10), 0xdc00 + (cp & 0x3ff)));
        } else {
          parts.push(String.fromCharCode(cp));
        }
        i += len;
        if (parts.length >= 4096) {
          out += parts.join("");
          parts = [];
        }
      }
      out += parts.join("");
      if (!this.ignoreBOM && out.charCodeAt(0) === 0xfeff) out = out.slice(1);
      return out;
    }
  }

