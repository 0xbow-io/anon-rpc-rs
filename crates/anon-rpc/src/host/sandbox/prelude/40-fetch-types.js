// The guest prelude, part 40: Headers, Response and URL. The parts are one script,
// joined in order by thread.rs; this one is not valid on its own.
  /* --- headers / response ------------------------------------------------ */

  class Headers {
    constructor(init) {
      Object.defineProperty(this, "_h", { value: [], enumerable: false });
      if (!init) return;
      if (Array.isArray(init)) for (const [k, v] of init) this.append(k, v);
      else if (typeof init.forEach === "function") init.forEach((v, k) => this.append(k, v));
      else for (const k of Object.keys(init)) this.append(k, init[k]);
    }
    append(k, v) {
      this._h.push([String(k).toLowerCase(), String(v)]);
    }
    set(k, v) {
      this.delete(k);
      this.append(k, v);
    }
    get(k) {
      const key = String(k).toLowerCase();
      const hits = this._h.filter((e) => e[0] === key).map((e) => e[1]);
      return hits.length ? hits.join(", ") : null;
    }
    has(k) {
      const key = String(k).toLowerCase();
      return this._h.some((e) => e[0] === key);
    }
    delete(k) {
      const key = String(k).toLowerCase();
      for (let i = this._h.length - 1; i >= 0; i--) if (this._h[i][0] === key) this._h.splice(i, 1);
    }
    forEach(fn, thisArg) {
      for (const [k, v] of this._h.slice()) fn.call(thisArg, v, k, this);
    }
    *entries() {
      for (const e of this._h.slice()) yield [e[0], e[1]];
    }
    *keys() {
      for (const e of this._h.slice()) yield e[0];
    }
    *values() {
      for (const e of this._h.slice()) yield e[1];
    }
    [Symbol.iterator]() {
      return this.entries();
    }
    toList() {
      return this._h.slice();
    }
  }

  // The response shape a granted `fetch` answers with. Not the full Fetch
  // Response (no clone, no formData) — the methods a worker uses on an RPC
  // response, plus the §9 fields.
  class Response {
    constructor(body, init = {}) {
      Object.defineProperty(this, "_body", { value: body, enumerable: false, writable: true });
      this.status = init.status === undefined ? 200 : init.status;
      this.statusText = init.statusText || "";
      this.headers = init.headers instanceof Headers ? init.headers : new Headers(init.headers);
      this.url = init.url || "";
      this.redirected = !!init.redirected;
      this.bodyUsed = false;
    }
    get ok() {
      return this.status >= 200 && this.status < 300;
    }
    get body() {
      const bytes = this._body;
      if (bytes === null || bytes === undefined) return null;
      if (typeof bytes.getReader === "function") return bytes;
      let sent = false;
      return new ReadableStream({
        pull(c) {
          if (sent) return c.close();
          sent = true;
          c.enqueue(bytes instanceof Uint8Array ? bytes : new Uint8Array(bytes));
        },
      });
    }
    async arrayBuffer() {
      this.bodyUsed = true;
      const b = await readAllBody(this._body);
      // A copy, so that the caller cannot reach past byteLength into a pooled
      // buffer the host handed us.
      return b.slice().buffer;
    }
    async bytes() {
      this.bodyUsed = true;
      return (await readAllBody(this._body)).slice();
    }
    async text() {
      this.bodyUsed = true;
      return new TextDecoder().decode(await readAllBody(this._body));
    }
    async json() {
      return JSON.parse(await this.text());
    }
  }

  /* --- URL --------------------------------------------------------------- */

  // Delegated to the host's WHATWG parser rather than reimplemented: URL
  // parsing is authority-free (it is string manipulation), and a worker that
  // builds an RPC endpoint from configuration needs the platform's exact
  // behaviour, punycode and all, not an approximation of it.
  class URL {
    constructor(input, base) {
      const parsed = hostParseUrl(String(input), base === undefined ? null : String(base));
      if (!parsed) throw new TypeError(`Invalid URL: ${String(input)}`);
      const p = JSON.parse(parsed);
      this.href = p.href;
      this.protocol = p.protocol;
      this.username = p.username;
      this.password = p.password;
      this.host = p.host;
      this.hostname = p.hostname;
      this.port = p.port;
      this.pathname = p.pathname;
      this.hash = p.hash;
      this.origin = p.origin;
      Object.defineProperty(this, "searchParams", {
        value: new URLSearchParams(p.search),
        enumerable: true,
      });
      this.search = p.search;
    }
    toString() {
      return this.href;
    }
    toJSON() {
      return this.href;
    }
  }

  class URLSearchParams {
    constructor(init) {
      Object.defineProperty(this, "_p", { value: [], enumerable: false });
      if (!init) return;
      if (typeof init === "string") {
        for (const pair of init.replace(/^\?/, "").split("&")) {
          if (!pair) continue;
          const i = pair.indexOf("=");
          const k = i < 0 ? pair : pair.slice(0, i);
          const v = i < 0 ? "" : pair.slice(i + 1);
          this._p.push([dec(k), dec(v)]);
        }
      } else if (Array.isArray(init)) {
        for (const [k, v] of init) this._p.push([String(k), String(v)]);
      } else {
        for (const k of Object.keys(init)) this._p.push([k, String(init[k])]);
      }
    }
    append(k, v) {
      this._p.push([String(k), String(v)]);
    }
    set(k, v) {
      this.delete(k);
      this.append(k, v);
    }
    get(k) {
      const hit = this._p.find((e) => e[0] === String(k));
      return hit ? hit[1] : null;
    }
    getAll(k) {
      return this._p.filter((e) => e[0] === String(k)).map((e) => e[1]);
    }
    has(k) {
      return this._p.some((e) => e[0] === String(k));
    }
    delete(k) {
      for (let i = this._p.length - 1; i >= 0; i--) if (this._p[i][0] === String(k)) this._p.splice(i, 1);
    }
    forEach(fn, thisArg) {
      for (const [k, v] of this._p.slice()) fn.call(thisArg, v, k, this);
    }
    *entries() {
      for (const e of this._p.slice()) yield [e[0], e[1]];
    }
    [Symbol.iterator]() {
      return this.entries();
    }
    toString() {
      return this._p.map(([k, v]) => `${enc(k)}=${enc(v)}`).join("&");
    }
  }

  const dec = (s) => {
    try {
      return decodeURIComponent(s.replace(/\+/g, " "));
    } catch {
      return s;
    }
  };
  const enc = (s) => encodeURIComponent(s).replace(/%20/g, "+");

