// The glue's side of the wasm-abi crate (`libs/host-glue/crates/wasm-abi/src`): loading a module,
// passing arguments, reading results and thrown errors, the arrays Rust reads in windows, the
// host's entropy, and the start of a thread pool on Web Workers. A package ships this file beside
// its own glue module, which imports it.

const STATUS_OK = 0;
// `crypto.getRandomValues` fills at most this many bytes a call.
const RANDOM_CHUNK_BYTES = 65536;
const RANDOM_UNSUPPORTED = 1;
const RANDOM_FAILED = 2;
// wasm-bindgen's default stack for a thread it started.
const THREAD_STACK_BYTES = 2 * 1024 * 1024;
const THREAD_STACK_ALIGN = 16;
const THREAD_EVENT_KINDS = ['message', 'error', 'messageerror'];
const MAKE_TOO_MANY = 1;
const MAKE_ALREADY_MADE = 2;
const WASM_PAGE_BYTES = 65536;
const NO_WORDS = [];

// The length of `value` from the unit at `from` in UTF-8 as `TextEncoder` writes it, with U+FFFD
// for a lone surrogate.
function utf8Length(value, from) {
  let len = 0;
  for (let i = from; i < value.length; i += 1) {
    const unit = value.charCodeAt(i);
    if (unit < 0x80) {
      len += 1;
    } else if (unit < 0x800) {
      len += 2;
    } else if (unit >= 0xd800 && unit <= 0xdbff && i + 1 < value.length
      && value.charCodeAt(i + 1) >= 0xdc00 && value.charCodeAt(i + 1) <= 0xdfff) {
      len += 4;
      i += 1;
    } else {
      len += 3;
    }
  }
  return len;
}

// A byte or string argument is its address and length, two words.
function flatten(built) {
  const words = [];
  for (const word of built) {
    if (typeof word === 'number') words.push(word);
    else words.push(word[0], word[1]);
  }
  return words;
}

const encoder = new TextEncoder();
const decoder = new TextDecoder('utf-8', { ignoreBOM: true, fatal: true });

function field(value, name) {
  try {
    return Reflect.get(value, name);
  } catch {
    return undefined;
  }
}

function importsMemory(module) {
  return WebAssembly.Module.imports(module)
    .some((entry) => entry.module === 'env' && entry.name === 'memory' && entry.kind === 'memory');
}

async function compile(source) {
  if (source instanceof WebAssembly.Module) return source;
  if (typeof Response === 'function' && source instanceof Response) {
    const streams = source.headers.get('content-type')?.trim().toLowerCase() === 'application/wasm'
      && typeof WebAssembly.compileStreaming === 'function';
    return streams ? await WebAssembly.compileStreaming(source) : await WebAssembly.compile(await source.arrayBuffer());
  }
  return await WebAssembly.compile(source);
}

// wasm-bindgen's forms of `init`'s argument: `{ module_or_path, memory, thread }`, or the module
// or path alone.
function initOptions(input) {
  if (input !== null && typeof input === 'object' && Object.getPrototypeOf(input) === Object.prototype) return input;
  return { module_or_path: input };
}

function syncOptions(input) {
  if (input !== null && typeof input === 'object' && Object.getPrototypeOf(input) === Object.prototype) return input;
  return { module: input };
}

/**
 * One module's crossing: `label` prefixes the errors the glue itself throws, `numericCodes`
 * turns each thrown `code` into a number, and `initialBytes` and `maximumBytes` are the shared
 * memory a threaded build imports, as its link flags set them.
 */
export class WasmAbi {
  constructor({ label, numericCodes = false, initialBytes, maximumBytes }) {
    this.label = label;
    this.numericCodes = numericCodes;
    this.initialPages = Math.ceil(initialBytes / WASM_PAGE_BYTES);
    this.maximumPages = Math.ceil(maximumBytes / WASM_PAGE_BYTES);
    this.exports = undefined;
    this.module = undefined;
    this.memory = undefined;
    this.cachedView = null;
    this.shared = false;
    // The arrays Rust reads and writes in windows, by the number it holds them under.
    this.held = new Map();
    this.nextHeld = 1;
    // The arrays held for the call in progress, which the call releases when it returns.
    this.callHeld = [];
    // The buffers of the call being built, as address and length pairs, which a failed build frees.
    this.allocated = [];
    this.helpers = this.argumentHelpers();
    this.registry = typeof FinalizationRegistry === 'function'
      ? new FinalizationRegistry(({ free, handle }) => {
        try {
          this.exports?.[free](handle);
        } catch {
          // A collected object of a trapped instance has nothing left to free.
        }
      })
      : null;
  }

  // Growing unshared memory detaches the old view, so its length is the cheap check; shared memory
  // keeps the old buffer at its old length, so a threaded build compares buffers.
  view() {
    const view = this.cachedView;
    if (view === null || view.byteLength === 0 || (this.shared && view.buffer !== this.memory.buffer)) {
      this.cachedView = new Uint8Array(this.memory.buffer);
    }
    return this.cachedView;
  }

  // The helpers a call's `build` passes its arguments with, made once.
  argumentHelpers() {
    const alloc = (len) => {
      const ptr = this.exports.wasm_abi_alloc(len) >>> 0;
      if (ptr === 0 && len !== 0) throw new Error(`${this.label}: the module refused an argument buffer`);
      this.allocated.push(ptr, len);
      return ptr;
    };
    const pass = (bytes) => {
      const len = bytes.length >>> 0;
      const ptr = alloc(len);
      this.view().set(bytes, ptr);
      return [ptr, len];
    };
    return {
      bytes: pass,
      // A string can hold inputs, so it is encoded straight into the module's buffer where it can
      // be. The module wipes its copy when the export takes it.
      string: (value) => {
        if (this.shared) {
          // Some engines' `encodeInto` refuses a view of shared memory, so the text passes through
          // a copy, zeroed once the module holds it.
          const bytes = encoder.encode(value);
          try {
            return pass(bytes);
          } finally {
            bytes.fill(0);
          }
        }
        // An ASCII string fills a buffer of its own length. Any other stops `encodeInto` short: what
        // it wrote moves to a buffer of the exact length, and the module wipes the first as it
        // frees it.
        const at = this.allocated.length;
        const first = alloc(value.length);
        const { read, written } = encoder.encodeInto(value, this.view().subarray(first, first + value.length));
        if (read === value.length) return [first, value.length];
        const len = written + utf8Length(value, read);
        const ptr = alloc(len);
        const view = this.view();
        view.copyWithin(ptr, first, first + written);
        encoder.encodeInto(value.substring(read), view.subarray(ptr + written, ptr + len));
        this.allocated.splice(at, 2);
        this.exports.wasm_abi_free(first, value.length);
        return [ptr, len];
      },
      held: (array) => {
        if (!(array instanceof Uint8Array)) throw new TypeError(`${this.label}: expected a Uint8Array`);
        return this.hold(array);
      }
    };
  }

  hold(array) {
    const id = this.nextHeld;
    this.nextHeld = id >= 0x7fffffff ? 1 : id + 1;
    this.held.set(id, array);
    this.callHeld.push(id);
    return id;
  }

  hostImports() {
    return {
      wasm_abi: {
        bytes_len: (held) => (this.held.get(held)?.length ?? 0) >>> 0,
        bytes_read: (held, offset, ptr, len) => {
          const array = this.held.get(held);
          const start = offset >>> 0;
          const end = start + (len >>> 0);
          if (array === undefined || end > array.length) return 1;
          this.view().set(array.subarray(start, end), ptr >>> 0);
          return 0;
        },
        bytes_write: (held, offset, ptr, len) => {
          const array = this.held.get(held);
          const start = offset >>> 0;
          const from = ptr >>> 0;
          if (array === undefined || start + (len >>> 0) > array.length) return 1;
          array.set(this.view().subarray(from, from + (len >>> 0)), start);
          return 0;
        },
        bytes_new: (len) => {
          try {
            return this.hold(new Uint8Array(len >>> 0));
          } catch {
            return 0;
          }
        },
        random_fill: (ptr, len) => {
          const crypto = globalThis.crypto;
          if (typeof crypto?.getRandomValues !== 'function') return RANDOM_UNSUPPORTED;
          let at = ptr >>> 0;
          let left = len >>> 0;
          // A copy outside the module's memory, because `getRandomValues` refuses a view of
          // shared memory, zeroed after each chunk so the draw stays only in the module.
          const chunk = new Uint8Array(Math.min(left, RANDOM_CHUNK_BYTES));
          try {
            while (left > 0) {
              const part = chunk.subarray(0, Math.min(left, RANDOM_CHUNK_BYTES));
              crypto.getRandomValues(part);
              this.view().set(part, at);
              at += part.length;
              left -= part.length;
            }
            return 0;
          } catch {
            return RANDOM_FAILED;
          } finally {
            chunk.fill(0);
          }
        }
      }
    };
  }

  imports(module, memory) {
    const imports = this.hostImports();
    if (importsMemory(module)) {
      imports.env = {
        memory: memory ?? new WebAssembly.Memory({ initial: this.initialPages, maximum: this.maximumPages, shared: true })
      };
    }
    return imports;
  }

  finish(instance, module, imports, thread) {
    const exports = instance.exports;
    this.exports = exports;
    this.module = module;
    this.memory = imports.env?.memory ?? exports.memory;
    this.shared = !(this.memory.buffer instanceof ArrayBuffer);
    this.cachedView = null;
    this.held.clear();
    if (typeof exports.__wasm_init_tls === 'function') {
      if (thread === undefined) {
        exports.__wasm_init_tls(exports.wasm_abi_thread_alloc(exports.__tls_size.value, exports.__tls_align.value));
      } else {
        exports.__stack_pointer.value = thread.stack;
        exports.__wasm_init_tls(thread.tls);
      }
    }
    return exports;
  }

  /** wasm-bindgen's `init`: loads the module once, from `defaultUrl()` without a source. */
  async init(input, defaultUrl) {
    if (this.exports !== undefined) return this.exports;
    const options = initOptions(input);
    let source = options.module_or_path ?? defaultUrl();
    if (typeof source === 'string' || source instanceof URL || (typeof Request === 'function' && source instanceof Request)) {
      source = await fetch(source);
    }
    const module = await compile(await source);
    const imports = this.imports(module, options.memory);
    const instance = await WebAssembly.instantiate(module, imports);
    return this.finish(instance, module, imports, options.thread);
  }

  /** wasm-bindgen's `initSync`, from a module or its bytes. */
  initSync(input) {
    if (this.exports !== undefined) return this.exports;
    const options = syncOptions(input);
    const module = options.module instanceof WebAssembly.Module ? options.module : new WebAssembly.Module(options.module);
    const imports = this.imports(module, options.memory);
    const instance = new WebAssembly.Instance(module, imports);
    return this.finish(instance, module, imports, options.thread);
  }

  ready() {
    if (this.exports === undefined) throw new Error(`${this.label}: call init before using the module`);
    return this.exports;
  }

  /**
   * Calls the export `name` with the words `build` returns, given the helpers that pass bytes,
   * strings and held arrays, and returns its answer as `decode` (one of the decoders below)
   * reads it. Throws the export's error.
   */
  call(name, build, decode = this.nothing) {
    const exports = this.ready();
    let words = NO_WORDS;
    if (build !== undefined) {
      let built;
      try {
        built = build(this.helpers);
      } catch (error) {
        for (let i = 0; i < this.allocated.length; i += 2) exports.wasm_abi_free(this.allocated[i], this.allocated[i + 1]);
        this.allocated.length = 0;
        this.releaseHeld();
        throw error;
      }
      // The export now owns each buffer.
      const pairs = this.allocated.length !== 0;
      this.allocated.length = 0;
      words = pairs ? flatten(built) : built;
    }
    let status;
    try {
      status = exports[name](...words);
    } catch (error) {
      this.releaseHeld();
      throw error;
    }
    const ptr = exports.wasm_abi_result_ptr() >>> 0;
    const len = exports.wasm_abi_result_len() >>> 0;
    try {
      if (status !== STATUS_OK) throw this.thrown(this.view(), ptr, len);
      return decode.call(this, this.view(), ptr, len);
    } finally {
      exports.wasm_abi_result_release();
      this.releaseHeld();
    }
  }

  releaseHeld() {
    if (this.callHeld.length === 0) return;
    for (const id of this.callHeld) this.held.delete(id);
    this.callHeld.length = 0;
  }

  // `TextDecoder` refuses a view of shared memory, so a threaded build's text is copied first.
  text(view, ptr, len) {
    const bytes = this.shared ? view.slice(ptr, ptr + len) : view.subarray(ptr, ptr + len);
    return decoder.decode(bytes);
  }

  thrown(view, ptr, len) {
    const nul = view.subarray(ptr, ptr + len).indexOf(0);
    const code = nul < 0 ? '' : this.text(view, ptr, nul);
    const error = new Error(this.text(view, ptr + nul + 1, len - nul - 1));
    if (code !== '') error.code = this.numericCodes ? Number(code) : code;
    return error;
  }

  // The decoders `call` takes, one per answer type, each reading the result at `ptr`.
  nothing(_view, _ptr, _len) {
    return undefined;
  }

  string(view, ptr, len) {
    return this.text(view, ptr, len);
  }

  bytes(view, ptr, len) {
    return view.slice(ptr, ptr + len);
  }

  bool(view, ptr, _len) {
    return view[ptr] === 1;
  }

  u32(view, ptr, _len) {
    return (view[ptr] | (view[ptr + 1] << 8) | (view[ptr + 2] << 16) | (view[ptr + 3] << 24)) >>> 0;
  }

  // An array the module made on the glue's side, which leaves the glue's keeping.
  heldArray(view, ptr, len) {
    const id = this.u32(view, ptr, len);
    const array = this.held.get(id);
    this.held.delete(id);
    return array;
  }

  /** Frees the handle when JavaScript collects `object`, unless `free` runs first. */
  track(object, handle, free) {
    this.registry?.register(object, { free, handle }, object);
  }

  untrack(object) {
    this.registry?.unregister(object);
  }

  threadBlock() {
    const exports = this.exports;
    const stack = exports.wasm_abi_thread_alloc(THREAD_STACK_BYTES, THREAD_STACK_ALIGN) >>> 0;
    const tls = exports.wasm_abi_thread_alloc(exports.__tls_size.value, exports.__tls_align.value) >>> 0;
    return { stack: stack + THREAD_STACK_BYTES, tls };
  }

  /**
   * Makes the module's pool from the workers behind `ports`, and resolves once every one of them
   * is ready (the protocol is in `libs/parallelize/crates/parallelize/src/web.rs`). A worker
   * gets its stack and TLS block as `thread` in the start message, which it passes to `init`.
   */
  startThreads(ports, onProgress) {
    const exports = this.ready();
    if (typeof exports.wasm_abi_threads_make !== 'function') throw new Error(`${this.label}: this build has no thread pool`);
    const list = Array.from(ports);
    const made = exports.wasm_abi_threads_make(list.length + 1);
    if (made === MAKE_TOO_MANY) throw new Error('parallelize: too many threads');
    if (made === MAKE_ALREADY_MADE) throw new Error('parallelize: the pool is already made');
    return new Promise((resolve, reject) => {
      // Each port's place in the handshake, so a message out of turn counts for nothing.
      const stages = list.map(() => 'greeted');
      let pending = list.length;
      let settled = false;
      const listeners = [];
      const report = (data, index) => {
        if (typeof onProgress !== 'function') return;
        try {
          onProgress.call(null, data, index);
        } catch {
          // A progress callback's failure does not stop the start.
        }
      };
      const settle = (error) => {
        if (settled) return;
        settled = true;
        if (error === undefined) resolve();
        else reject(error);
        for (const [port, listener] of listeners.splice(0)) {
          for (const kind of THREAD_EVENT_KINDS) port.removeEventListener(kind, listener);
        }
      };
      const receive = (event, port, index) => {
        const data = field(event, 'data');
        const kind = field(data, 'type');
        if (kind === 'parallelize-hello') {
          if (stages[index - 1] !== 'greeted') return;
          stages[index - 1] = 'sent';
          try {
            port.postMessage({ type: 'parallelize-start', module: this.module, memory: this.memory, thread: this.threadBlock() });
          } catch (error) {
            settle(error);
          }
        } else if (kind === 'parallelize-ready') {
          if (stages[index - 1] !== 'sent') return;
          stages[index - 1] = 'ready';
          pending -= 1;
          report(data, index);
          if (pending === 0) settle();
        } else if (kind === 'parallelize-progress') {
          report(data, index);
        } else {
          const message = [field(data, 'message'), field(event, 'message')]
            .find((value) => typeof value === 'string') ?? 'the worker failed';
          settle(new Error(`parallelize: thread ${index}: ${message}`));
        }
      };
      if (list.length === 0) settle();
      list.forEach((port, at) => {
        if (settled) return;
        const index = at + 1;
        const listener = (event) => receive(event, port, index);
        try {
          for (const kind of THREAD_EVENT_KINDS) port.addEventListener(kind, listener);
          listeners.push([port, listener]);
          if (typeof port.start === 'function') port.start();
          port.postMessage({ type: 'parallelize-hello' });
        } catch (error) {
          settle(error);
        }
      });
    });
  }

  /** Runs the calling worker as one of the pool's threads. Never returns. */
  runThread() {
    const exports = this.ready();
    if (typeof exports.wasm_abi_thread_run !== 'function') throw new Error(`${this.label}: this build has no thread pool`);
    if (exports.wasm_abi_thread_run() !== 0) throw new Error('parallelize: the pool has no thread to run');
  }
}
