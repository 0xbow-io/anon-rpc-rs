package anonrpc

import android.content.Context
import anonrpc.generated.Native
import java.io.Closeable
import java.io.File
import kotlinx.coroutines.CoroutineScope
import kotlinx.coroutines.Dispatchers
import kotlinx.coroutines.Job
import kotlinx.coroutines.SupervisorJob
import kotlinx.coroutines.cancel
import kotlinx.coroutines.flow.Flow
import kotlinx.coroutines.launch
import okhttp3.OkHttpClient

/**
 * An anon-rpc worker's `fetch` for Kotlin applications, backed by the Rust
 * `anon-rpc` crate: Tor-anonymized from [tor], or served by a sandboxed
 * worker bundle from the address or bundle constructors.
 *
 * Each Tor worker is its own isolation group: its requests never share a Tor
 * circuit or an HTTP connection with another worker's.
 */
class AnonRpcWorker internal constructor(
    private val handle: Long,
    /** The RPC provider of a worker started from its specifier, or 0. */
    private val provider: Long = 0,
    /** The pool of a pool's group, which the group keeps open. */
    @Suppress("unused") private val pool: WorkerPool? = null,
) : Closeable {
    /** Streamed request bodies still being sent. */
    private val uploads = CoroutineScope(SupervisorJob() + Dispatchers.Default)

    internal constructor(created: LongArray) : this(created[0], created[1])

    private constructor(start: Start.Specifier) : this(createSpecifier(start.init, start.rpcProvider))

    private constructor(start: Start.Bundle) : this(createBundle(start.init, start.bundle))

    /**
     * How a replacing worker or a [WorkerPool] starts each worker: the
     * options of one of [AnonRpcWorker]'s constructors.
     */
    sealed class Start {
        /** As [tor]. */
        class Tor(val config: TorConfig) : Start()

        /** As [direct]: for tests only. */
        object Direct : Start()

        /** As the address constructors; every worker reads its specifier through [rpcProvider]. */
        class Specifier private constructor(internal val init: SpecifierInit, internal val rpcProvider: RpcProvider) : Start() {
            @JvmOverloads
            constructor(
                address: String,
                rpcProvider: RpcProvider,
                storageDir: File,
                config: AnonRpcValue? = null,
                allowPrivateNetworks: Boolean = false,
                specifierChainId: Long? = null,
                expectedWorkerHash: String? = null,
            ) : this(
                SpecifierInit(
                    address,
                    config,
                    specifierChainId = specifierChainId,
                    expectedWorkerHash = expectedWorkerHash,
                    storageDir = storageDir.path,
                    allowPrivateNetworks = allowPrivateNetworks,
                ),
                rpcProvider,
            )

            /** With storage where the library keeps it under the app's no-backup directory. */
            @JvmOverloads
            constructor(
                context: Context,
                address: String,
                rpcProvider: RpcProvider,
                config: AnonRpcValue? = null,
                allowPrivateNetworks: Boolean = false,
                specifierChainId: Long? = null,
                expectedWorkerHash: String? = null,
            ) : this(
                SpecifierInit(
                    address,
                    config,
                    specifierChainId = specifierChainId,
                    expectedWorkerHash = expectedWorkerHash,
                    dataRoot = dataRoot(context),
                    allowPrivateNetworks = allowPrivateNetworks,
                ),
                rpcProvider,
            )
        }

        /** As the bundle constructors. */
        class Bundle private constructor(internal val init: WorkerSettings, internal val bundle: ByteArray) : Start() {
            @JvmOverloads
            constructor(
                bundle: ByteArray,
                storageDir: File,
                config: AnonRpcValue? = null,
                allowPrivateNetworks: Boolean = false,
            ) : this(WorkerSettings(config, storageDir.path, allowPrivateNetworks = allowPrivateNetworks), bundle)

            /** With storage where the library keeps it under the app's no-backup directory. */
            @JvmOverloads
            constructor(
                context: Context,
                bundle: ByteArray,
                config: AnonRpcValue? = null,
                allowPrivateNetworks: Boolean = false,
            ) : this(WorkerSettings(config, dataRoot = dataRoot(context), allowPrivateNetworks = allowPrivateNetworks), bundle)
        }

        /** The start document, the bundle bytes, and the provider a specifier start reads through. */
        internal fun wire(): Triple<WorkerStart, ByteArray?, RpcProvider?> = when (this) {
            is Tor -> Triple(WorkerStart(tor = config.init), null, null)
            is Direct -> Triple(WorkerStart(direct = true), null, null)
            is Specifier -> Triple(WorkerStart(specifier = init), null, rpcProvider)
            is Bundle -> Triple(WorkerStart(bundle = init), bundle, null)
        }
    }

    /**
     * Start a worker from its specifier contract and return at once, as the
     * JavaScript `new AnonRpcWorker({ address, preExisting: { rpcProvider } })`
     * does. The worker reads the contract's `workerHash()` and
     * `workerResolvers()` through [rpcProvider], fetches the bundle from the
     * first resolver that serves bytes with that hash, and runs it in a
     * sandbox; `ready` fails if none does. [config] reaches the worker as
     * `anonRpcWorker.config`. Its own `fetch` refuses loopback and private
     * networks unless [allowPrivateNetworks] is set. When [specifierChainId]
     * is set, the worker first asks [rpcProvider] for `eth_chainId`, and
     * `ready` fails with `protocol-error` on any chain but the one the
     * specifier is published on. When [expectedWorkerHash] (`0x` and 64 hex
     * digits) is set, `ready` fails with `protocol-error`, before any bundle
     * is fetched, when the specifier pins another hash. Throws `unsupported`
     * for a malformed address, config or hash.
     */
    @JvmOverloads
    constructor(
        address: String,
        rpcProvider: RpcProvider,
        storageDir: File,
        config: AnonRpcValue? = null,
        allowPrivateNetworks: Boolean = false,
        specifierChainId: Long? = null,
        expectedWorkerHash: String? = null,
    ) : this(
        Start.Specifier(address, rpcProvider, storageDir, config, allowPrivateNetworks, specifierChainId, expectedWorkerHash),
    )

    /** The address constructor, with storage where the library keeps it under the app's no-backup directory. */
    @JvmOverloads
    constructor(
        context: Context,
        address: String,
        rpcProvider: RpcProvider,
        config: AnonRpcValue? = null,
        allowPrivateNetworks: Boolean = false,
        specifierChainId: Long? = null,
        expectedWorkerHash: String? = null,
    ) : this(
        Start.Specifier(context, address, rpcProvider, config, allowPrivateNetworks, specifierChainId, expectedWorkerHash),
    )

    /**
     * Start a worker from [bundle], whose keccak256 hash is its identity, and
     * return at once. The options are those of the address constructor.
     */
    @JvmOverloads
    constructor(
        bundle: ByteArray,
        storageDir: File,
        config: AnonRpcValue? = null,
        allowPrivateNetworks: Boolean = false,
    ) : this(Start.Bundle(bundle, storageDir, config, allowPrivateNetworks))

    /** The bundle constructor, with storage where the library keeps it under the app's no-backup directory. */
    @JvmOverloads
    constructor(
        context: Context,
        bundle: ByteArray,
        config: AnonRpcValue? = null,
        allowPrivateNetworks: Boolean = false,
    ) : this(Start.Bundle(context, bundle, config, allowPrivateNetworks))

    companion object {
        /** Start a worker over a native Tor client and begin bootstrapping in the background. Returns at once. */
        @JvmStatic
        fun tor(config: TorConfig): AnonRpcWorker = tor(config.init)

        /** [tor] from its wire document. */
        @AnonRpcWireApi
        @JvmStatic
        fun tor(init: TorInit): AnonRpcWorker {
            val out = LongArray(1)
            val error = arrayOfNulls<ByteArray>(1)
            checkStatus(Native.workerTor(init.toWire(), out, error), error)
            return AnonRpcWorker(out[0])
        }

        /**
         * Start a worker that sends every request straight from this device,
         * without Tor, as the Rust crate's `AnonRpcWorker::direct_for_tests`
         * does. It is for tests: run your code against local servers without
         * bootstrapping Tor. Its requests reach loopback and private networks,
         * and it anonymizes nothing.
         */
        @JvmStatic
        fun direct(): AnonRpcWorker {
            val out = LongArray(1)
            val error = arrayOfNulls<ByteArray>(1)
            checkStatus(Native.workerDirect(out, error), error)
            return AnonRpcWorker(out[0])
        }

        /** The address constructor from its wire document, reading the specifier through [rpcProvider]. */
        @AnonRpcWireApi
        @JvmStatic
        fun specifier(init: SpecifierInit, rpcProvider: RpcProvider): AnonRpcWorker =
            AnonRpcWorker(createSpecifier(init, rpcProvider))

        /** The bundle constructor from its wire document and the bundle bytes. */
        @AnonRpcWireApi
        @JvmStatic
        fun bundle(init: WorkerSettings, bundle: ByteArray): AnonRpcWorker = AnonRpcWorker(createBundle(init, bundle))

        /**
         * A worker that starts a worker as [start] says at its first call, and
         * starts a new one when that worker has failed or its route stops
         * carrying calls, as the anon-rpc specification's `ReplacingWorker`
         * does (§5.1). Returns at once.
         *
         * Among calls without an `anonOptions.isolationKey`, a worker is
         * replaced when a call has failed or timed out with none answering
         * since (the second such call, once one has answered), and either no
         * call to another host is still waiting or the call timed out with no
         * call answering meanwhile. A call under a key counts for nothing
         * unless the worker has failed. Replacing closes the old worker, which fails the calls
         * still on it with `closed`. A call not done [callTimeoutMillis]
         * after the worker is ready fails with `timeout`, its response body
         * included. A worker not ready within [readyTimeoutMillis] is closed,
         * and the next call starts another. No call is sent twice.
         * When the bundle hash of a
         * specifier start is refused, no other worker starts and every call
         * fails with that error until [close]. [acceptLog] throws
         * `unsupported`. Throws `unsupported` for a malformed start or a
         * negative deadline.
         */
        @JvmStatic
        @JvmOverloads
        fun replacing(start: Start, callTimeoutMillis: Long? = null, readyTimeoutMillis: Long? = null): AnonRpcWorker {
            val (wire, bundle, rpcProvider) = start.wire()
            val init = ReplacingInit(wire, callTimeoutMillis?.toDouble(), readyTimeoutMillis?.toDouble())
            return replacing(init, bundle, rpcProvider)
        }

        /**
         * [replacing] from its wire document, the bytes of a bundle start, and
         * the provider a specifier start reads through.
         */
        @AnonRpcWireApi
        @JvmStatic
        fun replacing(init: ReplacingInit, bundle: ByteArray?, rpcProvider: RpcProvider?): AnonRpcWorker {
            val out = LongArray(2)
            val error = arrayOfNulls<ByteArray>(1)
            checkStatus(Native.workerReplacing(bundle, init.toWire(), out, error), error)
            if (rpcProvider != null && out[1] != 0L) serve(rpcProvider, out[1])
            return AnonRpcWorker(out)
        }

        /**
         * The data root of an app on this device: its no-backup directory,
         * under which the library places its own directories.
         */
        internal fun dataRoot(context: Context): String = context.noBackupFilesDir.path

        /** The cache root of an app on this device: its cache directory. */
        internal fun cacheRoot(context: Context): String = context.cacheDir.path

        private fun createSpecifier(init: SpecifierInit, rpcProvider: RpcProvider): LongArray {
            val out = LongArray(2)
            val error = arrayOfNulls<ByteArray>(1)
            checkStatus(Native.workerNew(init.toWire(), out, error), error)
            serve(rpcProvider, out[1])
            return out
        }

        private fun createBundle(init: WorkerSettings, bundle: ByteArray): LongArray {
            val out = LongArray(2)
            val error = arrayOfNulls<ByteArray>(1)
            checkStatus(Native.workerFromBundle(bundle, init.toWire(), out, error), error)
            return out
        }
    }

    /** Wait until the worker is ready for traffic. After a failure every caller receives the same error. */
    suspend fun ready() {
        runOperation { Native.workerReady(handle, it) }
    }

    /**
     * Send [request] over Tor and return once the response headers arrive, with
     * a body that streams the rest. Cancelling the coroutine cancels the transfer.
     */
    suspend fun fetch(request: AnonRpcRequest, redirect: Redirect = Redirect.FOLLOW): AnonRpcResponse {
        val body = request.body
        val started = when (body) {
            null -> start(request.method, request.url, request.headers, redirect, Native.BODY_NONE, null, request.fields)
            is AnonRpcRequest.Body.Bytes ->
                start(request.method, request.url, request.headers, redirect, Native.BODY_BYTES, body.bytes, request.fields)
            is AnonRpcRequest.Body.Stream ->
                start(request.method, request.url, request.headers, redirect, Native.BODY_STREAM, null, request.fields)
        }
        val upload = (body as? AnonRpcRequest.Body.Stream)?.let { upload(it.chunks, started.requestBody) }
        try {
            val json = blocking(
                cancel = { Native.operationCancel(started.operation) },
                release = { json -> Native.bodyFree(ResponseHead.fromWire(json).body) },
            ) { waitFor(started.operation) }
            return AnonRpcResponse.parse(json, this)
        } catch (error: Throwable) {
            upload?.cancel()
            throw error
        } finally {
            Native.operationFree(started.operation)
        }
    }

    /**
     * A fetch whose request and response cross whole, as wire JSON: [request]
     * is a `BufferedRequest`, and the result a `BufferedResponse` with its
     * body in base64. For a host that cannot stream, such as the React Native
     * module; the library validates and decodes the request.
     */
    @AnonRpcWireApi
    suspend fun fetchBuffered(request: String): String {
        val error = arrayOfNulls<ByteArray>(1)
        val json = runOperation { out ->
            Native.workerFetchBuffered(handle, request.toByteArray(), out, error).also { checkStatus(it, error) }
        }
        return json.decodeToString()
    }

    /**
     * The next log entry, waiting for one if none is retained. Cancelling the
     * coroutine consumes no entry. After the worker fails or closes, retained
     * entries are still delivered; then this throws.
     */
    suspend fun acceptLog(): LogEntry = LogEntry.fromWire(runOperation { Native.workerAcceptLog(handle, it) })

    /**
     * Close the worker: no new fetches are admitted, and in-flight fetches and
     * unread response bodies fail with `closed`. Closing twice has no further effect.
     */
    override fun close() {
        Native.workerClose(handle)
        uploads.cancel()
    }

    /**
     * An OkHttp client that sends every call through this worker. Redirects
     * are followed unless a request's [Redirect] tag says otherwise; OkHttp's
     * redirect, retry, cookie, cache and connection settings do not apply.
     */
    fun okHttpClient(): OkHttpClient = workerClient(this)

    protected fun finalize() {
        Native.workerFree(handle)
        if (provider != 0L) Native.providerFree(provider)
    }

    internal class Started(val operation: Long, val requestBody: Long)

    /** Start a fetch with a body of [kind]; the caller writes a streamed body. */
    internal fun start(
        method: String,
        url: String,
        headers: List<Pair<String, String>>,
        redirect: Redirect,
        kind: Int,
        bytes: ByteArray?,
        fields: List<Pair<String, AnonRpcValue>> = emptyList(),
    ): Started {
        val head = RequestHead(method, url, headers, redirect, fields.takeIf { it.isNotEmpty() }?.let(AnonRpcValue::Map))
            .toWire()
        val out = LongArray(2)
        val error = arrayOfNulls<ByteArray>(1)
        checkStatus(Native.workerFetch(handle, head, kind, bytes, out, error), error)
        return Started(operation = out[0], requestBody = out[1])
    }

    /**
     * Send [chunks] as the request body [requestBody], then free it, even when
     * the worker closed before the upload started.
     */
    private fun upload(chunks: Flow<ByteArray>, requestBody: Long): Job = uploads.launch {
        try {
            chunks.collect { chunk ->
                blocking(cancel = {}) { writeRequestBody(requestBody, chunk, 0, chunk.size) }
            }
            Native.requestBodyFinish(requestBody)
        } catch (_: Throwable) {
            // The fetch reports the failure: an unfinished body fails it.
        }
    }.apply { invokeOnCompletion { Native.requestBodyFree(requestBody) } }
}

/** Block until the request takes [length] bytes of [data] from [offset]. */
internal fun writeRequestBody(requestBody: Long, data: ByteArray, offset: Int, length: Int) {
    val error = arrayOfNulls<ByteArray>(1)
    checkStatus(Native.requestBodyWrite(requestBody, data, offset, length, error), error)
}

/**
 * This start under the app's roots on this device, where the library places
 * each directory the start names none for: data in the no-backup directory,
 * Tor's cache in the cache directory, as the [Context] constructors place
 * them.
 */
@AnonRpcWireApi
fun WorkerStart.withAppRoots(context: Context): WorkerStart {
    val data = AnonRpcWorker.dataRoot(context)
    return copy(
        tor = tor?.let { it.copy(dataRoot = it.dataRoot ?: data, cacheRoot = it.cacheRoot ?: AnonRpcWorker.cacheRoot(context)) },
        specifier = specifier?.let { it.copy(dataRoot = it.dataRoot ?: data) },
        bundle = bundle?.let { it.copy(dataRoot = it.dataRoot ?: data) },
    )
}
