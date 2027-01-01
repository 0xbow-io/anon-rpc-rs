package anonrpc

import android.content.Context
import anonrpc.generated.Native
import java.io.Closeable
import kotlinx.coroutines.CoroutineScope
import kotlinx.coroutines.Dispatchers
import kotlinx.coroutines.Job
import kotlinx.coroutines.SupervisorJob
import kotlinx.coroutines.cancel
import kotlinx.coroutines.flow.Flow
import kotlinx.coroutines.launch

/**
 * An anon-rpc worker's `fetch` for Kotlin applications, backed by the Rust
 * `anon-rpc` crate: sent over Tor from [tor], over Nym from [nym],
 * over the Nox demo network from [nox], or straight from the device by [direct],
 * for tests.
 *
 * Each Tor worker is its own isolation group: its requests never share a Tor
 * circuit or an HTTP connection with another worker's.
 */
class AnonRpcWorker internal constructor(
    private val handle: Long,
    /** The pool of a pool's group, which the group keeps open. */
    @Suppress("unused") private val pool: WorkerPool? = null,
) : Closeable {
    /** Streamed request bodies still being sent. */
    private val uploads = CoroutineScope(SupervisorJob() + Dispatchers.Default)

    /**
     * How a replacing worker or a [WorkerPool] starts each worker: the
     * options of one of [AnonRpcWorker]'s constructors.
     */
    sealed class Start {
        /** As [tor]. */
        class Tor(val config: TorConfig) : Start()

        /** As [nym]. */
        class Nym(val config: NymConfig) : Start()

        /** As [nox], over a demo network. */
        class Nox(val config: NoxConfig) : Start()

        /** As [direct]: for tests only. */
        object Direct : Start()

        /** The start document. */
        internal fun wire(): WorkerStart = when (this) {
            is Tor -> WorkerStart(tor = config.init)
            is Nym -> WorkerStart(nym = config.init)
            is Nox -> WorkerStart(nox = config.init)
            is Direct -> WorkerStart(direct = true)
        }
    }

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
         * Start a worker over a native Nym client and begin connecting in the
         * background. Returns at once. Throws `unsupported` for a `maxClients`
         * below 1.
         */
        @JvmStatic
        fun nym(config: NymConfig): AnonRpcWorker = nym(config.init)

        /** [nym] from its wire document. */
        @AnonRpcWireApi
        @JvmStatic
        fun nym(init: NymInit): AnonRpcWorker {
            val out = LongArray(1)
            val error = arrayOfNulls<ByteArray>(1)
            checkStatus(Native.workerNym(init.toWire(), out, error), error)
            return AnonRpcWorker(out[0])
        }

        /**
         * Start a worker over a native client of the Nox demo network, a testnet
         * of a few nodes that one team runs. Don't rely on it for privacy. Returns
         * and throws as [nym] does.
         */
        @JvmStatic
        fun nox(config: NoxConfig): AnonRpcWorker = nox(config.init)

        /** [nox] from its wire document. */
        @AnonRpcWireApi
        @JvmStatic
        fun nox(init: NoxInit): AnonRpcWorker {
            val out = LongArray(1)
            val error = arrayOfNulls<ByteArray>(1)
            checkStatus(Native.workerNox(init.toWire(), out, error), error)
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
         * [acceptLog] throws `unsupported`. Throws `unsupported` for a
         * malformed start or a negative deadline.
         */
        @JvmStatic
        @JvmOverloads
        fun replacing(start: Start, callTimeoutMillis: Long? = null, readyTimeoutMillis: Long? = null): AnonRpcWorker {
            val init = ReplacingInit(start.wire(), callTimeoutMillis?.toDouble(), readyTimeoutMillis?.toDouble())
            return replacing(init)
        }

        /**
         * [replacing] from its wire document. A specifier or bundle start
         * throws `unsupported`.
         */
        @AnonRpcWireApi
        @JvmStatic
        fun replacing(init: ReplacingInit): AnonRpcWorker {
            val out = LongArray(1)
            val error = arrayOfNulls<ByteArray>(1)
            checkStatus(Native.workerReplacing(init.toWire(), out, error), error)
            return AnonRpcWorker(out[0])
        }

        /**
         * The data root of an app on this device: its no-backup directory,
         * under which the library places its own directories.
         */
        internal fun dataRoot(context: Context): String = context.noBackupFilesDir.path

        /** The cache root of an app on this device: its cache directory. */
        internal fun cacheRoot(context: Context): String = context.cacheDir.path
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
            awaitOperation(started.operation, inline = upload == null)
            return AnonRpcResponse.parse(waitFor(started.operation), this)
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
        val json = runOperation(inline = true) { out ->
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

    protected fun finalize() {
        Native.workerFree(handle)
    }

    private class Started(val operation: Long, val requestBody: Long)

    /** Start a fetch with a body of [kind]; the caller writes a streamed body. */
    private fun start(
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
private fun writeRequestBody(requestBody: Long, data: ByteArray, offset: Int, length: Int) {
    val error = arrayOfNulls<ByteArray>(1)
    checkStatus(Native.requestBodyWrite(requestBody, data, offset, length, error), error)
}

/**
 * This start under the app's roots on this device, where the library places
 * each directory the start names none for: state in the no-backup
 * directory, the cache in the cache directory, as the [Context]
 * constructors place them.
 */
@AnonRpcWireApi
fun WorkerStart.withAppRoots(context: Context): WorkerStart = copy(
    tor = tor?.let {
        it.copy(
            dataRoot = it.dataRoot ?: AnonRpcWorker.dataRoot(context),
            cacheRoot = it.cacheRoot ?: AnonRpcWorker.cacheRoot(context),
        )
    },
    nym = nym?.let {
        it.copy(
            dataRoot = it.dataRoot ?: AnonRpcWorker.dataRoot(context),
            cacheRoot = it.cacheRoot ?: AnonRpcWorker.cacheRoot(context),
        )
    },
    nox = nox?.let {
        it.copy(
            dataRoot = it.dataRoot ?: AnonRpcWorker.dataRoot(context),
            cacheRoot = it.cacheRoot ?: AnonRpcWorker.cacheRoot(context),
        )
    },
)
