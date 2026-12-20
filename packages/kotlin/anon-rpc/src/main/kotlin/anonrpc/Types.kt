package anonrpc

import android.content.Context
import anonrpc.generated.ErrorCode
import java.io.File
import java.io.IOException
import kotlinx.coroutines.flow.Flow

/**
 * An anon-rpc failure: a machine-readable [code] and a human-readable message.
 * A message the library writes never contains request or response content;
 * an embedded worker's message is the worker's own. Branch on the code.
 */
class AnonRpcException @JvmOverloads constructor(
    val code: ErrorCode,
    message: String,
    /** The code an embedded worker failed with, intact, when it gave one. */
    val workerCode: String? = null,
    /**
     * The failure's other properties (§8), such as `torKind`, the Tor client's kind
     * for a failed Tor stream, which tells an exit that failed to open a stream
     * from a destination that refused it.
     */
    val details: Map<String, AnonRpcValue> = emptyMap(),
) : IOException(message)

/**
 * Where the Tor client keeps its state and cache. Workers with equal
 * directories share one Tor client: one directory download, one set of guards.
 */
class TorConfig private constructor(internal val init: TorInit) {
    /**
     * Persistent state, such as the chosen guards, in [stateDir]; directory
     * material that can be downloaded again in [cacheDir].
     */
    constructor(stateDir: File, cacheDir: File) : this(TorInit(stateDir = stateDir.path, cacheDir = cacheDir.path))

    override fun equals(other: Any?): Boolean = other is TorConfig && other.init == init

    override fun hashCode(): Int = init.hashCode()

    override fun toString(): String = "TorConfig($init)"

    companion object {
        /**
         * State where the library keeps it under the app's no-backup
         * directory, cache under its cache directory.
         */
        @JvmStatic
        fun default(context: Context): TorConfig = TorConfig(
            TorInit(dataRoot = AnonRpcWorker.dataRoot(context), cacheRoot = AnonRpcWorker.cacheRoot(context)),
        )
    }
}

/**
 * A request for [AnonRpcWorker.fetch]. Header order and duplicates are kept.
 *
 * [fields] are forwarded entries (SPEC §9.1), delivered to a worker bundle as
 * members of its `requestInit`, such as `anonOptions` (§9.3), whose
 * `isolationKey` asks that calls under different keys not be linkable. A name
 * §9.1 models (`method`, `headers`, `body`, `redirect`, `signal`) fails the
 * request with `unsupported`.
 */
class AnonRpcRequest(
    val url: String,
    val method: String = "GET",
    val headers: List<Pair<String, String>> = emptyList(),
    val body: Body? = null,
    val fields: List<Pair<String, AnonRpcValue>> = emptyList(),
) {
    /** A request body. */
    sealed interface Body {
        /** Bytes, which a redirect can resend. */
        class Bytes(val bytes: ByteArray) : Body

        /** Chunks sent as they are produced, which a redirect cannot resend. */
        class Stream(val chunks: Flow<ByteArray>) : Body
    }
}
