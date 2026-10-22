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
) : IOException(message)

/**
 * Where the Tor client keeps its state and cache. Workers with equal
 * directories share one Tor client: one directory download, one set of guards.
 */
data class TorConfig(
    /** Persistent state, such as the chosen guards. */
    val stateDir: File,
    /** Directory material that can be downloaded again. */
    val cacheDir: File,
) {
    companion object {
        /** State in the app's no-backup directory, cache in its cache directory. */
        @JvmStatic
        fun default(context: Context): TorConfig = TorConfig(
            stateDir = File(context.noBackupFilesDir, "anon-rpc/tor-state"),
            cacheDir = File(context.cacheDir, "anon-rpc/tor-cache"),
        )
    }
}

/**
 * A request for [AnonRpcWorker.fetch]. Header order and duplicates are kept.
 *
 * [fields] are worker-defined fields (SPEC §9.3), delivered to a worker bundle
 * as members of its `requestInit`. A name the Fetch standard's `RequestInit`
 * defines is left out, and a non-finite number fails the request with
 * `unsupported`.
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
