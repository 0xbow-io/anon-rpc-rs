package anonrpc

import anonrpc.generated.Native
import java.io.ByteArrayOutputStream
import java.io.Closeable
import java.util.concurrent.atomic.AtomicBoolean
import kotlinx.coroutines.flow.Flow
import kotlinx.coroutines.flow.flow

/** A response whose [body] streams from the network as it arrives. */
class AnonRpcResponse internal constructor(
    val status: Int,
    /** The response headers, in order, with duplicates. */
    val headers: List<Pair<String, String>>,
    /** The URL the response came from, after any followed redirects. */
    val url: String,
    val body: Body,
) : Closeable {
    /** Close the body, cancelling its transfer if it is unread. */
    override fun close() = body.close()

    /**
     * A response body, read once as a [Flow] or with [bytes]. Closing it
     * before its end cancels the transfer.
     */
    class Body internal constructor(
        internal val handle: Long,
        // Finalizing a worker closes it, which fails its unread bodies; a
        // body keeps its worker reachable for as long as it is.
        internal val worker: AnonRpcWorker,
    ) : Closeable {
        private val consumed = AtomicBoolean(false)
        private val closed = AtomicBoolean(false)

        /** The body's chunks as they arrive. Collect it once; it closes the body at the end. */
        fun asFlow(): Flow<ByteArray> = flow {
            check(consumed.compareAndSet(false, true)) { "the response body has already been read" }
            try {
                val buffer = ByteArray(CHUNK)
                while (true) {
                    val count = next(buffer)
                    if (count < 0) break
                    emit(buffer.copyOf(count))
                }
            } finally {
                close()
            }
        }

        /** The whole body. */
        suspend fun bytes(): ByteArray {
            check(consumed.compareAndSet(false, true)) { "the response body has already been read" }
            try {
                val out = ByteArrayOutputStream()
                val buffer = ByteArray(CHUNK)
                while (true) {
                    val count = next(buffer)
                    if (count < 0) break
                    out.write(buffer, 0, count)
                }
                return out.toByteArray()
            } finally {
                close()
            }
        }

        /** Copy the next bytes to [buffer], waiting until some arrive; -1 at the end. */
        private suspend fun next(buffer: ByteArray): Int = readInHand(buffer) ?: run {
            awaitBody(handle)
            read(buffer)
        }

        /** Copy the bytes that arrived to [buffer], blocking until some do; -1 at the end. */
        internal fun read(buffer: ByteArray): Int {
            check(!closed.get()) { "the response body is closed" }
            val count = IntArray(1)
            val error = arrayOfNulls<ByteArray>(1)
            checkStatus(Native.bodyRead(handle, buffer, count, error), error)
            return if (count[0] == 0) -1 else count[0]
        }

        /** Copy the bytes in hand to [buffer] without blocking; -1 at the end, null when none are in hand. */
        internal fun readInHand(buffer: ByteArray): Int? {
            check(!closed.get()) { "the response body is closed" }
            val count = IntArray(1)
            val error = arrayOfNulls<ByteArray>(1)
            checkStatus(Native.bodyTryRead(handle, buffer, count, error), error)
            return when (count[0]) {
                -1 -> null
                0 -> -1
                else -> count[0]
            }
        }

        override fun close() {
            if (closed.compareAndSet(false, true)) {
                Native.bodyFree(handle)
            }
        }

        protected fun finalize() {
            close()
        }
    }

    internal companion object {
        /** The most bytes one read takes, below the size that the runtime allocates apart from its heap. */
        const val CHUNK = 8 * 1024

        fun parse(json: ByteArray, worker: AnonRpcWorker): AnonRpcResponse {
            val head = ResponseHead.fromWire(json)
            return AnonRpcResponse(head.status, head.headers, head.url, Body(head.body, worker))
        }
    }
}
