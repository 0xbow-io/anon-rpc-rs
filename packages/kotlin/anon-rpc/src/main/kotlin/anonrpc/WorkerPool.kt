package anonrpc

import anonrpc.generated.Native
import java.io.Closeable

/**
 * Workers for isolation groups under one budget, as the anon-rpc
 * specification's `WorkerPool` (§5.2).
 *
 * Each group is a replacing worker of its own ([AnonRpcWorker.replacing]), so
 * calls in two groups never share a worker, and the pool counts every worker
 * alive, spares included, against [maxWorkers]. A group whose worker would
 * pass the budget waits, first come first served, until a group closes, idles
 * out or retires a worker; the wait counts towards [readyTimeoutMillis].
 * While it waits, the least recently used group gives up its worker once that
 * worker's calls and response bodies are done, or at the call deadline. The
 * pool keeps up to [spare] workers started for groups that have none, and
 * closes a group's worker after [idleCloseMillis] with no call pending. Which
 * traffic shares a group is yours to decide. The pool closes once it and
 * every worker from its groups are collected. Groups and spares take the
 * pool's deadlines. Throws `unsupported` when [maxWorkers] is below 1,
 * [spare] is negative or exceeds it, or a deadline is negative.
 */
class WorkerPool private constructor(private val handle: Long) : Closeable {

    @JvmOverloads
    constructor(
        start: AnonRpcWorker.Start,
        maxWorkers: Int,
        spare: Int = 0,
        idleCloseMillis: Long? = null,
        callTimeoutMillis: Long? = null,
        readyTimeoutMillis: Long? = null,
    ) : this(
        create(
            PoolInit(
                start.wire(),
                maxWorkers.toDouble(),
                spare.toDouble(),
                idleCloseMillis?.toDouble(),
                callTimeoutMillis?.toDouble(),
                readyTimeoutMillis?.toDouble(),
            ),
        ),
    )

    companion object {
        /** The pool from its wire document. A specifier or bundle start throws `unsupported`. */
        @AnonRpcWireApi
        @JvmStatic
        fun fromWire(init: PoolInit): WorkerPool = WorkerPool(create(init))

        private fun create(init: PoolInit): Long {
            val out = LongArray(1)
            val error = arrayOfNulls<ByteArray>(1)
            checkStatus(Native.poolNew(init.toWire(), out, error), error)
            return out[0]
        }
    }

    /**
     * The group named [key], made on first use. Every worker returned for one
     * key serves one group until it is closed; collecting them leaves it
     * open, and [AnonRpcWorker.close] on any of them closes it and frees its
     * place. [idleCloseMillis] and [callTimeoutMillis] replace the pool's for
     * a group this call makes. Throws `closed` once the pool is closed.
     */
    @JvmOverloads
    fun group(
        key: String,
        idleCloseMillis: Long? = null,
        callTimeoutMillis: Long? = null,
    ): AnonRpcWorker =
        group(PoolGroup(key, idleCloseMillis?.toDouble(), callTimeoutMillis?.toDouble()))

    /** [group] from its wire document. */
    @AnonRpcWireApi
    fun group(group: PoolGroup): AnonRpcWorker {
        val json = group.toWire()
        val out = LongArray(2)
        val error = arrayOfNulls<ByteArray>(1)
        checkStatus(Native.poolGroup(handle, json, out, error), error)
        return AnonRpcWorker(out[0], pool = this)
    }

    /**
     * Close every group and spare; calls waiting for a place and later calls
     * fail with `closed`. Closing twice has no further effect.
     */
    override fun close() {
        Native.poolClose(handle)
    }

    protected fun finalize() {
        Native.poolFree(handle)
    }
}
