package anonrpc.reactnative

import com.facebook.react.bridge.Arguments
import com.facebook.react.bridge.Promise
import com.facebook.react.bridge.ReactApplicationContext
import anonrpc.AnonRpcException
import anonrpc.AnonRpcValue
import anonrpc.AnonRpcWireApi
import anonrpc.AnonRpcWorker
import anonrpc.Failure
import anonrpc.PoolGroup
import anonrpc.PoolInit
import anonrpc.ReplacingInit
import anonrpc.NoxInit
import anonrpc.NymInit
import anonrpc.TorInit
import anonrpc.WorkerPool
import anonrpc.WorkerStart
import anonrpc.withAppRoots
import anonrpc.fromWire
import anonrpc.generated.ErrorCode
import anonrpc.toWire
import java.util.concurrent.ConcurrentHashMap
import kotlinx.coroutines.CancellationException
import kotlinx.coroutines.CoroutineStart
import kotlinx.coroutines.CoroutineScope
import kotlinx.coroutines.Dispatchers
import kotlinx.coroutines.Job
import kotlinx.coroutines.SupervisorJob
import kotlinx.coroutines.cancel
import kotlinx.coroutines.launch

/**
 * The React Native module's calls, over the anon-rpc Kotlin SDK and its wire
 * codec. Workers and calls are numbered by JavaScript; bytes cross as base64.
 */
@OptIn(AnonRpcWireApi::class)
class AnonRpcModule(private val context: ReactApplicationContext) : NativeAnonRpcSpec(context) {
    private val scope = CoroutineScope(SupervisorJob() + Dispatchers.IO)
    private val workers = ConcurrentHashMap<Int, AnonRpcWorker>()
    /**
     * Workers with a log, which stay after JavaScript closes them until their
     * retained entries have been read; any other worker leaves when it closes.
     */
    private val logged = ConcurrentHashMap.newKeySet<Int>()
    private val pools = ConcurrentHashMap<Int, WorkerPool>()
    private val calls = ConcurrentHashMap<Int, Job>()

    override fun getName() = NAME

    /** Close every worker and pool, as when JavaScript reloads. */
    override fun invalidate() {
        scope.cancel()
        workers.values.forEach { it.close() }
        workers.clear()
        logged.clear()
        pools.values.forEach { it.close() }
        pools.clear()
        super.invalidate()
    }

    /**
     * Reject with a code: the error's code, or the worker's own code; and a
     * `userInfo` that holds the failure's details (§8), when it has any, as
     * JSON under `details`.
     */
    private fun Promise.fail(error: Throwable) = when (error) {
        is AnonRpcException -> reject(
            error.workerCode ?: error.code.code,
            error.message,
            error,
            details(error)?.let { details ->
                Arguments.createMap().apply { putString("details", String(details.toWire())) }
            },
        )
        is CancellationException -> reject(ErrorCode.CANCELLED.code, "operation cancelled", error)
        else -> reject(ErrorCode.INTERNAL_ERROR.code, error.toString(), error)
    }

    /** The details of [error] as a plain object, or `null` without any. */
    private fun details(error: AnonRpcException): AnonRpcValue? =
        error.details.takeIf { it.isNotEmpty() }?.let { AnonRpcValue.Map(it.toList()) }

    /** [error] as `Failure` JSON, which a synchronous call returns. */
    private fun failure(error: Throwable): String {
        val failure = when (error) {
            is AnonRpcException -> Failure(error.code.code, error.message.orEmpty(), error.workerCode, details(error))
            else -> Failure(ErrorCode.INTERNAL_ERROR.code, error.toString())
        }
        return String(failure.toWire())
    }

    /** Register the worker [make] returns as [id]: `null`, or its failure. */
    private fun create(id: Double, logs: Boolean = false, make: () -> AnonRpcWorker): String? =
        try {
            workers[id.toInt()] = make()
            if (logs) logged.add(id.toInt())
            null
        } catch (error: Throwable) {
            failure(error)
        }

    private fun worker(id: Double): AnonRpcWorker =
        workers[id.toInt()] ?: throw AnonRpcException(ErrorCode.CLOSED, "no such worker")

    /** Run [body] as the call numbered [callId], which `cancel` cancels. */
    private fun call(callId: Int, promise: Promise, body: suspend () -> Any?) {
        // Registered before it starts, so its removal cannot come first.
        val job = scope.launch(start = CoroutineStart.LAZY) {
            try {
                promise.resolve(body())
            } catch (error: Throwable) {
                promise.fail(error)
            } finally {
                calls.remove(callId)
            }
        }
        calls[callId] = job
        job.start()
    }

    override fun createTor(workerId: Double, initJson: String): String? =
        create(workerId, logs = true) {
            val init = TorInit.fromWire(initJson.toByteArray())
            AnonRpcWorker.tor(WorkerStart(tor = init).withAppRoots(context).tor!!)
        }

    override fun createNym(workerId: Double, initJson: String): String? =
        create(workerId, logs = true) {
            val init = NymInit.fromWire(initJson.toByteArray())
            AnonRpcWorker.nym(WorkerStart(nym = init).withAppRoots(context).nym!!)
        }

    override fun createNox(workerId: Double, initJson: String): String? =
        create(workerId, logs = true) {
            val init = NoxInit.fromWire(initJson.toByteArray())
            AnonRpcWorker.nox(WorkerStart(nox = init).withAppRoots(context).nox!!)
        }

    override fun createDirect(workerId: Double): String? =
        create(workerId, logs = true) { AnonRpcWorker.direct() }

    override fun createReplacing(workerId: Double, initJson: String): String? =
        create(workerId) {
            val init = ReplacingInit.fromWire(initJson.toByteArray())
            AnonRpcWorker.replacing(init.copy(start = init.start.withAppRoots(context)))
        }

    override fun createPool(poolId: Double, initJson: String): String? =
        try {
            val init = PoolInit.fromWire(initJson.toByteArray())
            pools[poolId.toInt()] = WorkerPool.fromWire(init.copy(start = init.start.withAppRoots(context)))
            null
        } catch (error: Throwable) {
            failure(error)
        }

    override fun poolGroup(poolId: Double, workerId: Double, groupJson: String): String? =
        create(workerId) {
            val pool = pools[poolId.toInt()] ?: throw AnonRpcException(ErrorCode.CLOSED, "no such pool")
            pool.group(PoolGroup.fromWire(groupJson.toByteArray()))
        }

    override fun closePool(poolId: Double): String? {
        pools.remove(poolId.toInt())?.close()
        return null
    }

    override fun ready(workerId: Double, callId: Double, promise: Promise) {
        try {
            val worker = worker(workerId)
            call(callId.toInt(), promise) { worker.ready().let { null } }
        } catch (error: Throwable) {
            promise.fail(error)
        }
    }

    /** The library decodes and validates [requestJson], a `BufferedRequest`, and resolves with a `BufferedResponse`. */
    override fun fetch(workerId: Double, callId: Double, requestJson: String, promise: Promise) {
        try {
            val worker = worker(workerId)
            call(callId.toInt(), promise) { worker.fetchBuffered(requestJson) }
        } catch (error: Throwable) {
            promise.fail(error)
        }
    }

    override fun acceptLog(workerId: Double, callId: Double, promise: Promise) {
        try {
            val worker = worker(workerId)
            call(callId.toInt(), promise) {
                try {
                    worker.acceptLog().toWire().decodeToString()
                } catch (error: AnonRpcException) {
                    // A closed worker's log is drained: forget the worker.
                    val id = workerId.toInt()
                    if (error.code == ErrorCode.CLOSED && logged.remove(id)) workers.remove(id)
                    throw error
                }
            }
        } catch (error: Throwable) {
            promise.fail(error)
        }
    }

    override fun cancel(callId: Double) {
        calls[callId.toInt()]?.cancel()
    }

    override fun close(workerId: Double): String? {
        val id = workerId.toInt()
        (if (id in logged) workers[id] else workers.remove(id))?.close()
        return null
    }

    companion object {
        const val NAME = "AnonRpc"
    }
}
