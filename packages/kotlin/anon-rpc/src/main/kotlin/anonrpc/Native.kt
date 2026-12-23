package anonrpc

import anonrpc.generated.ErrorCode
import anonrpc.generated.Native
import java.util.concurrent.Executors
import kotlin.coroutines.cancellation.CancellationException
import kotlinx.coroutines.CompletableDeferred
import kotlinx.coroutines.NonCancellable
import kotlinx.coroutines.suspendCancellableCoroutine
import kotlinx.coroutines.withContext
import kotlin.coroutines.resumeWithException

/**
 * Throws the failure [status] reports, with the error JSON in [error]; by
 * the status alone when there is none, or it does not parse.
 */
internal fun checkStatus(status: Int, error: Array<ByteArray?> = arrayOfNulls(1)) {
    if (status == Native.STATUS_OK) return
    if (status == Native.STATUS_INVALID_HANDLE) {
        throw AnonRpcException(ErrorCode.INTERNAL_ERROR, "invalid anon-rpc handle")
    }
    val failure = error[0]?.let { json -> runCatching { Failure.fromWire(json) }.getOrNull() }
        ?: throw AnonRpcException(ErrorCode.fromStatus(status), "anon-rpc status $status")
    throw AnonRpcException(
        ErrorCode.fromCode(failure.code) ?: ErrorCode.INTERNAL_ERROR,
        failure.message,
        failure.workerCode,
        (failure.details as? AnonRpcValue.Map)?.entries?.toMap().orEmpty(),
    )
}

/** Threads for the blocking writes of streamed uploads, so that none runs on a coroutine dispatcher. */
private val nativeThreads = Executors.newCachedThreadPool { task ->
    Thread(task, "anon-rpc").apply { isDaemon = true }
}

/**
 * Runs the blocking [call] on a native thread. Cancelling the coroutine
 * resumes it at once and runs [cancel], which makes [call] return.
 */
internal suspend fun <T> blocking(cancel: () -> Unit, call: () -> T): T =
    suspendCancellableCoroutine { continuation ->
        continuation.invokeOnCancellation { cancel() }
        nativeThreads.execute {
            runCatching(call).fold(
                onSuccess = { value -> continuation.resume(value) { _, _, _ -> } },
                onFailure = { error -> continuation.resumeWithException(error) },
            )
        }
    }

/**
 * The completion queue that one thread serves for every waiting operation
 * and body. The thread starts when a wait begins, and ends [LINGER_MS]
 * after the last one finishes.
 */
internal object Completions {
    /** Tokens taken from the library in one wait. */
    private const val BATCH_MAX = 64
    /** How long the thread stays after its last wait finishes. */
    private const val LINGER_MS = 1000
    /** The longest wait, as an unsigned 32-bit count, while a wait is pending. */
    private const val PENDING_MS = -1

    private val lock = Any()
    private var queue = 0L
    private var nextToken = 0L
    private var serving = false
    private val waiting = HashMap<Long, CompletableDeferred<Unit>>()

    /**
     * Calls [notify] with the queue, a new token and an error array, and
     * returns what completes when the library posts the token. A notify that
     * fails throws its failure and posts nothing.
     */
    fun register(notify: (queue: Long, token: Long, error: Array<ByteArray?>) -> Int): CompletableDeferred<Unit> {
        val ready = CompletableDeferred<Unit>()
        val (queue, token) = enter(ready)
        val error = arrayOfNulls<ByteArray>(1)
        val status = notify(queue, token, error)
        if (status != Native.STATUS_OK) {
            synchronized(lock) { waiting.remove(token) }
            checkStatus(status, error)
        }
        return ready
    }

    private fun enter(ready: CompletableDeferred<Unit>): Pair<Long, Long> = synchronized(lock) {
        if (queue == 0L) {
            val out = LongArray(1)
            val error = arrayOfNulls<ByteArray>(1)
            checkStatus(Native.queueNew(out, error), error)
            queue = out[0]
        }
        val token = nextToken++
        waiting[token] = ready
        if (!serving) {
            serving = true
            val served = queue
            Thread({ serve(served) }, "anon-rpc-completions").apply { isDaemon = true }.start()
        }
        queue to token
    }

    private fun serve(queue: Long) {
        val tokens = LongArray(BATCH_MAX)
        val count = IntArray(1)
        while (true) {
            val timeoutMs = synchronized(lock) { if (waiting.isEmpty()) LINGER_MS else PENDING_MS }
            val error = arrayOfNulls<ByteArray>(1)
            val status = Native.queueWait(queue, tokens, timeoutMs, count, error)
            val failure = runCatching { checkStatus(status, error) }.exceptionOrNull()
            val ready = ArrayList<CompletableDeferred<Unit>>(count[0])
            val done = synchronized(lock) {
                for (i in 0 until count[0]) {
                    waiting.remove(tokens[i])?.let(ready::add)
                }
                if (failure != null) {
                    ready.addAll(waiting.values)
                    waiting.clear()
                }
                (failure != null || (count[0] == 0 && waiting.isEmpty())).also { if (it) serving = false }
            }
            for (deferred in ready) {
                if (failure != null) deferred.completeExceptionally(failure) else deferred.complete(Unit)
            }
            if (done) return
        }
    }
}

/** Returns, without blocking, the JSON result of [operation], whose token has arrived. */
internal fun waitFor(operation: Long): ByteArray {
    val json = arrayOfNulls<ByteArray>(1)
    checkStatus(Native.operationWait(operation, json), json)
    return json[0] ?: ByteArray(0)
}

/** Suspends until [operation] finishes. Cancelling the coroutine cancels the operation. */
internal suspend fun awaitOperation(operation: Long) {
    val ready = Completions.register { queue, token, error -> Native.operationNotify(operation, queue, token, error) }
    try {
        ready.await()
    } catch (cancelled: CancellationException) {
        Native.operationCancel(operation)
        throw cancelled
    }
}

/** Suspends until a read of [body] returns without blocking. Cancelling the coroutine cancels the body. */
internal suspend fun awaitBody(body: Long) {
    val ready = Completions.register { queue, token, error -> Native.bodyNotify(body, queue, token, error) }
    try {
        ready.await()
    } catch (cancelled: CancellationException) {
        Native.bodyCancel(body)
        throw cancelled
    }
}

/**
 * Starts an operation with [start], which stores its handle in the array it
 * is given, then waits for its JSON result on the completion queue and
 * frees it. Cancelling the coroutine cancels the operation and waits for
 * it: a result it already had, such as a log entry the library had taken,
 * is returned rather than lost.
 */
internal suspend fun runOperation(start: (LongArray) -> Int): ByteArray {
    val out = LongArray(1)
    checkStatus(start(out))
    val operation = out[0]
    try {
        val ready = Completions.register { queue, token, error -> Native.operationNotify(operation, queue, token, error) }
        try {
            ready.await()
        } catch (cancelled: CancellationException) {
            Native.operationCancel(operation)
            withContext(NonCancellable) { ready.await() }
            return runCatching { waitFor(operation) }.getOrElse { throw cancelled }
        }
        return waitFor(operation)
    } finally {
        Native.operationFree(operation)
    }
}
