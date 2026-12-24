package anonrpc

import anonrpc.generated.ErrorCode
import anonrpc.generated.Native
import java.util.concurrent.Executors
import kotlin.coroutines.cancellation.CancellationException
import kotlin.coroutines.ContinuationInterceptor
import kotlinx.coroutines.CompletableDeferred
import kotlinx.coroutines.Dispatchers
import kotlinx.coroutines.NonCancellable
import kotlinx.coroutines.currentCoroutineContext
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
 * The completion queue, which one thread at a time serves for every waiting
 * operation and body. A wait that finds the queue unserved can serve it on
 * its caller's thread, as a blocking call would, so that its result arrives
 * without a thread hop: until its token arrives on [Dispatchers.IO], and
 * for at most [LEAD_DEFAULT_MS] on [Dispatchers.Default]. Every other wait,
 * and one whose caller stops serving first, is served by a completions
 * thread. That thread starts when such a wait begins. It ends when no wait
 * is left, or [LINGER_MS] later if the last wait it saw end was slow: one
 * that could not serve, or one that took longer than [LEAD_DEFAULT_MS].
 * While it stays, new waits go to it, so slow calls neither block a pool
 * thread nor start a thread each.
 */
internal object Completions {
    /** Tokens taken from the library in one wait. */
    private const val BATCH_MAX = 64
    /** How long the thread stays after its last wait finishes. */
    private const val LINGER_MS = 1000
    /** The longest wait, as an unsigned 32-bit count, while a wait is pending. */
    private const val PENDING_MS = -1
    /** How long a caller on [Dispatchers.Default] serves the queue before the thread takes over. */
    private const val LEAD_DEFAULT_MS = 5

    private val lock = Any()
    private var queue = 0L
    private var nextToken = 0L
    /** Whether a thread, a caller's or the completions thread, waits on the queue. */
    private var serving = false
    /** Whether the last wait to end was slow, so that the thread stays for the next. */
    private var lingers = false
    private val waiting = HashMap<Long, Pending>()

    /** A wait's deferred, whether its caller could serve, and its start in [System.nanoTime]. */
    private class Pending(val ready: CompletableDeferred<Unit>, val serves: Boolean, val startNs: Long)

    /**
     * A registered wait: [ready] completes when the library posts its token.
     * [leadMs] is how long its caller serves the queue in [await]: null when
     * it does not, and [PENDING_MS] until the token arrives.
     */
    class Wait(val ready: CompletableDeferred<Unit>, val queue: Long, val leadMs: Int?)

    /**
     * How long a wait from the current coroutine can serve the queue: only on
     * the shared pools, whose threads may block, and never on a UI thread.
     */
    suspend fun leadMs(): Int? = when (currentCoroutineContext()[ContinuationInterceptor]) {
        Dispatchers.IO -> PENDING_MS
        Dispatchers.Default -> LEAD_DEFAULT_MS
        else -> null
    }

    /**
     * Calls [notify] with the queue, a new token and an error array, and
     * returns the wait for that token, whose caller serves the queue for
     * [leadMs] when no thread does. A notify that fails throws its failure
     * and posts nothing.
     */
    fun register(leadMs: Int?, notify: (queue: Long, token: Long, error: Array<ByteArray?>) -> Int): Wait {
        val ready = CompletableDeferred<Unit>()
        val (wait, token) = enter(ready, leadMs)
        val error = arrayOfNulls<ByteArray>(1)
        val status = notify(wait.queue, token, error)
        if (status != Native.STATUS_OK) {
            synchronized(lock) {
                waiting.remove(token)
                if (wait.leadMs != null) leave()
            }
            checkStatus(status, error)
        }
        return wait
    }

    private fun enter(ready: CompletableDeferred<Unit>, leadMs: Int?): Pair<Wait, Long> = synchronized(lock) {
        if (queue == 0L) {
            val out = LongArray(1)
            val error = arrayOfNulls<ByteArray>(1)
            checkStatus(Native.queueNew(out, error), error)
            queue = out[0]
        }
        val token = nextToken++
        waiting[token] = Pending(ready, leadMs != null, System.nanoTime())
        val leads = if (serving) null else leadMs
        if (!serving) {
            serving = true
            if (leads == null) startThread()
        }
        Wait(ready, queue, leads) to token
    }

    /** Under [lock]: a serving caller stops, and the completions thread serves the waits left. */
    private fun leave() {
        if (waiting.isEmpty()) serving = false else startThread()
    }

    private fun startThread() {
        val served = queue
        Thread({ serve(served) }, "anon-rpc-completions").apply { isDaemon = true }.start()
    }

    /**
     * Suspends until [wait]'s token arrives, serving the queue meanwhile when
     * the wait leads. Cancelling the coroutine runs [cancel], which makes the
     * library post the token, and throws.
     */
    suspend fun await(wait: Wait, cancel: () -> Unit) {
        val leadMs = wait.leadMs
        if (leadMs != null) {
            suspendCancellableCoroutine { continuation ->
                continuation.invokeOnCancellation { cancel() }
                lead(wait, leadMs)
                continuation.resume(Unit) { _, _, _ -> }
            }
        }
        try {
            wait.ready.await()
        } catch (cancelled: CancellationException) {
            cancel()
            throw cancelled
        }
    }

    /** Serves the queue on the caller's thread until [wait]'s token arrives or [leadMs] pass. */
    private fun lead(wait: Wait, leadMs: Int) {
        val tokens = LongArray(BATCH_MAX)
        val count = IntArray(1)
        val deadlineNs = System.nanoTime() + leadMs * 1_000_000L
        // Bound: each pass takes a token, fails every wait, or waits until the deadline
        // (or, at [PENDING_MS], until the caller's token, which is pending, arrives).
        while (!wait.ready.isCompleted) {
            val leftMs = if (leadMs == PENDING_MS) {
                PENDING_MS
            } else {
                ((deadlineNs - System.nanoTime()) / 1_000_000L).toInt().takeIf { it > 0 } ?: break
            }
            if (take(wait.queue, tokens, count, leftMs)) return
        }
        synchronized(lock) { leave() }
    }

    private fun serve(queue: Long) {
        val tokens = LongArray(BATCH_MAX)
        val count = IntArray(1)
        while (true) {
            val timeoutMs = synchronized(lock) {
                when {
                    waiting.isNotEmpty() -> PENDING_MS
                    lingers -> LINGER_MS
                    else -> null.also { serving = false }
                }
            } ?: return
            if (take(queue, tokens, count, timeoutMs)) return
            val done = synchronized(lock) {
                (count[0] == 0 && waiting.isEmpty()).also { if (it) serving = false }
            }
            if (done) return
        }
    }

    /**
     * Waits once on [queue] and completes the waits whose tokens arrived.
     * When the queue fails, fails every wait, stops serving and returns true.
     */
    private fun take(queue: Long, tokens: LongArray, count: IntArray, timeoutMs: Int): Boolean {
        val error = arrayOfNulls<ByteArray>(1)
        val status = Native.queueWait(queue, tokens, timeoutMs, count, error)
        val failure = runCatching { checkStatus(status, error) }.exceptionOrNull()
        val ready = ArrayList<CompletableDeferred<Unit>>(count[0])
        synchronized(lock) {
            val nowNs = System.nanoTime()
            for (i in 0 until count[0]) {
                val pending = waiting.remove(tokens[i]) ?: continue
                ready.add(pending.ready)
                lingers = !pending.serves || nowNs - pending.startNs > LEAD_DEFAULT_MS * 1_000_000L
            }
            if (failure != null) {
                waiting.values.mapTo(ready) { it.ready }
                waiting.clear()
                serving = false
            }
        }
        for (deferred in ready) {
            if (failure != null) deferred.completeExceptionally(failure) else deferred.complete(Unit)
        }
        return failure != null
    }
}

/** Returns, without blocking, the JSON result of [operation], whose token has arrived. */
internal fun waitFor(operation: Long): ByteArray {
    val json = arrayOfNulls<ByteArray>(1)
    checkStatus(Native.operationWait(operation, json), json)
    return json[0] ?: ByteArray(0)
}

/**
 * Suspends until [operation] finishes. Cancelling the coroutine cancels the
 * operation. With [inline], the caller may serve the queue (see [Completions]).
 */
internal suspend fun awaitOperation(operation: Long, inline: Boolean) {
    val wait = Completions.register(if (inline) Completions.leadMs() else null) { queue, token, error ->
        Native.operationNotify(operation, queue, token, error)
    }
    Completions.await(wait) { Native.operationCancel(operation) }
}

/** Suspends until a read of [body] returns without blocking. Cancelling the coroutine cancels the body. */
internal suspend fun awaitBody(body: Long) {
    val wait = Completions.register(Completions.leadMs()) { queue, token, error -> Native.bodyNotify(body, queue, token, error) }
    Completions.await(wait) { Native.bodyCancel(body) }
}

/**
 * Starts an operation with [start], which stores its handle in the array it
 * is given, then waits for its JSON result on the completion queue and
 * frees it. Cancelling the coroutine cancels the operation and waits for
 * it: a result it already had, such as a log entry the library had taken,
 * is returned rather than lost.
 */
internal suspend fun runOperation(inline: Boolean = false, start: (LongArray) -> Int): ByteArray {
    val out = LongArray(1)
    checkStatus(start(out))
    val operation = out[0]
    try {
        val wait = Completions.register(if (inline) Completions.leadMs() else null) { queue, token, error ->
            Native.operationNotify(operation, queue, token, error)
        }
        try {
            Completions.await(wait) { Native.operationCancel(operation) }
        } catch (cancelled: CancellationException) {
            withContext(NonCancellable) { wait.ready.await() }
            return runCatching { waitFor(operation) }.getOrElse { throw cancelled }
        }
        return waitFor(operation)
    } finally {
        Native.operationFree(operation)
    }
}
