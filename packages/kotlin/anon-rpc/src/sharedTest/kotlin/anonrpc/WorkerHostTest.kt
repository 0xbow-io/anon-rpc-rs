package anonrpc

import anonrpc.generated.ErrorCode
import java.net.Socket
import java.util.concurrent.ConcurrentHashMap
import java.util.concurrent.CountDownLatch
import kotlin.coroutines.CoroutineContext
import kotlin.coroutines.EmptyCoroutineContext
import kotlinx.coroutines.CancellationException
import kotlinx.coroutines.CompletableDeferred
import kotlinx.coroutines.CoroutineScope
import kotlinx.coroutines.Dispatchers
import kotlinx.coroutines.async
import kotlinx.coroutines.delay
import kotlinx.coroutines.flow.flow
import kotlinx.coroutines.launch
import kotlinx.coroutines.runBlocking
import kotlinx.coroutines.withContext
import kotlinx.coroutines.withTimeout
import org.junit.Assert.assertEquals
import org.junit.Assert.assertTrue
import org.junit.Assert.fail
import org.junit.Rule
import org.junit.Test
import org.junit.rules.TemporaryFolder

/** A test resource: a fixture of the anon-rpc crate's worker host tests, or a wire conformance file. */
internal fun fixture(name: String) =
    WorkerHostTest::class.java.classLoader!!.getResourceAsStream(name)!!.use { it.readBytes() }

/**
 * A direct worker through the shipped C ABI, against local servers: the
 * package's fetch, bodies and logs, without Tor. It runs on the host JVM and
 * on a device.
 */
class WorkerHostTest {
    @get:Rule
    val folder = TemporaryFolder()

    private suspend fun assertCode(code: ErrorCode, block: suspend () -> Unit): AnonRpcException {
        try {
            block()
        } catch (error: AnonRpcException) {
            assertEquals(code, error.code)
            return error
        }
        fail("expected $code")
        throw AssertionError()
    }

    private fun chunkedFirst(socket: Socket) {
        socket.readHead()
        socket.write("HTTP/1.1 200 OK\r\ntransfer-encoding: chunked\r\n\r\n5\r\nfirst\r\n")
    }

    @Test
    fun readsABodyBeforeTheServerEndsIt() = runBlocking<Unit> {
        val rest = CountDownLatch(1)
        LocalServer { socket ->
            chunkedFirst(socket)
            rest.fired()
            socket.write("4\r\nrest\r\n0\r\n\r\n")
        }.use { server ->
            val response = AnonRpcWorker.direct().fetch(AnonRpcRequest(server.url()))
            val chunks = mutableListOf<String>()
            response.body.asFlow().collect { chunk ->
                chunks += chunk.decodeToString()
                rest.countDown()
            }
            assertEquals(listOf("first", "rest"), chunks)
        }
    }

    @Test
    fun streamsAnUploadBeforeItsProducerFinishes() = runBlocking<Unit> {
        val arrived = CountDownLatch(1)
        LocalServer { socket ->
            socket.readHead()
            val received = StringBuilder()
            val buffer = ByteArray(4096)
            while (!received.endsWith("0\r\n\r\n")) {
                val count = socket.getInputStream().read(buffer)
                if (count < 0) return@LocalServer
                received.append(String(buffer, 0, count))
                if ("hello" in received) arrived.countDown()
            }
            socket.write("HTTP/1.1 200 OK\r\ncontent-length: 2\r\n\r\nok")
        }.use { server ->
            val finish = CompletableDeferred<Unit>()
            val chunks = flow {
                emit("hello".toByteArray())
                finish.await()
                emit(" world".toByteArray())
            }
            val worker = AnonRpcWorker.direct()
            val response = async {
                worker.fetch(AnonRpcRequest(server.url(), "POST", body = AnonRpcRequest.Body.Stream(chunks)))
            }
            // The server has the first bytes while the producer is still open.
            assertTrue(withContext(Dispatchers.IO) { arrived.fired() })
            finish.complete(Unit)
            assertEquals("ok", response.await().body.bytes().decodeToString())
        }
    }

    /**
     * The dispatchers a call can wait from: a call on [Dispatchers.IO] serves
     * the completion queue on its own thread until its answer, one on
     * [Dispatchers.Default] for a few milliseconds, and any other leaves it to
     * the completions thread.
     */
    private val callers = listOf(EmptyCoroutineContext, Dispatchers.IO, Dispatchers.Default)

    /**
     * Ends the completions thread that an earlier wait left, so that the next
     * wait on [caller] can serve the queue: a wait that could serve it makes
     * the thread end once no wait is left.
     */
    private suspend fun settle(caller: CoroutineContext) = okServer().use { server ->
        withContext(caller) { AnonRpcWorker.direct().text(server.url()) }
        delay(50)
    }

    @Test
    fun cancellingAFetchEndsTheTransfer() = runBlocking<Unit> {
        for (caller in callers) {
            val asked = CountDownLatch(1)
            val closed = CountDownLatch(1)
            LocalServer { socket ->
                socket.readHead()
                asked.countDown()
                socket.awaitClose()
                closed.countDown()
            }.use { server ->
                settle(caller)
                // Outside this scope, so that a wait that never ends fails the test rather than hangs it.
                val fetch = CoroutineScope(caller).async { AnonRpcWorker.direct().fetch(AnonRpcRequest(server.url())) }
                assertTrue(withContext(Dispatchers.IO) { asked.fired() })
                fetch.cancel()
                // The server never answered; its connection closes when the native operation is cancelled.
                assertTrue("$caller", withContext(Dispatchers.IO) { closed.fired() })
                withTimeout(10_000) { fetch.join() }
            }
        }
    }

    @Test
    fun cancellingABlockedReadEndsTheTransfer() = runBlocking<Unit> {
        for (caller in callers) {
            val closed = CountDownLatch(1)
            LocalServer { socket ->
                chunkedFirst(socket)
                socket.awaitClose()
                closed.countDown()
            }.use { server ->
                val response = AnonRpcWorker.direct().fetch(AnonRpcRequest(server.url()))
                settle(caller)
                val first = CompletableDeferred<Unit>()
                val read = CoroutineScope(caller).launch { response.body.asFlow().collect { first.complete(Unit) } }
                first.await()
                delay(100)
                read.cancel()
                assertTrue("$caller", withContext(Dispatchers.IO) { closed.fired() })
                withTimeout(10_000) { read.join() }
            }
        }
    }

    @Test
    fun aCallAnswersWhileAnotherServesTheQueueAndAfterItLeaves() = runBlocking<Unit> {
        for (caller in callers) {
            val asked = ConcurrentHashMap<String, CountDownLatch>()
            val answer = ConcurrentHashMap<String, CountDownLatch>()
            fun latch(map: ConcurrentHashMap<String, CountDownLatch>, path: String) =
                map.computeIfAbsent(path) { CountDownLatch(1) }
            val worker = AnonRpcWorker.direct()
            LocalServer { socket ->
                val path = socket.readHead().substringAfter(" ").substringBefore(" ")
                latch(asked, path).countDown()
                latch(answer, path).await()
                socket.write("HTTP/1.1 200 OK\r\ncontent-length: ${path.length}\r\n\r\n$path")
            }.use { server ->
                // [first] waits first and serves the queue, if its dispatcher lets it.
                suspend fun pair(first: String, second: String, answerFirst: String) {
                    settle(caller)
                    val calls = listOf(first, second).map { path ->
                        async(caller) { worker.text(server.url(path)) }.also {
                            assertTrue(withContext(Dispatchers.IO) { latch(asked, path).fired() })
                        }
                    }
                    for (path in listOf(answerFirst, if (answerFirst == first) second else first)) {
                        latch(answer, path).countDown()
                        val call = calls[if (path == first) 0 else 1]
                        assertEquals("$caller", path, withTimeout(10_000) { call.await() })
                    }
                }
                // The second call answers while the first still serves the queue.
                pair("/a", "/b", answerFirst = "/b")
                // The first answers and stops serving; the completions thread serves the second.
                pair("/c", "/d", answerFirst = "/c")
            }
            worker.close()
        }
    }

    /** The live completions threads, by id. */
    private fun completionsThreads() =
        Thread.getAllStackTraces().keys.filter { it.name == "anon-rpc-completions" && it.isAlive }.map { it.id }.toSet()

    @Test
    fun slowCallsKeepTheCompletionsThreadThatServedThem() = runBlocking<Unit> {
        for (caller in listOf(Dispatchers.IO, Dispatchers.Default)) {
            val asked = ConcurrentHashMap<String, CountDownLatch>()
            val answer = ConcurrentHashMap<String, CountDownLatch>()
            fun latch(map: ConcurrentHashMap<String, CountDownLatch>, path: String) =
                map.computeIfAbsent(path) { CountDownLatch(1) }
            val worker = AnonRpcWorker.direct()
            LocalServer { socket ->
                val path = socket.readHead().substringAfter(" ").substringBefore(" ")
                latch(asked, path).countDown()
                latch(answer, path).await()
                socket.write("HTTP/1.1 200 OK\r\ncontent-length: ${path.length}\r\n\r\n$path")
            }.use { server ->
                settle(caller)
                // The first call serves the queue; it answers and leaves the second to the thread.
                val calls = listOf("/a", "/b").map { path ->
                    async(caller) { worker.text(server.url(path)) }.also {
                        assertTrue(withContext(Dispatchers.IO) { latch(asked, path).fired() })
                    }
                }
                latch(answer, "/a").countDown()
                assertEquals("/a", withTimeout(10_000) { calls[0].await() })
                delay(30)
                val served = completionsThreads()
                assertTrue("$caller", served.isNotEmpty())
                latch(answer, "/b").countDown()
                assertEquals("/b", withTimeout(10_000) { calls[1].await() })
                // The second call was slow, so the next call goes to the same thread rather than
                // serving the queue itself or starting another.
                val next = async(caller) { worker.text(server.url("/c")) }
                assertTrue(withContext(Dispatchers.IO) { latch(asked, "/c").fired() })
                delay(30)
                assertEquals("$caller", served, completionsThreads())
                latch(answer, "/c").countDown()
                assertEquals("/c", withTimeout(10_000) { next.await() })
            }
            worker.close()
        }
    }

    @Test
    fun closingAnUnreadBodyEndsTheTransfer() = runBlocking<Unit> {
        val closed = CountDownLatch(1)
        LocalServer { socket ->
            chunkedFirst(socket)
            socket.awaitClose()
            closed.countDown()
        }.use { server ->
            AnonRpcWorker.direct().fetch(AnonRpcRequest(server.url())).close()
            assertTrue(closed.fired())
        }
    }

    @Test
    fun reportsTheFinalUrlAfterARedirect() = runBlocking<Unit> {
        LocalServer { socket ->
            if (socket.readHead().startsWith("GET /start")) {
                socket.write("HTTP/1.1 302 Found\r\nlocation: /final\r\ncontent-length: 0\r\n\r\n")
            } else {
                socket.write("HTTP/1.1 200 OK\r\ncontent-length: 4\r\n\r\ndone")
            }
        }.use { server ->
            val response = AnonRpcWorker.direct().fetch(AnonRpcRequest(server.url("/start")))
            assertEquals(server.url("/final"), response.url)
            assertEquals("done", response.body.bytes().decodeToString())
        }
    }

    @Test
    fun aBodyOutlivesTheLastReferenceToItsWorker() = runBlocking<Unit> {
        val rest = CountDownLatch(1)
        LocalServer { socket ->
            chunkedFirst(socket)
            rest.fired()
            socket.write("4\r\nrest\r\n0\r\n\r\n")
        }.use { server ->
            val response = AnonRpcWorker.direct().fetch(AnonRpcRequest(server.url()))
            val chunks = mutableListOf<String>()
            response.body.asFlow().collect { chunk ->
                chunks += chunk.decodeToString()
                repeat(3) {
                    System.gc()
                    System.runFinalization()
                }
                rest.countDown()
            }
            assertEquals(listOf("first", "rest"), chunks)
        }
    }

    @Test
    fun checksForwardedEntries() = runBlocking<Unit> {
        LocalServer { socket ->
            socket.readHead()
            socket.write("HTTP/1.1 200 OK\r\ncontent-length: 2\r\n\r\nok")
        }.use { server ->
            val worker = AnonRpcWorker.direct()
            val fields = listOf(
                "anonOptions" to AnonRpcValue.Map(listOf("isolationKey" to AnonRpcValue.Text("account-1"))),
                "bytes" to AnonRpcValue.Bytes(byteArrayOf(1, 2)),
            )
            val response = worker.fetch(AnonRpcRequest(server.url(), fields = fields))
            assertEquals("ok", response.body.bytes().decodeToString())

            // The crate reads `anonOptions.isolationKey` from the entries that crossed.
            val unkeyed = listOf("anonOptions" to AnonRpcValue.Map(listOf("isolationKey" to AnonRpcValue.Number(7.0))))
            assertCode(ErrorCode.UNSUPPORTED) { worker.fetch(AnonRpcRequest(server.url(), fields = unkeyed)) }
            assertCode(ErrorCode.UNSUPPORTED) {
                worker.fetch(AnonRpcRequest(server.url(), fields = listOf("method" to AnonRpcValue.Text("PUT"))))
            }
        }
    }

    @Test
    fun readsARetainedLogEntryAfterClose() = runBlocking<Unit> {
        val worker = AnonRpcWorker.direct()
        worker.ready()
        assertEquals(listOf(LogArg.Text("Tor is ready")), worker.acceptLog().args)
        // A cancelled take consumes nothing.
        val cancelled = async(Dispatchers.IO) { worker.acceptLog() }
        delay(100)
        cancelled.cancel()
        try {
            cancelled.await()
            fail("the cancelled take returned an entry")
        } catch (_: CancellationException) {
        }
        worker.close()
        assertEquals(listOf(LogArg.Text("worker closed")), worker.acceptLog().args)
        assertCode(ErrorCode.CLOSED) { worker.acceptLog() }
    }

    private fun directStart() = AnonRpcWorker.Start.Direct

    /** A server that answers every request `ok`. */
    private fun okServer() = LocalServer { socket ->
        socket.readHead()
        socket.write("HTTP/1.1 200 OK\r\ncontent-length: 2\r\n\r\nok")
    }

    private suspend fun AnonRpcWorker.text(url: String) = fetch(AnonRpcRequest(url)).body.bytes().decodeToString()

    @Test
    fun aReplacingWorkerAnswersAfterAFailedCall() = runBlocking<Unit> {
        val worker = AnonRpcWorker.replacing(directStart(), callTimeoutMillis = 5_000)
        // Nothing listens on port 1, so the first call fails; the crate's tests cover replacement.
        try {
            worker.text("http://127.0.0.1:1/")
            fail("expected the call to fail")
        } catch (_: AnonRpcException) {
        }
        okServer().use { server -> assertEquals("ok", worker.text(server.url())) }
        assertCode(ErrorCode.UNSUPPORTED) { worker.acceptLog() }
        worker.close()
    }

    @Test
    fun aPoolGivesEachKeyOneGroupAndClosesThemAll() = runBlocking<Unit> {
        val pool = WorkerPool(directStart(), maxWorkers = 1)
        okServer().use { server ->
            assertEquals("ok", pool.group("a").text(server.url()))
            // Another worker for the key serves the same group; with a budget
            // of one, another group's worker would wait.
            val again = pool.group("a", idleCloseMillis = 60_000, callTimeoutMillis = 60_000)
            assertEquals("ok", again.text(server.url()))
            pool.close()
            assertCode(ErrorCode.CLOSED) { again.text(server.url()) }
            assertCode(ErrorCode.CLOSED) { pool.group("b") }
        }
    }

    @Test
    fun aPoolRefusesABudgetItCannotKeep() = runBlocking<Unit> {
        assertCode(ErrorCode.UNSUPPORTED) { WorkerPool(directStart(), maxWorkers = 0) }
        assertCode(ErrorCode.UNSUPPORTED) { WorkerPool(directStart(), maxWorkers = 1, spare = 2) }
        assertCode(ErrorCode.UNSUPPORTED) { WorkerPool(directStart(), maxWorkers = 1, idleCloseMillis = -1) }
    }

    /** Assert that [block] fails with the refusal of a bundle start, which names the starts this build runs. */
    private suspend fun assertRefusesBundles(block: suspend () -> Unit) {
        val error = assertCode(ErrorCode.UNSUPPORTED, block)
        assertTrue(error.message!!, "start with tor, nym, nox or direct" in error.message!!)
    }

    @Test
    fun aReplacingWorkerAndAPoolRefuseABundleStart() = runBlocking<Unit> {
        val starts = listOf(
            WorkerStart(specifier = SpecifierInit("0x4fd77be300f31c5fe6ab266d35d27750a3478d27")),
            WorkerStart(bundle = WorkerSettings()),
        )
        for (start in starts) {
            assertRefusesBundles { AnonRpcWorker.replacing(ReplacingInit(start)) }
            assertRefusesBundles { WorkerPool.fromWire(PoolInit(start, 1.0)) }
        }
    }
}
