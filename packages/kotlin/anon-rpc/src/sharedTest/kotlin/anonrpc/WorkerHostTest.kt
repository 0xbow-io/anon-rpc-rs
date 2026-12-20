package anonrpc

import anonrpc.generated.ErrorCode
import java.net.Socket
import java.util.concurrent.CountDownLatch
import kotlinx.coroutines.CancellationException
import kotlinx.coroutines.CompletableDeferred
import kotlinx.coroutines.Dispatchers
import kotlinx.coroutines.async
import kotlinx.coroutines.delay
import kotlinx.coroutines.flow.flow
import kotlinx.coroutines.launch
import kotlinx.coroutines.runBlocking
import kotlinx.coroutines.withContext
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

    @Test
    fun cancellingAFetchEndsTheTransfer() = runBlocking<Unit> {
        val asked = CountDownLatch(1)
        val closed = CountDownLatch(1)
        LocalServer { socket ->
            socket.readHead()
            asked.countDown()
            socket.awaitClose()
            closed.countDown()
        }.use { server ->
            val fetch = async { AnonRpcWorker.direct().fetch(AnonRpcRequest(server.url())) }
            assertTrue(withContext(Dispatchers.IO) { asked.fired() })
            fetch.cancel()
            // The server never answered; its connection closes when the native operation is cancelled.
            assertTrue(withContext(Dispatchers.IO) { closed.fired() })
        }
    }

    @Test
    fun cancellingABlockedReadEndsTheTransfer() = runBlocking<Unit> {
        val closed = CountDownLatch(1)
        LocalServer { socket ->
            chunkedFirst(socket)
            socket.awaitClose()
            closed.countDown()
        }.use { server ->
            val response = AnonRpcWorker.direct().fetch(AnonRpcRequest(server.url()))
            val first = CompletableDeferred<Unit>()
            val read = launch { response.body.asFlow().collect { first.complete(Unit) } }
            first.await()
            delay(100)
            read.cancel()
            read.join()
            assertTrue(closed.fired())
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
            val again = pool.group("a", idleCloseMillis = 60_000)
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
        assertTrue(error.message!!, "start with tor or direct" in error.message!!)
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
