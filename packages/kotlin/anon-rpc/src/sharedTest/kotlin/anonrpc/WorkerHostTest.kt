package anonrpc

import anonrpc.generated.ErrorCode
import java.io.IOException
import java.net.InetAddress
import java.net.ServerSocket
import java.net.Socket
import java.util.concurrent.CountDownLatch
import java.util.concurrent.TimeUnit
import kotlin.concurrent.thread
import kotlinx.coroutines.CancellationException
import kotlinx.coroutines.CompletableDeferred
import kotlinx.coroutines.Dispatchers
import kotlinx.coroutines.async
import kotlinx.coroutines.delay
import kotlinx.coroutines.flow.flow
import kotlinx.coroutines.launch
import kotlinx.coroutines.runBlocking
import kotlinx.coroutines.withContext
import org.json.JSONObject
import org.junit.Assert.assertEquals
import org.junit.Assert.assertTrue
import org.junit.Assert.fail
import org.junit.Rule
import org.junit.Test
import org.junit.rules.TemporaryFolder

/** A test resource: a fixture of the anon-rpc crate's worker host tests, or a wire conformance file. */
internal fun fixture(name: String) =
    WorkerHostTest::class.java.classLoader!!.getResourceAsStream(name)!!.use { it.readBytes() }

/** A server on 127.0.0.1 that hands each connection to [handle] on a thread of its own. */
internal class LocalServer(handle: (Socket) -> Unit) : AutoCloseable {
    private val server = ServerSocket(0, 16, InetAddress.getByName("127.0.0.1"))

    init {
        thread(isDaemon = true) {
            while (true) {
                val socket = try {
                    server.accept()
                } catch (_: IOException) {
                    return@thread
                }
                thread(isDaemon = true) { socket.use(handle) }
            }
        }
    }

    fun url(path: String = "/") = "http://127.0.0.1:${server.localPort}$path"

    override fun close() = server.close()
}

internal fun Socket.readHead(): String {
    val head = StringBuilder()
    while (!head.endsWith("\r\n\r\n")) {
        val byte = getInputStream().read()
        if (byte < 0) break
        head.append(byte.toChar())
    }
    return head.toString()
}

/** Read the body of a request whose head is [head]. */
private fun Socket.readBody(head: String): ByteArray {
    val length = Regex("content-length: (\\d+)").find(head.lowercase())?.groupValues?.get(1)?.toInt() ?: 0
    return ByteArray(length).also { java.io.DataInputStream(getInputStream()).readFully(it) }
}

internal fun Socket.write(text: String) {
    getOutputStream().write(text.toByteArray())
    getOutputStream().flush()
}

private fun Socket.awaitClose() {
    val buffer = ByteArray(4096)
    try {
        while (getInputStream().read(buffer) >= 0) {
        }
    } catch (_: IOException) {
    }
}

private fun CountDownLatch.fired() = await(10, TimeUnit.SECONDS)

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

    @Test
    fun aMalformedExpectedWorkerHashIsUnsupported() = runBlocking<Unit> {
        val mainnet = RpcProvider { _, _ -> "\"0x1\"" }
        assertCode(ErrorCode.UNSUPPORTED) {
            AnonRpcWorker(ADDRESS, mainnet, folder.newFolder(), expectedWorkerHash = "0x1234")
        }
    }

    @Test
    fun aSpecifierChainIdBelowOneIsUnsupported() = runBlocking<Unit> {
        val mainnet = RpcProvider { _, _ -> "\"0x1\"" }
        for (id in listOf(0L, -1L)) {
            assertCode(ErrorCode.UNSUPPORTED) { AnonRpcWorker(ADDRESS, mainnet, folder.newFolder(), specifierChainId = id) }
        }
    }

    @Test
    fun theUrlProviderPostsAJsonRpcRequest() = runBlocking<Unit> {
        val received = CompletableDeferred<JSONObject>()
        LocalServer { socket ->
            received.complete(JSONObject(socket.readBody(socket.readHead()).decodeToString()))
            val reply = """{"jsonrpc":"2.0","id":1,"result":"0xabc"}"""
            socket.write("HTTP/1.1 200 OK\r\ncontent-length: ${reply.length}\r\n\r\n$reply")
        }.use { server ->
            val result = withContext(Dispatchers.IO) { RpcProvider.url(server.url()).request("eth_call", "[1]") }
            assertEquals("\"0xabc\"", result)
            val request = received.await()
            assertEquals("eth_call", request.getString("method"))
            assertEquals(1, request.getJSONArray("params").getInt(0))
        }
    }

    @Test
    fun aJsonRpcErrorFailsTheUrlProvider() = runBlocking<Unit> {
        LocalServer { socket ->
            socket.readBody(socket.readHead())
            val reply = """{"jsonrpc":"2.0","id":1,"error":{"code":-32000,"message":"rate limited"}}"""
            socket.write("HTTP/1.1 200 OK\r\ncontent-length: ${reply.length}\r\n\r\n$reply")
        }.use { server ->
            assertCode(ErrorCode.NETWORK_ERROR) {
                withContext(Dispatchers.IO) { RpcProvider.url(server.url()).request("eth_call", "[]") }
            }
        }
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

    @Test
    fun aSpecifierDocumentWithChainIdZeroIsUnsupported() = runBlocking<Unit> {
        val mainnet = RpcProvider { _, _ -> "\"0x1\"" }
        val init = SpecifierInit(ADDRESS, specifierChainId = 0, storageDir = folder.newFolder().path)
        assertCode(ErrorCode.UNSUPPORTED) { AnonRpcWorker.specifier(init, mainnet) }
    }

    companion object {
        const val ADDRESS = "0x4fd77be300f31c5fe6ab266d35d27750a3478d27"
    }

    @Test
    fun anOkHttpCallStreamsItsResponseThroughTheWorker() {
        val rest = CountDownLatch(1)
        LocalServer { socket ->
            socket.readHead()
            socket.write("HTTP/1.1 201 Created\r\nx-a: 1\r\ntransfer-encoding: chunked\r\n\r\n5\r\nfirst\r\n")
            rest.fired()
            socket.write("4\r\nrest\r\n0\r\n\r\n")
        }.use { server ->
            val request = okhttp3.Request.Builder().url(server.url()).build()
            AnonRpcWorker.direct().okHttpClient().newCall(request).execute().use { response ->
                assertEquals(201, response.code)
                assertEquals("1", response.header("x-a"))
                val source = response.body!!.source()
                assertEquals("first", source.readUtf8(5))
                rest.countDown()
                assertEquals("rest", source.readUtf8())
            }
        }
    }

    @Test
    fun cancellingAnOkHttpCallCancelsItsFetch() {
        val arrived = CountDownLatch(1)
        val closed = CountDownLatch(1)
        LocalServer { socket ->
            socket.readHead()
            arrived.countDown()
            socket.awaitClose()
            closed.countDown()
        }.use { server ->
            val call = AnonRpcWorker.direct().okHttpClient().newCall(okhttp3.Request.Builder().url(server.url()).build())
            thread {
                if (arrived.fired()) call.cancel()
            }
            try {
                call.execute()
                fail("the call was not cancelled")
            } catch (error: AnonRpcException) {
                assertEquals(ErrorCode.CANCELLED, error.code)
            }
            assertTrue("the transfer ends", closed.fired())
        }
    }

    @Test
    fun closingAnOkHttpResponseEndsItsTransfer() {
        val closed = CountDownLatch(1)
        LocalServer { socket ->
            chunkedFirst(socket)
            socket.awaitClose()
            closed.countDown()
        }.use { server ->
            val response = AnonRpcWorker.direct().okHttpClient()
                .newCall(okhttp3.Request.Builder().url(server.url()).build()).execute()
            assertEquals("first", response.body!!.source().readUtf8(5))
            response.close()
            assertTrue("the transfer ends", closed.fired())
        }
    }
}
