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
import kotlinx.coroutines.awaitCancellation
import kotlinx.coroutines.delay
import kotlinx.coroutines.flow.flow
import kotlinx.coroutines.launch
import kotlinx.coroutines.runBlocking
import kotlinx.coroutines.withContext
import org.json.JSONArray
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

/** The keccak256 of a worker fixture, from the fixtures' manifest. */
internal fun workerHash(name: String): String =
    JSONObject(fixture("manifest.json").decodeToString()).getJSONObject("workers").getString(name)

/** A server on 127.0.0.1 that hands each connection to [handle] on a thread of its own. */
private class LocalServer(handle: (Socket) -> Unit) : AutoCloseable {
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

private fun Socket.readHead(): String {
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

private fun Socket.write(text: String) {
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

/** The ABI encoding of a `string[]` return, as hex. */
private fun abiStrings(strings: List<String>): String {
    fun word(n: Int) = "%064x".format(n)
    val out = StringBuilder(word(32) + word(strings.size))
    val bodies = StringBuilder()
    for (string in strings) {
        out.append(word(strings.size * 32 + bodies.length / 2))
        val bytes = string.toByteArray()
        bodies.append(word(bytes.size)).append(bytes.joinToString("") { "%02x".format(it) })
        while (bodies.length % 64 != 0) bodies.append("00")
    }
    return "0x$out$bodies"
}

/**
 * The embedded worker host through the shipped C ABI, against local servers.
 * It runs on the host JVM and on a device.
 */
class WorkerHostTest {
    @get:Rule
    val folder = TemporaryFolder()

    private val streaming = fixture("streaming-worker.js")

    private fun worker(source: ByteArray, config: AnonRpcValue? = null) =
        AnonRpcWorker(source, folder.newFolder(), config, allowPrivateNetworks = true)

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
            val response = worker(streaming).fetch(AnonRpcRequest(server.url()))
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
            val worker = worker(streaming)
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
            val fetch = async { worker(streaming).fetch(AnonRpcRequest(server.url())) }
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
            val response = worker(streaming).fetch(AnonRpcRequest(server.url()))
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
            worker(streaming).fetch(AnonRpcRequest(server.url())).close()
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
            val response = worker(streaming).fetch(AnonRpcRequest(server.url("/start")))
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
            val response = worker(streaming).fetch(AnonRpcRequest(server.url()))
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
    fun deliversTypedConfig() = runBlocking<Unit> {
        val echo = """
            (async () => {
              anonRpcWorker.signalReady();
              const call = await anonRpcWorker.acceptCall();
              const c = anonRpcWorker.config;
              const out = {
                bytes: [...c.bytes], list: c.list, map: c.map,
                exact: [Object.hasOwn(c, "u") && c.u === undefined, Number.isNaN(c.nan), Object.is(c.zero, -0), c.buffer instanceof ArrayBuffer],
              };
              call.respond({ status: 200, headers: [], body: new TextEncoder().encode(JSON.stringify(out)) });
            })();
        """.trimIndent().toByteArray()
        val config = AnonRpcValue.Map(
            listOf(
                "bytes" to AnonRpcValue.Bytes(byteArrayOf(1, 2, -1)),
                "list" to AnonRpcValue.Array(
                    listOf(AnonRpcValue.Number(1.5), AnonRpcValue.Text("two"), AnonRpcValue.Null, AnonRpcValue.Bool(true)),
                ),
                "map" to AnonRpcValue.Map(listOf("\$bytes" to AnonRpcValue.Text("x"))),
                "u" to AnonRpcValue.Undefined,
                "nan" to AnonRpcValue.Number(Double.NaN),
                "zero" to AnonRpcValue.Number(-0.0),
                "buffer" to AnonRpcValue.ArrayBuffer(byteArrayOf(7)),
            ),
        )
        val response = worker(echo, config).fetch(AnonRpcRequest("http://x.invalid/"))
        val json = JSONObject(response.body.bytes().decodeToString())
        assertEquals("[1,2,255]", json.getJSONArray("bytes").toString())
        assertEquals("[1.5,\"two\",null,true]", json.getJSONArray("list").toString())
        assertEquals("x", json.getJSONObject("map").getString("\$bytes"))
        assertEquals("[true,true,true,true]", json.getJSONArray("exact").toString())
    }

    @Test
    fun deliversForwardedEntries() = runBlocking<Unit> {
        val echo = """
            (async () => {
              anonRpcWorker.signalReady();
              for (;;) {
                const call = await anonRpcWorker.acceptCall();
                const i = call.requestInit;
                const out = { key: i.anonOptions.isolationKey, bytes: [...i.bytes], method: i.method, mode: i.mode, nan: Number.isNaN(i.n) };
                call.respond({ status: 200, headers: [], body: new TextEncoder().encode(JSON.stringify(out)) });
              }
            })();
        """.trimIndent().toByteArray()
        val worker = worker(echo)
        val fields = listOf(
            "anonOptions" to AnonRpcValue.Map(listOf("isolationKey" to AnonRpcValue.Text("account-1"))),
            "bytes" to AnonRpcValue.Bytes(byteArrayOf(1, 2)),
            "mode" to AnonRpcValue.Text("cors"),
            "n" to AnonRpcValue.Number(Double.NaN),
        )
        val response = worker.fetch(AnonRpcRequest("http://x.invalid/", fields = fields))
        val json = JSONObject(response.body.bytes().decodeToString())
        assertEquals("account-1", json.getString("key"))
        assertEquals("[1,2]", json.getJSONArray("bytes").toString())
        assertEquals("GET", json.getString("method"))
        assertEquals("cors", json.getString("mode"))
        assertEquals(true, json.getBoolean("nan"))

        assertCode(ErrorCode.UNSUPPORTED) {
            worker.fetch(AnonRpcRequest("http://x.invalid/", fields = listOf("method" to AnonRpcValue.Text("PUT"))))
        }
    }

    @Test
    fun aRejectedCallKeepsItsWorkerCode() = runBlocking<Unit> {
        val failing = """
            (async () => {
              anonRpcWorker.signalReady();
              const call = await anonRpcWorker.acceptCall();
              call.respond(Promise.reject(Object.assign(new Error("chain 7"), { code: "unsupported-chain" })));
            })();
        """.trimIndent().toByteArray()
        val error = assertCode(ErrorCode.INTERNAL_ERROR) {
            worker(failing).fetch(AnonRpcRequest("http://x.invalid/"))
        }
        assertEquals("unsupported-chain", error.workerCode)
    }

    @Test
    fun aRejectedCallKeepsItsDetails() = runBlocking<Unit> {
        val failing = """
            (async () => {
              anonRpcWorker.signalReady();
              const call = await anonRpcWorker.acceptCall();
              call.respond(Promise.reject(
                Object.assign(new Error("x"), { code: "network-error", torKind: "RemoteStreamError" })
              ));
            })();
        """.trimIndent().toByteArray()
        val error = assertCode(ErrorCode.NETWORK_ERROR) {
            worker(failing).fetch(AnonRpcRequest("http://x.invalid/"))
        }
        assertEquals(AnonRpcValue.Text("RemoteStreamError"), error.details["torKind"])
    }

    @Test
    fun readsARetainedLogEntryAfterClose() = runBlocking<Unit> {
        // The guest logs once a call arrives, so the first take is pending.
        val worker = worker(
            """
            (async () => {
              anonRpcWorker.signalReady();
              const call = await anonRpcWorker.acceptCall();
              anonRpcWorker.log.info("retained");
              call.respond({ status: 204, headers: [], body: new Uint8Array() });
            })();
            """.toByteArray(),
        )
        worker.ready()
        // A cancelled take consumes nothing.
        val cancelled = async(Dispatchers.IO) { worker.acceptLog() }
        delay(100)
        cancelled.cancel()
        try {
            cancelled.await()
            fail("the cancelled take returned an entry")
        } catch (_: CancellationException) {
        }
        worker.fetch(AnonRpcRequest("http://x.invalid/")).close()
        worker.close()
        assertEquals(listOf(LogArg.Text("retained")), worker.acceptLog().args)
        assertEquals(listOf(LogArg.Text("worker closed")), worker.acceptLog().args)
        assertCode(ErrorCode.CLOSED) { worker.acceptLog() }
    }

    @Test
    fun aProviderAnswersTheSpecifierRead() = runBlocking<Unit> {
        val bundle = fixture("passthrough-worker.js")
        LocalServer { socket ->
            socket.readHead()
            socket.write("HTTP/1.1 200 OK\r\ncontent-length: ${bundle.size}\r\n\r\n")
            socket.getOutputStream().write(bundle)
        }.use { resolver ->
            LocalServer { socket ->
                socket.readHead()
                socket.write("HTTP/1.1 200 OK\r\ncontent-length: 2\r\n\r\nok")
            }.use { target ->
                val provider = RpcProvider { _, params ->
                    val call = JSONArray(params).getJSONObject(0)
                    assertEquals(ADDRESS, call.getString("to"))
                    val result = if (call.getString("data") == "0x3898587d") PASSTHROUGH_HASH else abiStrings(listOf(resolver.url("/w.js")))
                    "\"$result\""
                }
                val worker = AnonRpcWorker(ADDRESS, provider, folder.newFolder(), allowPrivateNetworks = true)
                worker.ready()
                assertEquals("ok", worker.fetch(AnonRpcRequest(target.url())).body.bytes().decodeToString())
            }
        }
    }

    @Test
    fun aProviderFailureFailsReady() = runBlocking<Unit> {
        val failing = RpcProvider { _, _ -> throw IOException("rate limited") }
        val error = assertCode(ErrorCode.NETWORK_ERROR) { AnonRpcWorker(ADDRESS, failing, folder.newFolder()).ready() }
        assertEquals("rate limited", error.message)
        assertCode(ErrorCode.UNSUPPORTED) { AnonRpcWorker("0x1234", failing, folder.newFolder()) }
    }

    @Test
    fun aMalformedExpectedWorkerHashIsUnsupported() = runBlocking<Unit> {
        val mainnet = RpcProvider { _, _ -> "\"0x1\"" }
        assertCode(ErrorCode.UNSUPPORTED) {
            AnonRpcWorker(ADDRESS, mainnet, folder.newFolder(), expectedWorkerHash = "0x1234")
        }
    }

    @Test
    fun specifierChainIdRefusesAProviderOnAnotherChain() = runBlocking<Unit> {
        val methods = java.util.Collections.synchronizedList(mutableListOf<String>())
        val mainnet = RpcProvider { method, _ ->
            methods.add(method)
            "\"0x1\""
        }
        val error = assertCode(ErrorCode.PROTOCOL_ERROR) {
            AnonRpcWorker(ADDRESS, mainnet, folder.newFolder(), specifierChainId = 11_155_111).ready()
        }
        assertEquals("the bootstrap RPC is on chain 1, but the specifier is published on chain 11155111", error.message)
        assertEquals(listOf("eth_chainId"), methods.toList())
        for (id in listOf(0L, -1L)) {
            assertCode(ErrorCode.UNSUPPORTED) { AnonRpcWorker(ADDRESS, mainnet, folder.newFolder(), specifierChainId = id) }
        }
    }

    @Test
    fun closeDuringAnOutstandingProviderRequest() = runBlocking<Unit> {
        val asked = CountDownLatch(1)
        val silent = RpcProvider { _, _ ->
            asked.countDown()
            runBlocking { awaitCancellation() }
        }
        val worker = AnonRpcWorker(ADDRESS, silent, folder.newFolder())
        assertTrue(asked.fired())
        worker.close()
        assertCode(ErrorCode.CLOSED) { worker.ready() }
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

    private fun passthroughStart() =
        AnonRpcWorker.Start.Bundle(fixture("passthrough-worker.js"), folder.newFolder(), allowPrivateNetworks = true)

    /** A server that answers every request `ok`. */
    private fun okServer() = LocalServer { socket ->
        socket.readHead()
        socket.write("HTTP/1.1 200 OK\r\ncontent-length: 2\r\n\r\nok")
    }

    private suspend fun AnonRpcWorker.text(url: String) = fetch(AnonRpcRequest(url)).body.bytes().decodeToString()

    @Test
    fun aReplacingWorkerAnswersAfterAFailedCall() = runBlocking<Unit> {
        val worker = AnonRpcWorker.replacing(passthroughStart(), callTimeoutMillis = 5_000)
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
    fun aReplacingSpecifierWorkerReadsThroughItsProvider() = runBlocking<Unit> {
        val bundle = fixture("passthrough-worker.js")
        LocalServer { socket ->
            socket.readHead()
            socket.write("HTTP/1.1 200 OK\r\ncontent-length: ${bundle.size}\r\n\r\n")
            socket.getOutputStream().write(bundle)
        }.use { resolver ->
            val provider = RpcProvider { _, params ->
                val call = JSONArray(params).getJSONObject(0)
                val result = if (call.getString("data") == "0x3898587d") PASSTHROUGH_HASH else abiStrings(listOf(resolver.url("/w.js")))
                "\"$result\""
            }
            val start = AnonRpcWorker.Start.Specifier(ADDRESS, provider, folder.newFolder(), allowPrivateNetworks = true)
            val worker = AnonRpcWorker.replacing(start)
            worker.ready()
            okServer().use { server -> assertEquals("ok", worker.text(server.url())) }
            worker.close()
        }
    }

    @Test
    fun aPoolGivesEachKeyOneGroupAndClosesThemAll() = runBlocking<Unit> {
        val pool = WorkerPool(passthroughStart(), maxWorkers = 1)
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
        assertCode(ErrorCode.UNSUPPORTED) { WorkerPool(passthroughStart(), maxWorkers = 0) }
        assertCode(ErrorCode.UNSUPPORTED) { WorkerPool(passthroughStart(), maxWorkers = 1, spare = 2) }
        assertCode(ErrorCode.UNSUPPORTED) { WorkerPool(passthroughStart(), maxWorkers = 1, idleCloseMillis = -1) }
    }

    @Test
    fun aBundleDocumentStartsAWorker() = runBlocking<Unit> {
        val settings = WorkerSettings(storageDir = folder.newFolder().path, allowPrivateNetworks = true)
        val worker = AnonRpcWorker.bundle(settings, fixture("passthrough-worker.js"))
        worker.ready()
        okServer().use { server -> assertEquals("ok", worker.text(server.url())) }
        worker.close()
    }

    @Test
    fun aSpecifierDocumentStartsAWorker() = runBlocking<Unit> {
        val bundle = fixture("passthrough-worker.js")
        LocalServer { socket ->
            socket.readHead()
            socket.write("HTTP/1.1 200 OK\r\ncontent-length: ${bundle.size}\r\n\r\n")
            socket.getOutputStream().write(bundle)
        }.use { resolver ->
            val provider = RpcProvider { _, params ->
                val call = JSONArray(params).getJSONObject(0)
                val result = if (call.getString("data") == "0x3898587d") PASSTHROUGH_HASH else abiStrings(listOf(resolver.url("/w.js")))
                "\"$result\""
            }
            val init = SpecifierInit(ADDRESS, storageDir = folder.newFolder().path, allowPrivateNetworks = true)
            val worker = AnonRpcWorker.specifier(init, provider)
            worker.ready()
            okServer().use { server -> assertEquals("ok", worker.text(server.url())) }
            worker.close()
        }
    }

    @Test
    fun aSpecifierDocumentWithChainIdZeroIsUnsupported() = runBlocking<Unit> {
        val mainnet = RpcProvider { _, _ -> "\"0x1\"" }
        val init = SpecifierInit(ADDRESS, specifierChainId = 0, storageDir = folder.newFolder().path)
        assertCode(ErrorCode.UNSUPPORTED) { AnonRpcWorker.specifier(init, mainnet) }
    }

    companion object {
        const val ADDRESS = "0x4fd77be300f31c5fe6ab266d35d27750a3478d27"

        val PASSTHROUGH_HASH: String = workerHash("passthrough-worker.js")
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
            worker(streaming).okHttpClient().newCall(request).execute().use { response ->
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
            val call = worker(streaming).okHttpClient().newCall(okhttp3.Request.Builder().url(server.url()).build())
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
            val response = worker(streaming).okHttpClient()
                .newCall(okhttp3.Request.Builder().url(server.url()).build()).execute()
            assertEquals("first", response.body!!.source().readUtf8(5))
            response.close()
            assertTrue("the transfer ends", closed.fired())
        }
    }
}
