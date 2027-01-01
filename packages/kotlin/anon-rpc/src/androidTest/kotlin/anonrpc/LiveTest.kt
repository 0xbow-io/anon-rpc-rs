package anonrpc

import androidx.test.ext.junit.runners.AndroidJUnit4
import androidx.test.platform.app.InstrumentationRegistry
import java.io.File
import java.util.UUID
import kotlinx.coroutines.CancellationException
import kotlinx.coroutines.async
import kotlinx.coroutines.delay
import kotlinx.coroutines.runBlocking
import kotlinx.coroutines.withTimeout
import org.json.JSONObject
import org.junit.AfterClass
import org.junit.Assert.assertEquals
import org.junit.Assert.assertTrue
import org.junit.Assert.fail
import org.junit.BeforeClass
import org.junit.Test
import org.junit.runner.RunWith

/** Checks against the live Tor, Nym and Nox networks and mainnet, on a device or emulator. */
@RunWith(AndroidJUnit4::class)
class LiveTest {
    companion object {
        private const val CHECK = "https://check.torproject.org/api/ip"
        private lateinit var worker: AnonRpcWorker

        @BeforeClass
        @JvmStatic
        fun start() {
            val root = freshRoot()
            worker = AnonRpcWorker.tor(TorConfig(File(root, "state"), File(root, "cache")))
            runBlocking { withTimeout(300_000) { worker.ready() } }
        }

        /** Directories of the test's own, never the app's. */
        private fun freshRoot(): File {
            val context = InstrumentationRegistry.getInstrumentation().targetContext
            return File(context.cacheDir, "anon-rpc-test-${UUID.randomUUID()}")
        }

        @AfterClass
        @JvmStatic
        fun stop() {
            worker.close()
        }
    }

    private fun isTor(body: String) = JSONObject(body).getBoolean("IsTor")

    @Test
    fun fetchGoesOverTor() = runBlocking {
        val response = worker.fetch(AnonRpcRequest(CHECK))
        assertEquals(200, response.status)
        assertEquals(CHECK, response.url)
        assertTrue(isTor(response.body.bytes().decodeToString()))
    }

    @Test
    fun coroutineCancellationCancelsAFetch() = runBlocking {
        val fetch = async { worker.fetch(AnonRpcRequest(CHECK)) }
        delay(20)
        fetch.cancel()
        try {
            fetch.await()
            fail("the fetch was not cancelled")
        } catch (_: CancellationException) {
        }
    }

    private suspend fun readsMainnetsChainId(worker: AnonRpcWorker) {
        val rpc = "https://ethereum-rpc.publicnode.com"
        val response = worker.fetch(
            AnonRpcRequest(
                rpc,
                "POST",
                listOf("content-type" to "application/json"),
                AnonRpcRequest.Body.Bytes("""{"jsonrpc":"2.0","id":1,"method":"eth_chainId","params":[]}""".toByteArray()),
            ),
        )
        assertEquals(200, response.status)
        assertTrue("\"result\":\"0x1\"" in response.body.bytes().decodeToString())
    }

    @Test
    fun readsMainnetsChainIdOverTor() = runBlocking { readsMainnetsChainId(worker) }

    @Test
    fun readsMainnetsChainIdOverNym() = runBlocking {
        val root = freshRoot()
        AnonRpcWorker.nym(NymConfig(File(root, "state"), File(root, "cache"))).use {
            withTimeout(120_000) { it.ready() }
            readsMainnetsChainId(it)
        }
    }

    @Test
    fun readsMainnetsChainIdOverTheNoxDemoNetwork() = runBlocking {
        val root = freshRoot()
        AnonRpcWorker.nox(NoxConfig(File(root, "state"), File(root, "cache"))).use {
            withTimeout(120_000) { it.ready() }
            readsMainnetsChainId(it)
        }
    }
}
