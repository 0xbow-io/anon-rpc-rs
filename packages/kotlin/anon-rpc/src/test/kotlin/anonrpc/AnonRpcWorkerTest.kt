package anonrpc

import anonrpc.generated.ErrorCode
import java.io.File
import kotlinx.coroutines.runBlocking
import org.junit.Assert.assertEquals
import org.junit.Assert.assertTrue
import org.junit.Assert.fail
import org.junit.Rule
import org.junit.Test
import org.junit.rules.TemporaryFolder

class AnonRpcWorkerTest {
    @get:Rule
    val folder = TemporaryFolder()

    /** Fresh Tor directories, never the user's own. */
    private fun worker() = AnonRpcWorker.tor(TorConfig(folder.newFolder("state"), folder.newFolder("cache")))

    private suspend fun assertCode(code: ErrorCode, block: suspend () -> Unit) {
        try {
            block()
            fail("expected $code")
        } catch (error: AnonRpcException) {
            assertEquals(code, error.code)
        }
    }

    @Test
    fun constructsAndClosesTwice() {
        val worker = worker()
        worker.close()
        worker.close()
    }

    @Test
    fun failsWithClosedAfterClose() = runBlocking {
        val worker = worker()
        worker.close()

        assertCode(ErrorCode.CLOSED) { worker.ready() }
        assertCode(ErrorCode.CLOSED) { worker.fetch(AnonRpcRequest("https://example.com/")) }
    }

    @Test
    fun rejectsAnFtpUrl() = runBlocking {
        val worker = worker()
        assertCode(ErrorCode.UNSUPPORTED) { worker.fetch(AnonRpcRequest("ftp://example.com/")) }
        worker.close()
    }

    @Test
    fun errorCodesAreTheRustCodes() {
        // The codes `ErrorCode::as_str` spells, in variant order.
        val source = File("../../../crates/anon-rpc/src/error.rs").readText()
        val body = source.substringAfter("pub fn as_str").substringBefore("\n        }\n")
        val rust = body.lines().mapNotNull { line -> line.split('"').getOrNull(1) }

        assertEquals(rust, ErrorCode.entries.map { it.code })
    }

    @Test
    fun aFailureThatDoesNotParseIsReportedByItsStatus() {
        // Status 4 is timeout.
        for (json in listOf(null, ByteArray(0), "{\"code\":".toByteArray())) {
            try {
                checkStatus(4, arrayOf(json))
                fail("expected a failure")
            } catch (error: AnonRpcException) {
                assertEquals(ErrorCode.TIMEOUT, error.code)
                assertEquals("anon-rpc status 4", error.message)
            }
        }
    }

    @Test
    fun theReadmeQuickStartIsTheCompiledOne() {
        val readme = File("../README.md").readText()
        val fence = readme.substringAfter("## Quick start").substringAfter("```kotlin\n").substringBefore("```\n")
        val lines = fence.lines().dropLast(1)
        assertTrue(lines.size <= 32)

        // QuickStart.kt holds the same statements, indented inside a function.
        val compiled = File("src/test/kotlin/anonrpc/QuickStart.kt").readText()
        val body = compiled.substringAfter("(context: Context) {\n").lines().dropLast(2)
            .map { it.removePrefix("    ") }
        assertEquals(lines, body)
    }
}
