package anonrpc

import kotlinx.coroutines.runBlocking
import org.json.JSONArray
import org.json.JSONObject
import org.junit.Assert.assertArrayEquals
import org.junit.Assert.assertEquals
import org.junit.Assert.assertNull
import org.junit.Assert.assertTrue
import org.junit.Assert.fail
import org.junit.Rule
import org.junit.Test
import org.junit.rules.TemporaryFolder

/**
 * The generated codecs against the wire catalog's conformance cases, their
 * base64 against `ct-base64`'s known answers, and header fields through a
 * direct worker against the shared header cases. It runs on the host JVM and
 * on a device.
 */
class WireTest {
    @get:Rule
    val folder = TemporaryFolder()

    @Test
    fun theCodecsPassTheConformanceCases() {
        val types = JSONObject(fixture("wire.json").decodeToString()).getJSONObject("types")
        for (name in types.keys()) {
            val cases = types.getJSONObject(name)
            for (case in objects(cases.getJSONArray("valid"))) {
                val json = case.get("json")
                assertTrue("$name: ${case.getString("name")}", same(Wire.roundTrip(name, json), json))
            }
            for (case in objects(cases.optJSONArray("invalid") ?: JSONArray())) {
                try {
                    Wire.roundTrip(name, case.get("json"))
                    fail("$name: ${case.getString("name")} was accepted")
                } catch (_: AnonRpcException) {
                }
            }
        }
    }

    @Test
    fun base64HoldsTheKnownAnswers() {
        var checked = 0
        for (line in fixture("base64.txt").decodeToString().lines()) {
            val fields = line.split(' ')
            if (fields.size != 4 || fields[1] != "S" || fields[0] !in setOf("enc", "dec")) continue
            val (op, _, input, expected) = fields
            if (op == "enc") {
                assertEquals(line, octets(expected).toString(Charsets.ISO_8859_1), Base64.encode(octets(input)))
            } else {
                val decoded = Base64.decode(octets(input).toString(Charsets.ISO_8859_1))
                if (expected == "bad") assertNull(line, decoded) else assertArrayEquals(line, octets(expected), decoded)
            }
            checked += 1
        }
        assertEquals(BASE64_STANDARD_VECTORS, checked)
    }

    /**
     * Answers each request with the header fields it received, as a JSON
     * body, and with the response fields its `x-respond` field names. The
     * `host` field the client adds is left out.
     */
    private fun echo() = LocalServer { socket ->
        // One pass per request; the loop ends when the client closes the connection.
        while (true) {
            val head = socket.readHead()
            if (!head.endsWith("\r\n\r\n")) break
            val received = JSONArray()
            var respond = JSONArray()
            for (line in head.split("\r\n").drop(1).filter { ':' in it }) {
                val name = line.substringBefore(':').lowercase()
                val value = line.substringAfter(':').trim()
                when (name) {
                    "x-respond" -> respond = JSONArray(value)
                    "host" -> {}
                    else -> received.put(JSONArray(listOf(name, value)))
                }
            }
            val body = received.toString()
            val fields = (0 until respond.length()).joinToString("") {
                "${respond.getJSONArray(it).getString(0)}: ${respond.getJSONArray(it).getString(1)}\r\n"
            }
            socket.write("HTTP/1.1 200 OK\r\n${fields}content-length: ${body.toByteArray().size}\r\n\r\n$body")
        }
    }

    @Test
    fun headerFieldsKeepTheirOrderAndRepeatsInBothDirections() = runBlocking<Unit> {
        val cases = JSONObject(fixture("header-cases.json").decodeToString()).getJSONArray("cases")
        val worker = AnonRpcWorker.direct()
        echo().use { server ->
            for (case in objects(cases)) {
                val name = case.getString("name")
                val headers = Wire.pairs(case.get("request"), name) + ("x-respond" to case.get("response").toString())
                worker.fetch(AnonRpcRequest(server.url(), headers = headers)).use { response ->
                    val fields = response.headers.filter { it.first != "content-length" }
                    assertTrue(name, same(Wire.pairs(fields), case.get("ordered")))
                    val received = Wire.parse(response.body.bytes(), name)
                    assertTrue(name, same(received, case.get("received")))
                }
            }
        }
        worker.close()
    }
}

/** The encodes and decodes in the standard alphabet among `libs/ct/vectors/base64.txt`'s known answers. */
private const val BASE64_STANDARD_VECTORS = 3165

/** The bytes a vector writes in hex, "-" for none. */
private fun octets(hex: String): ByteArray =
    if (hex == "-") ByteArray(0) else ByteArray(hex.length / 2) { hex.substring(2 * it, 2 * it + 2).toInt(16).toByte() }

private fun objects(array: JSONArray) = List(array.length()) { array.getJSONObject(it) }

/** Whether two JSON trees are equal, comparing numbers by value and objects without regard to field order. */
private fun same(a: Any?, b: Any?): Boolean = when {
    a is Number && b is Number -> a.toDouble() == b.toDouble()
    a is JSONArray && b is JSONArray -> a.length() == b.length() && (0 until a.length()).all { same(a.get(it), b.get(it)) }
    a is JSONObject && b is JSONObject ->
        a.length() == b.length() && a.keys().asSequence().all { b.has(it) && same(a.get(it), b.get(it)) }
    else -> a == b
}
