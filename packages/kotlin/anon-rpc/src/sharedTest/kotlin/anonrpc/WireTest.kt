package anonrpc

import kotlinx.coroutines.runBlocking
import org.json.JSONArray
import org.json.JSONObject
import org.junit.Assert.assertEquals
import org.junit.Assert.assertTrue
import org.junit.Assert.fail
import org.junit.Rule
import org.junit.Test
import org.junit.rules.TemporaryFolder

/**
 * The generated codecs against the wire catalog's conformance cases, and
 * header fields through a direct worker against the shared header cases. It
 * runs on the host JVM and on a device.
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
                    // The crate keeps fields in wire order, so the ordered lane's
                    // expectations hold name by name: each name's values, in order.
                    val fields = response.headers.filter { it.first != "content-length" }
                    assertEquals(name, byName(Wire.pairs(fields)), byName(case.get("ordered")))
                    val received = Wire.parse(response.body.bytes(), name)
                    assertEquals(name, byName(received), byName(case.get("received")))
                }
            }
        }
        worker.close()
    }
}

private fun objects(array: JSONArray) = List(array.length()) { array.getJSONObject(it) }

/** Each field name of a JSON list of pairs, with its values in order. */
private fun byName(json: Any?): Map<String, List<String>> {
    val pairs = json as JSONArray
    return (0 until pairs.length()).map { pairs.getJSONArray(it) }
        .groupBy({ it.getString(0) }, { it.getString(1) })
}

/** Whether two JSON trees are equal, comparing numbers by value and objects without regard to field order. */
private fun same(a: Any?, b: Any?): Boolean = when {
    a is Number && b is Number -> a.toDouble() == b.toDouble()
    a is JSONArray && b is JSONArray -> a.length() == b.length() && (0 until a.length()).all { same(a.get(it), b.get(it)) }
    a is JSONObject && b is JSONObject ->
        a.length() == b.length() && a.keys().asSequence().all { b.has(it) && same(a.get(it), b.get(it)) }
    else -> a == b
}
