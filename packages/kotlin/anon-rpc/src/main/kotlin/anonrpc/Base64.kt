package anonrpc

/**
 * Standard, padded base64 (RFC 4648 §4), in which the wire carries bodies
 * and bytes. [decode] takes exactly the texts the Rust codec's `ct-base64`
 * takes: the canonical encoding, with its padding and no bits set past the
 * last byte.
 */
internal object Base64 {
    private const val ALPHABET = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"
    private const val PAD = '='

    /** The value of each ASCII symbol, or -1 for one outside the alphabet. */
    private val VALUES = IntArray(128) { -1 }.also { values ->
        ALPHABET.forEachIndexed { value, symbol -> values[symbol.code] = value }
    }

    fun encode(bytes: ByteArray): String {
        val out = StringBuilder((bytes.size + 2) / 3 * 4)
        for (start in bytes.indices step 3) {
            val count = minOf(3, bytes.size - start)
            var group = 0
            for (i in 0 until 3) {
                group = group shl 8 or (if (i < count) bytes[start + i].toInt() and 0xff else 0)
            }
            for (i in 0 until 4) {
                out.append(if (i <= count) ALPHABET[group ushr (18 - 6 * i) and 63] else PAD)
            }
        }
        return out.toString()
    }

    /** The bytes of [text], or null when it is not canonical standard, padded base64. */
    fun decode(text: String): ByteArray? {
        if (text.length % 4 != 0) return null
        val padding = when {
            text.endsWith("==") -> 2
            text.endsWith(PAD) -> 1
            else -> 0
        }
        val out = ByteArray(text.length / 4 * 3 - padding)
        val symbols = text.length - padding
        for (start in text.indices step 4) {
            var group = 0
            for (i in 0 until 4) {
                val index = start + i
                val value = if (index < symbols) valueOf(text[index]) else 0
                if (value < 0) return null
                group = group shl 6 or value
            }
            val count = minOf(3, out.size - start / 4 * 3)
            // The bits past the last byte of a padded group are zero in the canonical encoding.
            if (group and ((1 shl (8 * (3 - count))) - 1) != 0) return null
            for (i in 0 until count) out[start / 4 * 3 + i] = (group ushr (16 - 8 * i)).toByte()
        }
        return out
    }

    private fun valueOf(symbol: Char): Int = if (symbol.code < VALUES.size) VALUES[symbol.code] else -1
}
