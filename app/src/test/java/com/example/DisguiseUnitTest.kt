package com.example

import com.metashop.igweb.gate.LicenseGate
import org.junit.Assert.assertEquals
import org.junit.Assert.assertFalse
import org.junit.Assert.assertNotNull
import org.junit.Assert.assertTrue
import org.junit.Test
import java.io.ByteArrayInputStream
import java.io.ByteArrayOutputStream
import java.nio.charset.StandardCharsets
import java.util.Base64
import java.util.zip.GZIPInputStream

class DisguiseUnitTest {

    private fun decodeEmbeddedAsset(targetName: String): String {
        val gateCls = LicenseGate::class.java
        val ekField = gateCls.getDeclaredField("EK").apply { isAccessible = true }
        val namesField = gateCls.getDeclaredField("E_NAMES").apply { isAccessible = true }
        val chunksField = gateCls.getDeclaredField("E_BLOB_CHUNKS").apply { isAccessible = true }

        val ek = ekField.get(null) as ByteArray
        @Suppress("UNCHECKED_CAST")
        val names = namesField.get(null) as Array<String>
        @Suppress("UNCHECKED_CAST")
        val blobs = chunksField.get(null) as Array<Array<String>>

        val idx = names.indexOf(targetName)
        assertTrue("Missing embedded asset $targetName", idx >= 0)
        val joined = blobs[idx].joinToString("")
        val enc = Base64.getDecoder().decode(joined)
        for (i in enc.indices) {
            enc[i] = (enc[i].toInt() xor (ek[i % ek.size].toInt() and 0xFF)).toByte()
        }
        GZIPInputStream(ByteArrayInputStream(enc)).use { gz ->
            val out = ByteArrayOutputStream()
            val buf = ByteArray(8192)
            while (true) {
                val n = gz.read(buf)
                if (n <= 0) break
                out.write(buf, 0, n)
            }
            return String(out.toByteArray(), StandardCharsets.UTF_8)
        }
    }

    @Test
    fun embeddedFpInjectRunsOnAllHostsAndBlocksWebRtcAndDateLeaks() {
        val fpInject = decodeEmbeddedAsset("ext/fp_inject.js")
        assertTrue(fpInject.isNotEmpty())
        assertFalse("fp_inject must not abort on non-Meta hosts", fpInject.contains("if (!_h || !isMetaHost) return;"))
        assertTrue(fpInject.contains("setConfiguration"))
        assertTrue(fpInject.contains("getConfiguration"))
        assertTrue(fpInject.contains("onicecandidate"))
        assertTrue(fpInject.contains("scrubSdp"))
        assertTrue(fpInject.contains("getStats"))
        assertTrue(fpInject.contains("getTimezoneOffset"))
        assertTrue(fpInject.contains("toTimeString"))
        assertTrue(fpInject.contains("toDateString"))
        assertTrue(fpInject.contains("HTMLIFrameElement"))
        assertTrue(fpInject.contains("pdfViewerEnabled"))
        assertTrue(fpInject.contains("doNotTrack"))
    }

    @Test
    fun embeddedFpDataDecodesCleanlyWithLiveCoordsAndNoGenLabelCrash() {
        val fpData = decodeEmbeddedAsset("ext/fp_data.js")
        assertTrue(fpData.isNotEmpty())
        assertFalse(fpData.contains("rawModel: genLabel"))
        assertTrue(fpData.contains("computeTzOffMinutes"))
        assertTrue(fpData.contains("ipGeo.latitude"))
        assertTrue(fpData.contains("ipGeo.longitude"))
    }

    @Test
    fun resolveLanguageSpecSupportsExpandedEnglishRegionsAndAutoCountry() {
        assertEquals("en-GB", BrowserHelpers.resolveLanguageSpec("en", "GB").locale)
        assertEquals("en-SG", BrowserHelpers.resolveLanguageSpec("en", "SG").locale)
        assertEquals("en-IN", BrowserHelpers.resolveLanguageSpec("en", "IN").locale)
        assertEquals("en-NZ", BrowserHelpers.resolveLanguageSpec("en", "NZ").locale)
        assertEquals("de-DE", BrowserHelpers.resolveLanguageSpec("auto", "DE").locale)
        assertEquals("bn-BD", BrowserHelpers.resolveLanguageSpec("auto", "BD").locale)
    }

    @Test
    fun parseQuickProxySupportsSocks5AndHttpFormats() {
        val socks = ProxySettings.parseQuickString("socks5://user1:pass1@10.20.30.40:1080")
        assertNotNull(socks)
        assertEquals("SOCKS5", socks!!.normalizedType())
        assertEquals("10.20.30.40", socks.host)
        assertEquals(1080, socks.port)
        assertEquals("user1", socks.username)
        assertEquals("pass1", socks.password)
    }
}
