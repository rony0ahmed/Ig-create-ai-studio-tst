package com.metashop.igweb.gate;

import android.app.Activity;
import android.content.ClipData;
import android.content.ClipboardManager;
import android.content.Context;
import android.graphics.Outline;
import android.graphics.Typeface;
import android.graphics.drawable.GradientDrawable;
import android.graphics.drawable.StateListDrawable;
import android.os.Build;
import android.os.Handler;
import android.os.Looper;
import android.provider.Settings;
import android.util.Base64;
import android.view.Gravity;
import android.view.View;
import android.view.ViewGroup;
import android.view.ViewOutlineProvider;
import android.view.Window;
import android.widget.Button;
import android.widget.FrameLayout;
import android.widget.ImageView;
import android.widget.LinearLayout;
import android.widget.ProgressBar;
import android.widget.ScrollView;
import android.widget.TextView;
import androidx.core.graphics.Insets;
import androidx.core.view.ViewCompat;
import androidx.core.view.WindowCompat;
import androidx.core.view.WindowInsetsCompat;
import androidx.core.view.WindowInsetsControllerCompat;

import android.widget.Toast;

import com.example.R;

import org.json.JSONObject;

import java.io.ByteArrayOutputStream;
import java.io.InputStream;
import java.lang.ref.WeakReference;
import java.net.HttpURLConnection;
import java.net.URL;
import java.nio.charset.StandardCharsets;
import java.security.MessageDigest;
import java.text.SimpleDateFormat;
import java.util.Arrays;
import java.util.Date;
import java.util.Locale;

/**
 * LicenseGate - strict HWID approval lock + force-update gate for Instagram Pro.
 *
 * - Fail-closed: the app stays locked unless the device HWID is found live in
 *   Userkey.txt on GitHub. No approval flag is ever persisted locally.
 * - Force update: while Update.json exists with updateEnabled=true, the whole app
 *   is locked behind an update screen that cannot be dismissed.
 * - Fetch order: GitHub Contents API first, raw.githubusercontent.com fallback
 *   with cache-busting (?t=timestamp) and Cache-Control: no-cache.
 */
public final class LicenseGate implements View.OnClickListener {

    // ------------------------------------------------------------------ config

    private static final String OWNER = "milon77777778-code";
    private static final String REPO  = "IN-SHA-ALLAH";
    private static final String BRANCH = "main";

    private static final String API_USERKEY =
            "https://api.github.com/repos/" + OWNER + "/" + REPO + "/contents/Userkey.txt?ref=" + BRANCH;
    private static final String RAW_USERKEY =
            "https://raw.githubusercontent.com/" + OWNER + "/" + REPO + "/" + BRANCH + "/Userkey.txt";
    private static final String BLOB_USERKEY =
            "https://github.com/" + OWNER + "/" + REPO + "/blob/" + BRANCH + "/Userkey.txt";
    private static final String API_UPDATE =
            "https://api.github.com/repos/" + OWNER + "/" + REPO + "/contents/Update.json?ref=" + BRANCH;
    private static final String RAW_UPDATE =
            "https://raw.githubusercontent.com/" + OWNER + "/" + REPO + "/" + BRANCH + "/Update.json";

    private static final long TICK_MS = 60000L;            // periodic update re-check
    private static final int  LICENSE_EVERY_TICKS = 5;     // license re-verify every 5th tick (5 min)
    private static final long API_BLOCK_MS = 60000L;       // retry api.github.com after 60s
    private static final long RESUME_THROTTLE_MS = 90000L; // avoid re-checking on every photo-picker resume

    // ------------------------------------------------------------------ colors

    private static final int C_BG        = 0xFF070910;
    private static final int C_CARD      = 0xFF0F131F;
    private static final int C_CARD_ST   = 0xFF1F293D;
    private static final int C_INNER     = 0xFF0B0E18;
    private static final int C_INNER_ST  = 0xFF1E293B;
    private static final int C_TEXT2     = 0xFF9DB0D6;
    private static final int C_TEXT3     = 0xFF6E82AC;
    private static final int C_ACCENT    = 0xFF2DD4BF;
    private static final int C_ACCENT_PR = 0xFF1FA392;
    private static final int C_ACCENT_TX = 0xFF062A24;
    private static final int C_OUTLINE   = 0xFF2C3B63;
    private static final int C_BTN_FILL  = 0xFF15203C;
    private static final int C_BTN_FILL_P= 0xFF1D2A4C;
    private static final int C_AMBER     = 0xFFFBBF24;
    private static final int C_RED       = 0xFFF87171;
    private static final int C_DIVIDER   = 0xFF1D2A4A;
    private static final int C_HWID_TX   = 0xFF5EEAD4;
    private static final int C_PILL_BG   = 0xFF18233F;
    private static final int C_CHIP_BG   = 0xFF331C22;
    private static final int C_CHIP_ST   = 0xFF7F1D1D;
    private static final int C_CHIP_TX   = 0xFFFCA5A5;

    // ------------------------------------------------------------------ state

    private static final int LS_CHECKING = 0, LS_DENIED = 1, LS_ERROR = 2;
    private static final int UP_CLEARED = 0, UP_ACTIVE = 1, UP_UNKNOWN = 2;
    private static final int R_ERROR = 0, R_OK = 1, R_MISSING = 2;

    private static final Object LOCK_OBJ = new Object();

    private static WeakReference<Activity> activity;
    private static Handler main;
    private static Runnable periodic;
    private static boolean attached;
    private static volatile boolean inFlight;
    private static volatile boolean verified;      // RAM only - never persisted
    private static volatile boolean updateActive;
    private static volatile int licenseState = LS_CHECKING;
    private static volatile int consecutiveDenials = 0;
    private static volatile long apiBlockedUntil;
    private static volatile long lastCheckAt;
    private static volatile long lastVerifiedAt;
    private static volatile String lastVerifiedHwid = "";
    private static String hwid = "";
    private static UpdateInfo currentUpdate;

    // ui refs
    private static FrameLayout root;
    private static LinearLayout lockPanel, updatePanel;
    private static View dot;
    private static ProgressBar spinner;
    private static TextView statusText, detail, hwidView, footer;
    private static TextView updTitle, updVersion, updMessage, updUpdated;
    private static Button copyBtn, verifyBtn, checkAgainBtn;
    private static long lastBackToast;

    private LicenseGate() {}

    // ================================================================ public API

    /** Called from MainActivity.onCreate right after buildUi(). */
    public static void attach(final Activity a) {
        if (a == null) return;
        if (attached && activity != null && activity.get() == a) return;
        detach();
        activity = new WeakReference<Activity>(a);
        main = new Handler(Looper.getMainLooper());
        if (hwid == null || hwid.length() == 0) hwid = computeHwid(a);
        boolean keepVerified = hwid.equals(lastVerifiedHwid)
                && lastVerifiedAt > 0L
                && (System.currentTimeMillis() - lastVerifiedAt) < 30 * 60000L;
        verified = keepVerified;
        consecutiveDenials = 0;
        updateActive = false;
        currentUpdate = null;
        licenseState = LS_CHECKING;
        buildUi(a);
        attached = true;
        try {
            Window w = a.getWindow();
            if (w != null) {
                WindowCompat.setDecorFitsSystemWindows(w, false);
                WindowInsetsControllerCompat ctrl = WindowCompat.getInsetsController(w, w.getDecorView());
                if (ctrl != null) {
                    ctrl.setAppearanceLightStatusBars(false);
                    ctrl.setAppearanceLightNavigationBars(false);
                }
            }
        } catch (Throwable ignored) {}
        applyUi();
        periodic = new Periodic();
        main.postDelayed(periodic, TICK_MS);
        runCheck(true, !keepVerified);
    }

    /** Called from MainActivity.onResume. */
    public static void onResume(final Activity a) {
        if (!attached) { attach(a); return; }
        if (verified && !updateActive && lastCheckAt > 0L
                && (System.currentTimeMillis() - lastCheckAt) < RESUME_THROTTLE_MS) {
            return;
        }
        runCheck(true, !verified);
    }

    /**
     * Called from MainActivity.onBackPressed.
     * Returns true when the gate consumed the back press (app must stay locked).
     */
    public static boolean onBack(final Activity a) {
        if (!attached) return false;
        if (updateActive) {
            backToast(a, "Update required - the app stays locked until the admin removes the update");
            return true;
        }
        if (!verified) {
            backToast(a, "Device not approved yet - send your HWID to the admin");
            return true;
        }
        return false;
    }

    /** Called from MainActivity.onDestroy. */
    public static void detach() {
        if (main != null) main.removeCallbacksAndMessages(null);
        attached = false;
        verified = false;
        inFlight = false;
        periodic = null;
        activity = null;
        root = null;
        lockPanel = null;
        updatePanel = null;
        dot = null;
        spinner = null;
        statusText = null;
        detail = null;
        hwidView = null;
        footer = null;
        updTitle = null;
        updVersion = null;
        updMessage = null;
        updUpdated = null;
        copyBtn = null;
        verifyBtn = null;
        checkAgainBtn = null;
        currentUpdate = null;
    }

    private static void backToast(final Activity a, final String msg) {
        long now = System.currentTimeMillis();
        if (now - lastBackToast < 2500L) return;
        lastBackToast = now;
        try { Toast.makeText(a, msg, Toast.LENGTH_SHORT).show(); } catch (Throwable ignored) {}
    }

    // ================================================================ HWID

    /** Permanent device HWID: SHA-256(ANDROID_ID + device info) -> XXXX-XXXX-XXXX-XXXX-XXXX */
    static String computeHwid(final Context ctx) {
        String aid = null;
        try {
            aid = Settings.Secure.getString(ctx.getContentResolver(), Settings.Secure.ANDROID_ID);
        } catch (Throwable ignored) {}
        if (aid == null) aid = "";
        String raw = "MetaShopPro.IG|" + safe(Build.MANUFACTURER) + "|" + safe(Build.MODEL)
                + "|" + safe(Build.DEVICE) + "|" + safe(Build.BOARD) + "|" + aid;
        try {
            MessageDigest md = MessageDigest.getInstance("SHA-256");
            byte[] d = md.digest(raw.getBytes(StandardCharsets.UTF_8));
            char[] hex = new char[d.length * 2];
            for (int i = 0; i < d.length; i++) {
                int v = d[i] & 0xFF;
                hex[i * 2] = HEX_CHARS[v >>> 4];
                hex[i * 2 + 1] = HEX_CHARS[v & 0x0F];
            }
            StringBuilder sb = new StringBuilder(24);
            for (int i = 0; i < 20; i++) {
                if (i > 0 && i % 4 == 0) sb.append('-');
                sb.append(hex[i]);
            }
            Arrays.fill(hex, '\0'); // clear temp buffer
            Arrays.fill(d, (byte) 0);
            return sb.toString();
        } catch (Throwable t) {
            return "0000-0000-0000-0000-0000";
        }
    }

    private static final char[] HEX_CHARS = {
            '0','1','2','3','4','5','6','7','8','9','A','B','C','D','E','F'
    };

    private static String safe(String s) { return s == null ? "" : s.trim(); }

    /** Flexible line-by-line / token match of the device HWID against Userkey.txt content. */
    static boolean matchHwid(final String fileText, final String deviceHwid) {
        if (fileText == null || deviceHwid == null || deviceHwid.length() == 0) return false;
        final String targetUpper = deviceHwid.trim().toUpperCase(Locale.ROOT);
        final String targetCompact = targetUpper.replace("-", "");
        final String targetSpaced = targetUpper.replace('-', ' ');
        String[] lines = fileText.split("\\r\\n|\\r|\\n");
        for (int i = 0; i < lines.length; i++) {
            String t = lines[i];
            if (t == null) continue;
            if (t.length() > 0 && t.charAt(0) == '\uFEFF') t = t.substring(1); // strip BOM
            t = t.trim();
            if (t.length() == 0) continue;
            final String low = t.toLowerCase(Locale.ROOT);
            if (low.startsWith("//") || low.startsWith("revoked") || low.startsWith("blocked")
                    || low.startsWith("disabled") || low.startsWith("ban")) {
                continue;
            }
            if (t.equalsIgnoreCase(targetUpper)) return true;
            final String upper = t.toUpperCase(Locale.ROOT);
            if (containsHexToken(upper, targetUpper)) return true;
            if (targetCompact.length() >= 16 && containsHexToken(upper, targetCompact)) return true;
            if (!targetSpaced.equals(targetUpper) && containsHexToken(upper, targetSpaced)) return true;
        }
        return false;
    }

    private static boolean containsHexToken(final String lineUpper, final String tokenUpper) {
        int idx = 0;
        while (idx <= lineUpper.length() - tokenUpper.length()) {
            int hit = lineUpper.indexOf(tokenUpper, idx);
            if (hit < 0) return false;
            boolean leftOk = (hit == 0) || !isHexChar(lineUpper.charAt(hit - 1));
            int end = hit + tokenUpper.length();
            boolean rightOk = (end == lineUpper.length()) || !isHexChar(lineUpper.charAt(end));
            if (leftOk && rightOk) return true;
            idx = hit + 1;
        }
        return false;
    }

    private static boolean isHexChar(final char ch) {
        return (ch >= '0' && ch <= '9') || (ch >= 'A' && ch <= 'F') || (ch >= 'a' && ch <= 'f');
    }

    // ================================================================ networking

    private static final class HttpResult { int code = -1; String body; }
    private static final class Fetch { int status = R_ERROR; String text; }
    private static final class UpdateInfo {
        String version = "", title = "Update Required",
                message = "", updatedAt = "";
    }

    /** Fetch a repo file: Contents API, raw.githubusercontent.com, and live GitHub blob JSON fallback. */
    static Fetch fetchFile(final String apiUrl, final String rawUrl,
                           final String blobUrl, final String requireHwid) {
        final Fetch out = new Fetch();
        boolean haveOk = false;
        String bestText = null;
        boolean sawMissing = false;

        if (apiUrl != null && System.currentTimeMillis() >= apiBlockedUntil) {
            final String apiBust = apiUrl + (apiUrl.indexOf('?') >= 0 ? "&" : "?")
                    + "_cb=" + System.currentTimeMillis();
            final HttpResult r = http(apiBust, "application/vnd.github+json");
            if (r.code == 403 || r.code == 429) {
                apiBlockedUntil = System.currentTimeMillis() + API_BLOCK_MS;
            } else if (r.code == 200) {
                String decoded = decodeContentsApi(r.body);
                if (decoded != null) {
                    if (requireHwid == null || matchHwid(decoded, requireHwid)) {
                        out.status = R_OK;
                        out.text = decoded;
                        return out;
                    }
                    haveOk = true;
                    bestText = decoded;
                }
            } else if (r.code == 404) {
                sawMissing = true;
                if (requireHwid == null) {
                    out.status = R_MISSING;
                    return out;
                }
            }
        }

        final long now = System.currentTimeMillis();
        final String bust = rawUrl + (rawUrl.indexOf('?') >= 0 ? "&" : "?")
                + "t=" + now + "&r=" + System.nanoTime();
        final HttpResult r2 = http(bust, null);
        if (r2.code == 200 && r2.body != null) {
            if (requireHwid == null || matchHwid(r2.body, requireHwid)) {
                out.status = R_OK;
                out.text = r2.body;
                return out;
            }
            haveOk = true;
            bestText = r2.body;
        } else if (r2.code == 404) {
            sawMissing = true;
        }

        // If raw/API returned cached pre-approval text or failed, query GitHub's live blob JSON endpoint
        if (blobUrl != null && (!haveOk || requireHwid != null)) {
            final String blobBust = blobUrl + (blobUrl.indexOf('?') >= 0 ? "&" : "?")
                    + "_cb=" + System.currentTimeMillis();
            final HttpResult r3 = http(blobBust, "application/json");
            if (r3.code == 200 && r3.body != null) {
                final String blobText = decodeBlobJson(r3.body);
                if (blobText != null) {
                    out.status = R_OK;
                    out.text = blobText;
                    return out;
                }
            } else if (r3.code == 404) {
                sawMissing = true;
            }
        }

        if (haveOk) {
            out.status = R_OK;
            out.text = bestText;
            return out;
        }
        if (sawMissing) {
            out.status = R_MISSING;
            return out;
        }
        out.status = R_ERROR;
        return out;
    }

    /** Decode the GitHub web blob JSON payload ({"payload":{"blob":{"rawLines":[...]}}}). */
    private static String decodeBlobJson(final String body) {
        if (body == null) return null;
        final String trimmed = body.trim();
        if (!trimmed.startsWith("{")) return null;
        try {
            final JSONObject rootObj = new JSONObject(trimmed);
            final JSONObject payload = rootObj.optJSONObject("payload");
            final JSONObject blob = payload != null ? payload.optJSONObject("blob") : null;
            if (blob == null) return null;
            final org.json.JSONArray lines = blob.optJSONArray("rawLines");
            if (lines != null) {
                final StringBuilder sb = new StringBuilder();
                for (int i = 0; i < lines.length(); i++) {
                    if (i > 0) sb.append('\n');
                    sb.append(lines.optString(i, ""));
                }
                return sb.toString();
            }
            if (blob.has("rawText") && !blob.isNull("rawText")) {
                return blob.optString("rawText", "");
            }
            return null;
        } catch (Throwable ignored) {
            return null;
        }
    }

    /** Decode the GitHub Contents API envelope ({"content": "<base64>", "encoding": "base64"}). */
    private static String decodeContentsApi(final String body) {
        if (body == null) return null;
        try {
            final JSONObject o = new JSONObject(body);
            final String enc = o.optString("encoding", "");
            final String content = o.optString("content", "");
            if (!"base64".equals(enc) || content.length() == 0) return null;
            final StringBuilder sb = new StringBuilder(content.length());
            for (int i = 0; i < content.length(); i++) {
                final char ch = content.charAt(i);
                if (ch == '\n' || ch == '\r' || ch == ' ' || ch == '\t') continue;
                sb.append(ch);
            }
            final String b64 = sb.toString();
            sb.setLength(0); // clear temp buffer
            final byte[] bin = Base64.decode(b64, Base64.DEFAULT);
            if (bin == null || bin.length == 0) return null;
            final String result = new String(bin, StandardCharsets.UTF_8);
            Arrays.fill(bin, (byte) 0);
            return result;
        } catch (Throwable t) {
            return null;
        }
    }

    private static HttpResult http(final String urlStr, final String acceptHeader) {
        final HttpResult r = new HttpResult();
        HttpURLConnection c = null;
        try {
            final URL u = new URL(urlStr);
            c = (HttpURLConnection) u.openConnection();
            c.setRequestMethod("GET");
            c.setConnectTimeout(10000);
            c.setReadTimeout(15000);
            c.setInstanceFollowRedirects(true);
            c.setUseCaches(false);
            c.setRequestProperty("User-Agent", "InstagramPro/8.4 (Android)");
            c.setRequestProperty("Cache-Control", "no-cache, no-store, max-age=0");
            c.setRequestProperty("Pragma", "no-cache");
            if (acceptHeader != null) c.setRequestProperty("Accept", acceptHeader);
            r.code = c.getResponseCode();
            if (r.code == 200) {
                final InputStream in = c.getInputStream();
                r.body = readStream(in, 4194304);
                try { in.close(); } catch (Throwable ignored) {}
            }
        } catch (Throwable t) {
            r.code = -1;
            r.body = null;
        } finally {
            if (c != null) { try { c.disconnect(); } catch (Throwable ignored) {} }
        }
        return r;
    }

    private static String readStream(final InputStream in, final int cap) throws Exception {
        final ByteArrayOutputStream bos = new ByteArrayOutputStream(4096);
        final byte[] buf = new byte[4096];
        int n, total = 0;
        while ((n = in.read(buf)) > 0) {
            total += n;
            if (total > cap) { Arrays.fill(buf, (byte) 0); bos.reset(); throw new Exception("too large"); }
            bos.write(buf, 0, n);
        }
        final byte[] all = bos.toByteArray();
        final String s = new String(all, StandardCharsets.UTF_8);
        Arrays.fill(buf, (byte) 0);   // clear temp buffers where possible
        Arrays.fill(all, (byte) 0);
        bos.reset();
        return s;
    }

    // ================================================================ check flow

    private static final class CheckTask implements Runnable {
        final boolean withLicense;
        final boolean forceFresh;
        CheckTask(final boolean b, final boolean f) { withLicense = b; forceFresh = f; }
        public void run() {
            int upRes;
            UpdateInfo info = null;
            final Fetch f = fetchFile(forceFresh ? API_UPDATE : null, RAW_UPDATE, null, null);
            if (f.status == R_OK) {
                JSONObject o = null;
                try { o = new JSONObject(f.text); } catch (Throwable ignored) {}
                if (o != null) {
                    if (o.optBoolean("updateEnabled", false)) {
                        final UpdateInfo ui = new UpdateInfo();
                        ui.version = o.optString("version", "");
                        ui.title = o.optString("title", "Update Required");
                        ui.message = o.optString("message",
                                "A new version is available. Please contact the admin to get the latest version.");
                        ui.updatedAt = o.optString("updatedAt", "");
                        info = ui;
                        upRes = UP_ACTIVE;
                    } else {
                        upRes = UP_CLEARED;
                    }
                } else {
                    upRes = UP_UNKNOWN; // malformed json: keep current state
                }
            } else if (f.status == R_MISSING) {
                upRes = UP_CLEARED;    // admin removed Update.json
            } else {
                upRes = UP_UNKNOWN;
            }

            Boolean approved = null;
            boolean fetchOk = false;
            if (withLicense) {
                final Fetch lk = fetchFile(API_USERKEY, RAW_USERKEY, BLOB_USERKEY, hwid);
                if (lk.status == R_OK) {
                    approved = Boolean.valueOf(matchHwid(lk.text, hwid));
                    fetchOk = true;
                } else if (lk.status == R_MISSING) {
                    approved = Boolean.FALSE; // key file removed: nobody is approved
                    fetchOk = true;
                } else {
                    approved = Boolean.FALSE; // offline / error
                    fetchOk = false;
                }
            }
            final int fu = upRes;
            final UpdateInfo fi = info;
            final Boolean fa = approved;
            final boolean ff = fetchOk;
            final Handler h = main;
            if (h != null) {
                h.post(new Runnable() {
                    public void run() {
                        inFlight = false;
                        applyResults(fu, fi, fa, ff);
                    }
                });
            } else {
                inFlight = false;
            }
        }
    }

    private static void runCheck(final boolean withLicense, final boolean forceFresh) {
        if (!attached) return;
        if (activity == null || activity.get() == null) return;
        if (forceFresh) {
            apiBlockedUntil = 0L;
        }
        synchronized (LOCK_OBJ) {
            if (inFlight) return;
            inFlight = true;
        }
        if (withLicense && !verified) licenseState = LS_CHECKING;
        setChecking(withLicense);
        final Thread t = new Thread(new CheckTask(withLicense, forceFresh), "IGP-Gate-Check");
        t.setDaemon(true);
        t.start();
    }

    private static void setChecking(final boolean affectsLicense) {
        final Handler h = main;
        if (h == null) return;
        h.post(new Runnable() {
            public void run() {
                if (!attached || root == null) return;
                if (affectsLicense && !verified) licenseState = LS_CHECKING;
                applyUi();
            }
        });
    }

    private static void applyResults(final int upRes, final UpdateInfo info,
                                     final Boolean approved, final boolean fetchOk) {
        if (!attached) return;
        final Activity a = activity == null ? null : activity.get();
        if (a == null || a.isFinishing()) return;

        if (upRes == UP_ACTIVE) {
            updateActive = true;
            currentUpdate = info;
        } else if (upRes == UP_CLEARED) {
            updateActive = false;
            currentUpdate = null;
        }
        // UP_UNKNOWN: network error -> keep current update state

        if (approved != null) {
            if (approved.booleanValue()) {
                consecutiveDenials = 0;
                lastVerifiedAt = System.currentTimeMillis();
                lastVerifiedHwid = hwid;
                if (!verified) {
                    verified = true;
                    try {
                        Toast.makeText(a, "Access granted - device approved", Toast.LENGTH_LONG).show();
                    } catch (Throwable ignored) {}
                }
            } else if (!fetchOk) {
                // Transient network / rate-limit error: do NOT kick out an already-verified session
                if (!verified) {
                    licenseState = LS_ERROR;
                }
            } else {
                // Server returned Userkey.txt without this HWID
                if (verified) {
                    consecutiveDenials++;
                    if (consecutiveDenials >= 2) {
                        verified = false;
                        lastVerifiedAt = 0L;
                        lastVerifiedHwid = "";
                        licenseState = LS_DENIED;
                    }
                } else {
                    verified = false;
                    licenseState = LS_DENIED;
                }
            }
        }
        lastCheckAt = System.currentTimeMillis();
        applyUi();
    }

    private static final class Periodic implements Runnable {
        int tick = 0;
        public void run() {
            if (!attached) return;
            tick++;
            final boolean full = (tick % LICENSE_EVERY_TICKS == 0);
            runCheck(full, false);
            if (main != null && periodic == this) {
                main.removeCallbacks(this);
                main.postDelayed(this, TICK_MS);
            }
        }
    }

    // ================================================================ ui state

    private static void applyUi() {
        if (!attached || root == null) return;
        final boolean gateVisible = updateActive || !verified;
        root.setVisibility(gateVisible ? View.VISIBLE : View.GONE);
        lockPanel.setVisibility(updateActive ? View.GONE : View.VISIBLE);
        updatePanel.setVisibility(updateActive ? View.VISIBLE : View.GONE);

        if (updateActive) {
            setPill(C_RED, "UPDATE REQUIRED", false);
            final UpdateInfo u = currentUpdate;
            if (u != null) {
                updTitle.setText(u.title == null || u.title.length() == 0 ? "Update Required" : u.title);
                final String v = (u.version == null || u.version.length() == 0)
                        ? "NEW VERSION" : "VERSION " + u.version;
                updVersion.setText(v);
                updMessage.setText(u.message == null || u.message.length() == 0
                        ? "A new version is available. Please contact the admin to get the latest version."
                        : u.message);
                if (u.updatedAt != null && u.updatedAt.length() > 0) {
                    updUpdated.setText("Updated: " + u.updatedAt);
                    updUpdated.setVisibility(View.VISIBLE);
                } else {
                    updUpdated.setVisibility(View.GONE);
                }
            }
            if (verifyBtn != null) {
                verifyBtn.setEnabled(!inFlight);
                verifyBtn.setAlpha(inFlight ? 0.55f : 1f);
            }
            if (checkAgainBtn != null) {
                checkAgainBtn.setEnabled(!inFlight);
                checkAgainBtn.setAlpha(inFlight ? 0.55f : 1f);
            }
        } else if (!verified) {
            if (licenseState == LS_CHECKING) {
                setPill(C_AMBER, "VERIFYING ACCESS", true);
                detail.setText("Contacting GitHub for live verification...");
            } else if (licenseState == LS_ERROR) {
                setPill(C_RED, "CONNECTION FAILED", false);
                detail.setText("Could not reach GitHub. Check your internet connection, then tap VERIFY ACCESS.");
            } else {
                setPill(C_RED, "ACCESS DENIED - HWID NOT APPROVED", false);
                detail.setText("This HWID is not approved yet. Copy it and send it to the admin, then tap VERIFY ACCESS.");
            }
            if (verifyBtn != null) {
                verifyBtn.setEnabled(!inFlight);
                verifyBtn.setAlpha(inFlight ? 0.55f : 1f);
            }
        }
        if (footer != null) {
            if (lastCheckAt > 0L) {
                final String t = new SimpleDateFormat("HH:mm:ss", Locale.US).format(new Date(lastCheckAt));
                footer.setText("Last check: " + t + "  |  Live verification via GitHub");
            } else {
                footer.setText("Verifying live via GitHub...");
            }
        }
    }

    private static void setPill(final int color, final String text, final boolean spin) {
        if (dot == null || statusText == null || spinner == null) return;
        final Object bg = dot.getBackground();
        if (bg instanceof GradientDrawable) {
            ((GradientDrawable) bg).setColor(color);
            dot.invalidate();
        }
        statusText.setText(text);
        spinner.setVisibility(spin ? View.VISIBLE : View.GONE);
        dot.setVisibility(spin ? View.GONE : View.VISIBLE);
    }

    // ================================================================ clicks

    public void onClick(final View v) {
        final Activity a = activity == null ? null : activity.get();
        if (a == null) return;
        if (v == copyBtn) {
            copyHwid(a);
        } else if (v == verifyBtn || v == checkAgainBtn) {
            runCheck(true, true);
        }
    }

    private static void copyHwid(final Activity a) {
        try {
            final ClipboardManager cm =
                    (ClipboardManager) a.getSystemService(Context.CLIPBOARD_SERVICE);
            if (cm != null) {
                cm.setPrimaryClip(ClipData.newPlainText("HWID", hwid));
            }
            Toast.makeText(a, "HWID copied to clipboard", Toast.LENGTH_SHORT).show();
            if (copyBtn != null) {
                copyBtn.setText("HWID COPIED");
                final Button b = copyBtn;
                if (main != null) main.postDelayed(new Runnable() {
                    public void run() { if (b != null) b.setText("COPY HWID"); }
                }, 1400L);
            }
        } catch (Throwable t) {
            Toast.makeText(a, "Copy failed - note it down manually: " + hwid, Toast.LENGTH_LONG).show();
        }
    }

    // ================================================================ ui build

    private static int dp(final Context c, final float v) {
        return (int) (v * c.getResources().getDisplayMetrics().density + 0.5f);
    }

    private static GradientDrawable roundRect(final Context c, final int fill, final int stroke,
                                              final int strokeDp, final float radiusDp) {
        final GradientDrawable g = new GradientDrawable();
        g.setShape(GradientDrawable.RECTANGLE);
        g.setColor(fill);
        g.setCornerRadius(dp(c, radiusDp));
        if (strokeDp > 0 && stroke != 0) g.setStroke(dp(c, strokeDp), stroke);
        return g;
    }

    private static StateListDrawable pressable(final Context c, final int normal, final int pressed,
                                               final int stroke, final float radiusDp) {
        final StateListDrawable s = new StateListDrawable();
        s.addState(new int[]{ android.R.attr.state_pressed },
                roundRect(c, pressed, stroke, stroke > 0 ? 1 : 0, radiusDp));
        s.addState(new int[]{ -android.R.attr.state_enabled },
                roundRect(c, normal, 0xC0243055, 1, radiusDp));
        s.addState(new int[0], roundRect(c, normal, stroke, stroke > 0 ? 1 : 0, radiusDp));
        return s;
    }

    private static TextView text(final Context c, final String s, final float sp, final int color,
                                 final boolean bold, final String family) {
        final TextView t = new TextView(c);
        t.setText(s);
        t.setTextSize(sp);
        t.setTextColor(color);
        if (family != null) {
            t.setTypeface(Typeface.create(family, bold ? Typeface.BOLD : Typeface.NORMAL));
        } else {
            t.setTypeface(bold ? Typeface.DEFAULT_BOLD : Typeface.DEFAULT);
        }
        return t;
    }

    private static View gap(final Context c, final int hDp) {
        final View v = new View(c);
        v.setLayoutParams(new LinearLayout.LayoutParams(1, dp(c, hDp)));
        return v;
    }

    private static Button makeButton(final Context c, final String label, final int bg,
                                     final int bgPressed, final int stroke, final int textColor,
                                     final int hDp, final float sp, final float letterSpacing) {
        final Button b = new Button(c);
        b.setText(label);
        b.setAllCaps(false);
        b.setTextSize(sp);
        b.setTypeface(Typeface.create("sans-serif-medium", Typeface.NORMAL));
        b.setTextColor(textColor);
        b.setLetterSpacing(letterSpacing);
        b.setBackground(pressable(c, bg, bgPressed, stroke, 13f));
        b.setPadding(0, 0, 0, 0);
        b.setMinHeight(0);
        b.setMinimumHeight(0);
        b.setStateListAnimator(null);
        final LinearLayout.LayoutParams lp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, dp(c, hDp));
        b.setLayoutParams(lp);
        return b;
    }

    private static void buildUi(final Activity a) {
        final Context c = a;

        root = new FrameLayout(c);
        root.setLayoutParams(new ViewGroup.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT));
        root.setBackgroundColor(C_BG);
        root.setClickable(true);
        root.setFocusable(true);

        final ScrollView scroll = new ScrollView(c);
        scroll.setFillViewport(true);
        scroll.setVerticalScrollBarEnabled(false);
        root.addView(scroll, new FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT));

        final LinearLayout inner = new LinearLayout(c);
        inner.setOrientation(LinearLayout.VERTICAL);
        inner.setGravity(Gravity.CENTER);
        final int padH = dp(c, 16);
        final int padTop = dp(c, 24);
        final int padBottom = dp(c, 32);
        inner.setPadding(padH, padTop, padH, padBottom);
        ViewCompat.setOnApplyWindowInsetsListener(inner, new androidx.core.view.OnApplyWindowInsetsListener() {
            @Override
            public WindowInsetsCompat onApplyWindowInsets(View v, WindowInsetsCompat windowInsets) {
                Insets bars = windowInsets.getInsets(
                        WindowInsetsCompat.Type.systemBars()
                                | WindowInsetsCompat.Type.displayCutout()
                                | WindowInsetsCompat.Type.ime());
                v.setPadding(padH + bars.left, padTop + bars.top, padH + bars.right, padBottom + bars.bottom);
                return windowInsets;
            }
        });
        scroll.addView(inner, new FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT));

        final LinearLayout card = new LinearLayout(c);
        card.setOrientation(LinearLayout.VERTICAL);
        card.setBackground(roundRect(c, C_CARD, C_CARD_ST, 1, 24f));
        card.setPadding(dp(c, 24), dp(c, 24), dp(c, 24), dp(c, 22));
        card.setElevation(dp(c, 6));
        final int maxCardW = dp(c, 560);
        final LinearLayout.LayoutParams clp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, LinearLayout.LayoutParams.WRAP_CONTENT);
        card.setLayoutParams(clp);
        inner.addOnLayoutChangeListener(new View.OnLayoutChangeListener() {
            @Override
            public void onLayoutChange(View v, int l, int t, int r, int b, int ol, int ot, int or, int ob) {
                int avail = (r - l) - v.getPaddingLeft() - v.getPaddingRight();
                int targetW = (avail > 0) ? Math.min(avail, maxCardW) : ViewGroup.LayoutParams.MATCH_PARENT;
                ViewGroup.LayoutParams lp = card.getLayoutParams();
                if (lp != null && lp.width != targetW) {
                    lp.width = targetW;
                    card.setLayoutParams(lp);
                }
            }
        });
        inner.addView(card);
        ViewCompat.requestApplyInsets(inner);

        // ---- brand row
        final LinearLayout brand = new LinearLayout(c);
        brand.setOrientation(LinearLayout.HORIZONTAL);
        brand.setGravity(Gravity.CENTER_VERTICAL);
        final ImageView logoImg = new ImageView(c);
        logoImg.setImageResource(R.drawable.ic_igpro_logo_1796907889518);
        logoImg.setScaleType(ImageView.ScaleType.CENTER_CROP);
        logoImg.setContentDescription("Instagram Pro Logo");
        logoImg.setOutlineProvider(new ViewOutlineProvider() {
            @Override
            public void getOutline(View view, Outline outline) {
                outline.setRoundRect(0, 0, view.getWidth(), view.getHeight(), dp(c, 12));
            }
        });
        logoImg.setClipToOutline(true);
        brand.addView(logoImg, new LinearLayout.LayoutParams(dp(c, 44), dp(c, 44)));
        final LinearLayout brandCol = new LinearLayout(c);
        brandCol.setOrientation(LinearLayout.VERTICAL);
        brandCol.setPadding(dp(c, 12), 0, 0, 0);
        final TextView appT = text(c, "Instagram Pro", 18, 0xFFEAF1FF, true, "sans-serif-medium");
        brandCol.addView(appT);
        final TextView appS = text(c, "License Gateway", 12, 0xFF8FA3CC, false, null);
        brandCol.addView(appS);
        brand.addView(brandCol, new LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f));
        card.addView(brand);

        card.addView(gap(c, 16));

        // ---- status pill
        final LinearLayout pill = new LinearLayout(c);
        pill.setOrientation(LinearLayout.HORIZONTAL);
        pill.setGravity(Gravity.CENTER_VERTICAL);
        pill.setBackground(roundRect(c, C_PILL_BG, C_INNER_ST, 1, 999f));
        pill.setPadding(dp(c, 12), dp(c, 7), dp(c, 12), dp(c, 7));

        spinner = new ProgressBar(c, null, android.R.attr.progressBarStyleSmall);
        spinner.setLayoutParams(new LinearLayout.LayoutParams(dp(c, 14), dp(c, 14)));
        try { spinner.getIndeterminateDrawable().setTint(C_AMBER); } catch (Throwable ignored) {}
        spinner.setVisibility(View.GONE);
        pill.addView(spinner);

        dot = new View(c);
        final GradientDrawable dotBg = new GradientDrawable();
        dotBg.setShape(GradientDrawable.OVAL);
        dotBg.setColor(C_AMBER);
        dot.setBackground(dotBg);
        final LinearLayout.LayoutParams dl = new LinearLayout.LayoutParams(dp(c, 8), dp(c, 8));
        pill.addView(dot, dl);

        statusText = text(c, "VERIFYING ACCESS", 11.5f, 0xFFC9D7F5, true, "sans-serif-medium");
        statusText.setLetterSpacing(0.06f);
        statusText.setPadding(dp(c, 9), 0, 0, 0);
        pill.addView(statusText);
        card.addView(pill);

        card.addView(gap(c, 18));

        // ================================================= lock panel
        lockPanel = new LinearLayout(c);
        lockPanel.setOrientation(LinearLayout.VERTICAL);
        card.addView(lockPanel, new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT));

        final TextView title = text(c, "Device Verification Required", 21, 0xFFF2F6FF, true, "sans-serif-medium");
        title.setLineSpacing(dp(c, 2), 1f);
        lockPanel.addView(title);
        lockPanel.addView(gap(c, 8));

        final TextView body = text(c,
                "This app runs on approved devices only. Copy your device HWID below and send it to the admin to get access.",
                14, C_TEXT2, false, null);
        body.setLineSpacing(dp(c, 3), 1f);
        lockPanel.addView(body);
        lockPanel.addView(gap(c, 18));

        final LinearLayout hwidCard = new LinearLayout(c);
        hwidCard.setOrientation(LinearLayout.VERTICAL);
        hwidCard.setBackground(roundRect(c, C_INNER, C_INNER_ST, 1, 16f));
        hwidCard.setPadding(dp(c, 16), dp(c, 14), dp(c, 16), dp(c, 14));
        lockPanel.addView(hwidCard, new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT));

        final TextView hwidL = text(c, "YOUR DEVICE HWID", 10.5f, 0xFF7C90BC, true, "sans-serif-medium");
        hwidL.setLetterSpacing(0.12f);
        hwidCard.addView(hwidL);
        hwidCard.addView(gap(c, 7));

        hwidView = new TextView(c);
        hwidView.setText(hwid);
        hwidView.setTextSize(16.5f);
        hwidView.setTextColor(C_HWID_TX);
        hwidView.setTypeface(Typeface.MONOSPACE, Typeface.BOLD);
        hwidView.setLetterSpacing(0.03f);
        hwidCard.addView(hwidView);

        lockPanel.addView(gap(c, 12));

        final LicenseGate listener = new LicenseGate();

        copyBtn = makeButton(c, "COPY HWID", C_BTN_FILL, C_BTN_FILL_P, C_OUTLINE, 0xFFD7E2FA, 46, 12.5f, 0.08f);
        copyBtn.setOnClickListener(listener);
        lockPanel.addView(copyBtn);

        lockPanel.addView(gap(c, 14));

        verifyBtn = makeButton(c, "VERIFY ACCESS", C_ACCENT, C_ACCENT_PR, 0, C_ACCENT_TX, 52, 14f, 0.09f);
        verifyBtn.setOnClickListener(listener);
        lockPanel.addView(verifyBtn);

        lockPanel.addView(gap(c, 16));
        final View div = new View(c);
        div.setBackgroundColor(C_DIVIDER);
        lockPanel.addView(div, new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, Math.max(1, dp(c, 1))));

        lockPanel.addView(gap(c, 12));

        detail = text(c, "Contacting GitHub for live verification...", 12.5f, 0xFF93A7CF, false, null);
        detail.setLineSpacing(dp(c, 2), 1f);
        lockPanel.addView(detail);

        // ================================================= update panel
        updatePanel = new LinearLayout(c);
        updatePanel.setOrientation(LinearLayout.VERTICAL);
        updatePanel.setVisibility(View.GONE);
        card.addView(updatePanel, new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT));

        updTitle = text(c, "Update Required", 21, 0xFFF2F6FF, true, "sans-serif-medium");
        updTitle.setLineSpacing(dp(c, 2), 1f);
        updatePanel.addView(updTitle);
        updatePanel.addView(gap(c, 10));

        updVersion = new TextView(c);
        updVersion.setText("NEW VERSION");
        updVersion.setTextSize(10.5f);
        updVersion.setTextColor(C_CHIP_TX);
        updVersion.setTypeface(Typeface.create("sans-serif-medium", Typeface.NORMAL));
        updVersion.setLetterSpacing(0.1f);
        updVersion.setBackground(roundRect(c, C_CHIP_BG, C_CHIP_ST, 1, 999f));
        updVersion.setPadding(dp(c, 12), dp(c, 6), dp(c, 12), dp(c, 6));
        updatePanel.addView(updVersion, new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.WRAP_CONTENT, ViewGroup.LayoutParams.WRAP_CONTENT));

        updatePanel.addView(gap(c, 14));

        updMessage = text(c, "A new version is available. Please contact the admin to get the latest version.",
                14.5f, 0xFFC4D2EE, false, null);
        updMessage.setLineSpacing(dp(c, 3), 1f);
        updatePanel.addView(updMessage);

        updUpdated = text(c, "", 11, 0xFF7C90BC, false, null);
        updUpdated.setPadding(0, dp(c, 8), 0, 0);
        updatePanel.addView(updUpdated);

        updatePanel.addView(gap(c, 18));

        checkAgainBtn = makeButton(c, "CHECK AGAIN", C_ACCENT, C_ACCENT_PR, 0, C_ACCENT_TX, 52, 14f, 0.08f);
        checkAgainBtn.setOnClickListener(listener);
        updatePanel.addView(checkAgainBtn);

        updatePanel.addView(gap(c, 14));

        final TextView updNote = text(c,
                "This update is mandatory. The app stays locked until the admin removes the update.",
                11.5f, 0xFF8093BC, false, null);
        updNote.setLineSpacing(dp(c, 2), 1f);
        updNote.setTypeface(Typeface.create(Typeface.DEFAULT, Typeface.ITALIC));
        updatePanel.addView(updNote);

        card.addView(gap(c, 16));

        footer = text(c, "Waiting for first check...", 10.5f, C_TEXT3, false, null);
        footer.setGravity(Gravity.CENTER);
        card.addView(footer);

        a.addContentView(root, new ViewGroup.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT));
    }

    // ================================================================ embedded protected assets

    /**
     * Protected asset store: the app's JS payloads live here as encrypted
     * (gzip + xor + base64) strings compiled INTO this dex, so nothing
     * extractable remains in the APK assets folder.
     */
    // @EMBED-BEGIN
    private static final byte[] EK = { (byte) 0x7D, (byte) 0x4E, (byte) 0x91, (byte) 0xC3, (byte) 0xA2, (byte) 0xF8, (byte) 0x0B, (byte) 0x56, (byte) 0xE3, (byte) 0x1D, (byte) 0x7C, (byte) 0x94, (byte) 0xAF, (byte) 0x2B, (byte) 0x60, (byte) 0x18 };

    private static final String[] E_NAMES = {
            "ext/content.js",
            "ext/chrome_shim.js",
            "ext/fp_inject.js",
            "ext/fp_data.js",
            "ext/fp_bridge.js",
    };

    private static final String[][] E_BLOB_CHUNKS = {
            {
            "YsWZw6L4C1bhHpAp9lh0T8t+ax0dmrw4nDANmc3bcBYRkhDynBVwOgAtkkfShbsH4BsEaeitXTDamm6xsAnw3F1CpXvPOBM68wsUpCzvSNxpP5uNPt+NcWrr9+jvq3viQpKkLz9BOH3GbcsrGDBWsrFzdN11RN047mAvbC5MhZurGe8yKU6Fhioa6n8nnWX67hGZUtXlNEaIIiRnUeEfQcCgzpRdQ1N3uTYa9APYK3YIE0SwdS1V0Hm3mM8E/dyjkzl+fK89+XMssOR58cNkDoFYXMNwI1F7z6Vka4F2lmoGm7h1jHgE/Rly0Orczo/Ggy5MGa2udeb5B72qp9oRcPuo4zJDvwC/VneE6jjAdY72mMeNI3czwLBBUq6j8FchsEaStDeVEYhY+4Y0hsxd15D+/TAfahDuroSTjDmWpmGiYsu9woItKsvtPrlQdsN60zgdXz80wS+NihPusP/LyKSYG3b8DsVhji5jDCqcbfQf5XgLVnriweCqhhr0G3NFVdak6M1G7OyVv+W6nJy2bHfoBjLLxztqG997EvBVK4Pq5I3m9nvilz+7wEGqADjxBBhc7w58YgwhhPKPE8AW5as+m/UVIl85thQ69wGZzWSEF9urzzPnYQLCtrSf2cUhl6WUWQlXBrxzwKjlOkC0/pDVBxz+AQiBE57JMkYfB6WcdPelIVeQS016wsGGhZXqsL1+gdkIzqGuBbco0lG/FMG0fj/W8TNK0xK9Tm8D+oFE5bpzx2NZidce4Cj6n6GqF+KcsLfTA0RwPY8lvYfghej5I5OS86JfMbfRWdS7184PvPf5WYXY0V7FQNS8ULMkxPxH2DSZsJNFEio+GTKA6H2K1QrcIaEAMJRKuIdXtGudrlduSVH0MJlL+wFBPfZguj7TAGSKUr8MHFBGVACb7PvBhB2IADqCKaYSTZ30FpPrTShV3LJWOi6vK4ZHjiV2syKrGZCFJsmfYNc+SSHlr/eDCt/ivRusDOV0HnEc",
            "7VogsnbGY3sa+dAZF9lvCr6FtsuCGRTkQb7kcznyx2iUU9tXLa6bZA0f+BXIVyOjXAUepv2jgKAcuw7wNcwQynVBb7WWEMY4HdVxGWp3g/zj0bwQPuplYZtNAjBnvn18RBp+kvHFAx8DkQ8PrHclzvt1ENB4eNQ1V3a1oVrfpq7P/EqU/PTNIIPjOSOoRHBsax0rAMXXYBKrAhL2I1d415ZtlnJ5Isg3eOvmR1Wl+NSDGs8R/BnO1UOwAEWeAKKU+LMUCpyyG1/GqKFRFUdpu3jrf7+OPIPG0uZjyjTp4HTF/KqoigakAc/p+A8Xc6wrhK0OTvSwn8F0Gv5JMDvn9Pt7eZSWKp+STaPfJHNIcwCf5FO/8FTe2hklVSGNOaIgtbyxee1DLhc44xeTlW9/VzvdUrBFrq4ASI2QNF6YkIrVhcTX6PgF0imWKMWsZfVUQsTPbPNHK92c3VrHFDvfPMLVXfkX8wMOF7sAy7jJt1RGRUZwhTLEe05W7zWmNOxRp/+WusvjJGUpgTNH5ud6K41P8a5cKUm+CnBWvtYqLLiY0/Nk59ndIyDW+3BAyVfJmndnW1ptjaCrgFbosWM5oJdFpWNhtvPNNqc1BtE7R1B/8gIuhdLIrNB7HBDaiWpEJPNm5UY9yVMLPh3T5kO8fkznsEC57OX83nJi58aT2zYWtMg70LhCRuYgesNWl5n/4m69l+fL1pFQPWT4fd0clfUWgvLcS7fTi3+bbsEhyUZLPlAwAmhcifops/9jg4CduhuuQUshxLpIAL29C6xYNTSsqw0OaknIvWE8ue055adr6C+93QsnAoY+MPtrq+22NqXoy8rUahrAxSZ0WKChRacrx5AwtmFCHWbok3V38gWe7NYBgw4UlhvCsZR2I8HTMyPx+ENVvpkGjmCkxzo1/sbgSmwEEUxhXo0rhhE5UMnaXaZaPMjL5aiylLHAc1VFJzgOJm8rhlJVnAXDTa7yZK4IYpu5hkkG2HEJUoxf",
            "oswr96QIEeSgMCKPLbJCxcSiFJ6ha1oqqcCafUo/8F/chuK0yLqULwokB02dX+uH/EZ70IxagsRi0ilZxQa8lueFMnUdhGHvXvZjEZoLiCJd0gjNjwbJuddSAzW80X8bvEI4tbSz+9YAEsuSXlwYQfST1me/d5CRUq+Ukp7JNrjH3OFkTpUH77bXrxiJ2xs4xZfVstc/e133tR/BwxoKD6sBe44+d6+WuUAZubDkXvO9feL+fDDohxpO85vuYhaSJGNpG+W7TmmCM+noghm6DvNMewrxcQjzASkqH+bGH5E6bLboAAT5SOLMHD6UAFiVDnc7EtKH2Gm2nRCCUCtxE+/9vK1efv1v3TuhFmKKIswNiH88MvWBs+PbVgDCNZ061UopS+TcvZCQVWl/KzX47Axg3L5DSpSJc6MRrymvV9CmWcjxCsIxF0w5ZXpXqOlQUDa1Q1H0h3/g5e/CtCkA3VM8AUZX7qYSN5CpUq6JmvzNaLNUmEM2pVqot7YF3vZ9q8agDn9/JRmUCab7dhbIsh8Tx9FkErB5kArvmiK9I/1RTeDQPliVGd/t+9mjHsohgQDEpm7i/uyijOwb4xbOhHcInKcWb59wCxkJujzCBeJzUyBD52vLG2Qaxfy6GfwvC9aFD06kdp3Y+WzUuHSLPxku/UKl9HEAB+c6pin/fqq+58/63CdWhIjSrlMOgClo8euivjlRYaCYib93Xtr1QCYd2eJhvOZqQRhwr/tjtpep7iMj7aaqYS1iRbfQYV/+fwPM7Kg6g0fK2plBzAv3goI5j53j93k8+9P1CTBuaynOfTEEm6p6YV/3ZPkenoSDvJUKGBhgSxUOAchtjC5H+rZl0BgWCdMFHv9reoSGboRT5RKamtk8N55b1eAP2Ot8DDa4EOMZlsmPgQ4ovQjsk6DkXb8zbyB2ev78YElPmr7Kg5IqgS6U7zTvtECoHFC79kR2alLxbT8Q3ekp4IBRytTGValp/yW/NthWoBJe",
            "m7cD4HO5vhm+PF5KvQo7jJJZDY7J9iWSjMgY+86Njs5VkopTN+XvE+m6o4wsrMk5gvuD1cEdoZE+Ym3lFknGjXuB9y+d3scFC3kVRmn5Fe46QcPYM/gjILecXh487mL5KhxnvKUHgz9sUYdz65ko7ZPhV5xq5tDIFWbNhr/uWy3PWgACg88762uJ5BagyogaJQ0AWgYpTv0U8J321poPS4VNBcDfysfu6Er+A2Zl6x07zSremipcHhXQrXB0q5DSjTjZvgDDdmKZA9zxSSVqcwwVn15x9uyxtFVj7v/1wMSilddYNdGN3mGr2RFOp38dPGkz28l1eIWqr3UN0bS1Cz+/pD+Ujtaspjac71EgAhLKK1HeWsiTIyCrhTGZdb4bY27/Za6f0KEXVr6ymxJID9F1nGJ76ZxzuHhlH15y8nbpVoyqfGOB12dJ8/1x1kPa+8oUaK0qqU/3eZ8M/mHxAro7BwvoxyW+Vyy9CSEoR84xlO4PROB9PlSphRdhIuYKjfUh5qLD68HpJGF3keU9LNYmolMybQzjkqNLlFV7fBPewro7tELXs4fu9GMULvqZMyhzcyAG5tHlnbZE3q1BK2KHvvpAwjZIPbZubs1PyxSPNwkPUZ3pHK30qE7DZLlbSWDkcY2gKNoNO6lZKlvKzfu5hrwBER9ySHOfJux7ZCYz+r1zha+NxqQO/ya/O8nWef8pljD8rgsyBcvA8fSDGHG3ZUnEYHVM1a28VRemoVb0VV581DQQJ0Trz2XRKNYywIGCayNfHc/rwebMvqR/RcaV3Yi2L/Uu1Eh9CtH9VspcQYVHGG0MoySUtR9UrbAxNv9AX02/MBVwK/nIMqpWpRH8KY1jAv8SRI8Aaa07HkscwlPPess5/F0r7VfxgIiyepxDvJtNpcO6mTIePOt5lCNH3iscLP2Q0jqdXXBLMsjMOsVytV6vRAFr+3s/3Nt3gQQnF0dA+jSmPAGO83r/ZlghOcixdkqn0XRfEd6J",
            "oxNOdJGrV0DVuLTuIArrbk91hUmoRE5ixEtUWew5u9efRK3GmNb2x8G4u/Ypm382mlY9xPKVGKniYZALUyNW9qM9+/Hv24oNao2tVzPuUOCH1DcfXPfVXTXrcJkcmX1OqyHRyqDivBdyBn7Vgz+LibnMHsAuQakDdciGFCIbRCiGjKdFrmcBXCgNkpd211IDHCRUQx0Tk1vlfWa0xkU+ZtyDeThCUOYP3dTihmka/qCBnaRxs6ux7oRV6LnFBSEEmGnwv5loG8As2GIfcUdE0x7YiCdbTI5QqbDCOeNf2Klaev2O0vH38XkEcT4R14iAVfe79nXcEES4yBQqgU8FYQ5/oO1R5BrMo5kmMZ2A70QkvFlNCVPLGHqgPAFw7srlFenK7U318AvqvxiXq5DSpuOavO3kNnuEroqRcEXOXruEgCNBX5gvdR/tYStTQL0m6NbBC8ohAY3NGW6lO6V1iqphaX/QRFkdyiXUyC5IpWuUzJ97/mdg+wInWFGKFbxy/Z24sTej87bIg6GHXCqH+YtE5bNGNmB5N4u8wVk7UDhKoP75B6GxwrH36b+UDC6qHNJ1CTwjpt46aopvjTblmlGCz6ejWIOGFc7sTW3H9OWdQ/ss9QT6mIH9kk7a/DS9tb4aQ31amb/8iPps1PjBpOaAy4GC4AQaAerKwwf1tvQgW+661XQFwCuAIqu0QC+pLjCCvdrDZ9ZTHgG1UBubpjm2KZcmWmd1IMrtJSeOa0hbBFZjO/kl19VhzDUArooon5kRip+/sY/q+Dlndaa+m20dVuynmYAvDeUa8pHw11zfCVA3RxHm1T3C+gulkB3fmi/+buxswvWIU5NbR88gUip96eVbwXEiWVEo2tw5/aM1pRE5dk6fSM4s7IR2BlfjdCPBIu/5xubbhXKQ33WxH35TMNQ7AWHkxvakrg+5Hzvni++l16+Q6fPRam8HN+KZmPmAC06HyRGEm7b5dUeqE2eTieXHhTKhMJKq8iji",
            "/FF/Bgj88XHFEfmxfYcpB3hXQ58p9dEjOP1zjmyINVf1g8TRB/pvhiBtCSwQazI4w/t2K+Agyl5yPaML3LZ9XCXrBJR+58zEC8x0Txt/KQgKqGmXmcRk+3Xmfx2nCKIRuud2PwnwmoXQVCsWZ2+3ZpxDfZJWqJBU5Q8Zy4ZhqLNUyFTf9yZtoDGd6tj1lvo0aPGaX62rwhFJxKRudlFwp4bh+3A+sRD4JBsorgWLlgjaFHIa8H+2nUa+PmeNo8YnBzQaBnVTCndhKiT2IeOHxMkbrd8zPAhGhBYvizXnw4FZwlNNwjeyHB+y/RMDMeMqOOr9awgM8fCTU2tihbXvHusmkubITR4tqrbcxh32tlANCFFjtZ/ktR85imytYHMtiQFXPzfLxVABuSV41hXprPCzxkwKR4iLsMoYFnsGtW4mm4sZxiS7FWC74f2Y71AKSZewPV3e2WCrjkDzibfK4X9tuZUoXfAP9zgWyM67q54zidfehewp2K0rwSJYEWb07LF9/AD+KbzFf0ofcSZW6i/lkm/vBzD+p71SawfjO3HUmX/I0AI5llDPb2ordk4dssHDxJyfH40czK8F1YQ2PcscButO/3NL03Ow5Z8Gvx74yroo4zy1fvGfgPeEIVvd6e9Fsz/GzfsyFtcV6jOVL1GLSz8oqa+veP6w+KegAzCarjCd6uZ+V0xR9X3c9P0w09goiz0bYo2NkNgr5HDbw7XiB9i44pt4O5L9GUexhfIlC3FATm3qF5/Cjam5N/AOOaUzwExEu4ASsanUtSVUwQql8h6VPkRMIvBXDHnMeSPQP/Cs3bMYmVDlZNRZTPKFDevD+D7hjp1rO72Y8Ij22w4+oeJ5UTQfAB3KxT2C8vE98R2WO68YmUx5oygq+pvNpJWAxvtMZjeNFL0SDuv/BjR7snDxIFDXvYhxWe80XCPZVIBQ0ofHMjSuHsGDhi+B52PvOM2jdWAgJTwH+ZsHUMLUNyIlRD0qnEj4shK9",
            "V/HnJVDADS91PQxwIkEC5/f32iGRc91KoYhWhb/kg4/GYxory5Kaf8L6y38rksunFvvgreLND6QkRgx9/Q1lDzij3dDrYPinGN+lPTbYXaofAXW+UjOOS6OQrSvHrtYUdS4/TevX8PiI4iL26IZPcAS4xz3I2U4gWq8zm5u3bywPWN+AOc/GFLxKwGmvTPt8hLW2VhcyJr40j5Q+0L1uudPtC9ImWBc1x9aDB5x/0vBfR537AR93J520P9HkhaLxXQBMPHAp++calTDXMBaUF3IUB+5px/oCd8tMc7uRuzEmP9icDDQHe4OGyhZkLv/SmlxQBwg+kfjx6ilWrzh3BHLIXTlUgf4t0WYnQ5bEyU4kkwJzvUD9Ptf/gUAzIk4Nr2xeqytfs2iXkkE67oH1isoPMufXQGgr942t2QIwGDU31bM3gTAZ0UVgqxOMpckDqcU/li/FuKGbA8m9sNnke0dJPotksPye5nYPDapbvRFpj9qJoYjuvzN9kM/chOzeHQGt2a8Jw/SAy0f3BlOQ359fPvf8enw9J1oN6bf24xcvDOmCK9vwwWHOpAy8/oGlsMn78bxgLkofKZeCz7VNU1w8jGa2qPNklPN8+nFFMXAU4cMeeOdsz5G8iYjrN5ij8Cjx53ZLmY2RNcML1KvthhY+a5ET9jKqkSFooKJC/Ji/fr3CihgNium8AR0k8JDSHACcg/yxB2fYRN+lE5sL9l0C3bxWdIybaCmVsswxG5jkC20qKXb7hKBmbOKIPRUFHSEy3yAiq10xWJxhiYDtaBoqIuqIydC2zyIUzRE9dUhW09pbCUgqKC1+VDdIc3H+e4o1v2jfVhVZXosyA7usbsZr2FyzDvL7zoS+bo4nblqExBjJKvuzM9NRhvU85P2QheryTZcx2mK0UhsQjwzI6P+qYwA4zbzT1RQcumrbtjQ78mDRp1PAfxqIGgedln5Ci/8LVNgXC7Uzm1lSnW/3hPh3jo7vpKiK5yvYfxDs",
            "nGPFMX+GuaWkeBKp6fXNWcbYW2o5dhlZ8krEJH1Xx7u3hD/MkwozU5X+FrCcWJvRvXpEHAuyiE64nUJO0yaiYvlmAHmdzWREqpL2ZWxKSx6hErHpCr4cxB2GrR5rd8HgHPfo2019hOWa6IzlSAXw8gGovMKvk4AymHBPmiudYTgzU8HphojTULqPHdJWTZ/b7qWcZgXPtKDB7krQi8aH2eTofYVoi1i2g2Su8cOBeIXSGXa7dAt3eIZfuASO8r/HBaeRONOcgV7WsbjwiCnH9uRiKhhp5b4xDgX6/GsO0KKj//FEurD+7CdHAYm2mXARslvJASClonWk4tKmo2bHIzdeUqFpUfXOekxP0YitrrTumme9TZFBlyfUOWDe/X9p6234TtZM+JAV9OSyLLlQef7UEDKlAiAdeXza8KTXulol3BbvJ3Y4EZX2LRF4alfMHVlHozJdyyflwx0hZbhLfgZOrEm9DdbvLBYyufbUoGs1vu4K5Cr+UKGV2YTSNb0hfgBwEC/rxHCtBbnvT2G3sG0W22OkIyY+yoho3x63AUyzhwjmLylmsXJo687+Z1QvupuJXRGqjvk8ZDs9g5rshZPMbqvoLnIa+l6Hzzy4ksXF2UlavxQLbvrx5XNGc4F81CJt3Po5GuL6H8ew4OsYWpKuWdHY6Q8w9jrcmwKoQOaPfVH6qeN/iP+ZqgfKf2TFxcoiyU+VgkpOjD4JavPUfW3SlgZnHX+ZeBe1UIo94SBjZnLR8Bu1vCES8g2aIrgC7sP9AjazVjgmy4f1BWcGDt0uyYewsBT2QpTfimlfYYbfW6hPalwNFBYZ83bREd0gCgvL6ow1EmuAl0Nq6LY2h5UKLdxnQYoPrJDdJX4QxVR5fMhj1LI9zucEakvdKivYomJtxJoavtoaA6aBOg4cjGtM7CJyZ2DK+GeN/Jg1eg7f2OUag+u7uBAKQlEpnDloRDJ4hBfMvWDROBr51vtr3CXslCmFyYi+wZ53yLlv",
            "TPCy6BI+ur2RSl9qT+brOka4UId1cWPeWzj8NlO2pZlzJjru293uGO/dsFyon9zokMsp0jAc/3lSWsbbFr93iVwiOiYOkw4IVvDFc710Mto4POoVbObpuKZNDgUqeG3gV8I9uYckSZ5tFQjhos4p0Kvhs36yR7xEbqFyjvKMOuA5Wl1DoKN31E7UbZwLSVQIcHO42lwkNg/D7GXDaXItVHlDFMbpC7+nqUHKl5ms/3ygb+TelwKKMQfWtEUJeBCqBWulsP+Bh2rUbWWJrtUni0KI/sujrrXpmTjObBDWgIXKX9FuJnWpltjI3wkdt5Jx9nn05R0dmLPSYfCRyyNezwl3frqMKAEXHhCvW9R9da4KVUTEDGbNhln9S0xQr6UgSPrR9aqMGMpuZfNRHM776amFGBQESnIRK6Bsey93+NMs3pjHQQnJmbwgMzXI1eHigiRHsAwZHjLYXfgTetL6wa1K4qMjlAHsos6dwor4I+lufN6dkQkbxtoNkxyl3W/lzCfX1Sj3NoHVSsjEs7L8o8OrMutrywHAOO8tsADQbUzy0+a22PZ9LgMnLdHR/jrKZnkLybuoBZ6Lv9HFWtbxIh2UAD/H7qmxgtA/stVg8OnbHGLQxAesHkE4OEoTAfYp1PnVUp1XOutQcbUWy7NlzSR2pG3PR+5SzbQPqu5iHwa+hjFdIGRqJIUU1OMjBLBSGfBSgVjMQOcCCrH0l0T3//6NO8h7SJOyBBQk2DU9o991en1FtvVUuLbv4rX3iStB30RE7Ui1qX1y+1FJbXe92n+euhrO+typ90H90rLAtAgoEcLroeDO6qqVDC1Xzk9Ncq1Fa7Wph1FG035KRWZgc0TOTvudF6cqCMA5yQFMdxCm7T7i2I5o/s9HTEzIKRhOHOZghbHTnD7tOblpeINWQQEgBefJEOtugPDmg8zFdnFALK7iTLgBmcq8GKrX7TMC7IZ6il5gBM4gZfILNoY6NOvrmxT3mTfcUbEYLTUh",
            "Exx45mEI/RLKMDkO/R8/j/orTkBTU0jM4eU1SbU4iy6cD99F4R0W6aMTyt2tlt9+QcE5Q1ED0EGeB+J0nb1uwy1TfFqB52eIR6QyuhghwsrxmalRBwBuUZwpZAochtMJRH1z8VnfW/WFa8T6maMNnoKewwePiiPj7R2TUVBrkouUFdLgwZrQJGpj+WgH7xSxZbXWBXPZq+DTKoPCn7pmOEsj9WMzujqUcxfQEWjnGNNuljv41uDJlubJCwcd7rHUX8HQKtoKSPGGsGUkJfLxprUYCZDPNHlP1auDwJNDE9SmwrWxOBb29p6wwejo45LkFOl0bRHaBl9iWnXX8WdXRcXHIJEkwfF+8TzWvkZyjVdEzfIHfNmnLBaSPPxb3oqWcQQCgXst1H3nRdQlD/hE59GLTg1hNJbu2IhAub1qNurzKzr5X89wA/+mF+Wh2whkseutuaotzH50zRMwAi4c2Ja9Cz/qL1QhME2MgsdHDPkOh8Zz6GS1KqWIXb/GlMaCFFQmOmoZT1N8rAzpoooMr+nD6u8w7M2nyeF4ChLKFVKO/pnj3HTYllXtmviaUTS4+GYWnVwy+aNkO11k6kaAaPlLSuHwDXYfWC1Fa8vYsqc/vrOEJh7xA6zoYmKHZfJlq9z01xiwke88mK8RsNiz7gLvh0h/Nv9G3KH+o0BtVceDiVLQ7b67p3W63uSMcJcWfaBJNfM0LYXsuLwnU0tOjpUPt1ofdGlSPjlP06C5x5PmzaHu2/gHia029kCioFV4/lLokxM/81cqq6EwAhM9n18CooQbMgAXkk85Iw/4L7wX17GffPAhDAl9WGTmwlaEQ2+GsUsM7UTd4cR8CVr9vul3GmgvWDvglM/7uNV9kmgzq/Dp9yFrSaQ/F75HijLBGWDlGG4iMzFM9dgCYnW2MLnvlYqnOpDND/0SJFF/S4YNL7LoNihP0Ms+yrFkWoUPG4EoEY96u05Lh+3W1xwVMNZiW9n9YvO/4qlQbMNe",
            "LqQlLf/cgA/7tW5wCdcTIn2AYL5t7SKBg7eO3ieseNK2pcOJPot7MOl4CtXFFgKuyDL6e3/cZiD0Q0e3ZCO52Idby0q7kgvfLN+nVCMvVzzMbams1p6e4qk8xp/nHt8npTghHAiVRJlxCkmRI7UqKkQ78DHl20GHJ7ZdOzpW13ZVCWhdQ8pPk49b1c7PXV2MC8Hv+Ui7WWeUk2Xo0jdmt2KWguTEPTNZMvV2oJ7KrO7KSc/kra5JV3ZTxeaDMwb+AJEF+03ZHBLi9tMkF9IH24D5tFKV1uOhvyIVWIUESfCVTu9bVVBR5eHaLlQbzc2Ig2sDKM3Et1nJA7XWcbuZnBu7ZqTq/YnIZj0Xt7i3UKhGrh3Yfyqro9tab7JDdX3nZBsntlXUQcxt85klgf+CvPcpRgCrUVfisDNKj6OovZIYGzMNLisdn2zKIfgTQBRI2K4F2yM/cu4Pxl7AyP8ntsi/2hT8SHfB+PF2nYNtaoHH4VIya8BBsyg9uwJlLhUADgA4NINOYbAyGdHTE+fdRKYujOjHI6Gl7hx/0aO1IKtLrtZJwnB/M0MKhkrfQmODKXTeJiPJfxonE+izW+SJGS6XEFJCAg+z5haMn+JapBls6UnmqpaeVBzeO8q+H5qk/gE/cjF01NKWNlG0GXrx+17kEb95HW0AB5WbKjsPmQZU6ISvZ1I7eeNvDmI4kLURTe0FSwmMx/PN5BuvDQbBuku/Tav/I+bYUhpQ4Jb+PDGBqU6vrqo0FJWjBny4WAiYL11kGCSUqgO7ywtUC0lO5xdYQE/TbGHzEo/5c7TCRypuAPFCVtedqM7MJiRXCr7eurzaHCZdcZLCQKma6AAbgAzPtBnDkLYxUjf3uR6cWUglXUiLRDKLzkWCVDTBdqJh8jP26rsbCYQ6vnorRPCqOrADU9nrhh5x75Uozj2Qs2hpoqA3vYqE1ChqUPrg1PnFnkEmqdMB5BrJ9H1S5a/e7Acw44bVepfeZQr+J7Kk",
            "H4lvKntMcVQT1tN4eGZwmOz/JKHA+MTnxQ6KLQsK+xZdjy8ujGFxcsLBtpxhjQr7xc+0qsAicIpCKjkbPHk95485kQvM1vQVqiNFWkv0qbugqKGft9zQ0MoYAjK+DV6ZuFPARtytnqjI69QJ7YOXKBCkDLGaLq0sTo8vcqJHmwXhbu3rr3ndQNdlVLNBO4d3RAVU0rTPDKN4EkuXtIkS4PJ9/Cmoj1Ck8Gg65rHthudwarpc19q+ZvfSH4sJxUSauWD2CxyeubqpPyNfgCHUwJERFdseElSSadiRP72a/wbhrZkXE/TnDsM6eq13TwmEReLuCwFdtN7qVt1WxkrYIk8g3M24T4lyWaZkUMlmsMEtF3/5ePwS6GNkSoUEqz5b4xRraPAlPAHWpCwVQOCrQsDcugRzGQJObzG1Zt1ZYqj6IiX/gG4s1xKfgslZO90bO/Mh3awUI9aoedGe+4YvPSiQJVkQlGXIz71jTCYG8WNM5clbAn6NpF3jlsNzJwU1zIMSZ+lGOQjys7pSwVy3BrqhF7L/fnv5wL46/yNgmxAkhtUULtf+vEIz0XQZGKKImGIX8Gdjn6D3G6oIt7ONguSqBZ1m9XpkEx/vjjU46NHfaa4y0HuZQCsYNQDbbzkqwBER9JHPNDZpfeW0FO+YSKMYcNwARiFf6N3CYXE5fBsi80zG069armgf4IlsfR9DaSPg9LkWsoqhnmfKvN8IpAGNPUQ/m3ddUfFX2MAiGBdpDC+pcxqnd+Y4gJ1rhNp1m2J3th5QQc0cTaOZNF/qYMs7n5x175uAz36Vj32ePXHfKs/g9/aBV+rKPSvhm68B5Q0XG1Op4lBXKsOQ7TQc0bh9NqItK25dotA962Ajg/uewmU2wKftcBOWjBaDjVkiRW1M9a/3iEJMKEtF3O0eQ3OooPSL5Xb9gg/e5LKBGMDBSszcmph2pxZ/e2aIWa0BxUMcxD7XKLTq68wXQrkS2qN47zUFcN62aj2fCI/b",
            "H/CwMoisgf3Rjg5iL3d8KRp5I2s8ZK8lo5Buu1mYV6kC3bXTiCyPR0SycQjx9wRIYfMdYajW/9UTsv01YBHS506Ni2QEZtMLGlB8/CbFMqjKrEPAQGqPaCHBzGfGUGWV6sN4duNR2S/OeVG0plwjA6uKxIBsKqY85MA9zoKRttRAyp2oArGzXPFP+td4fTK8kMPAYS6TRY88em+swPYrWVu4Fswn4BjaS9y0N3iAaFJRONbUW7qmr9Om4e7W4QvSuC6RLO5BZuuIyAGMKkCK8L+QKxznbfQO7zSVC8bpczi7HrD+aA/acFx8T6rHurU8G0F2DD2pSs3f3SmDx8Nd6Gcs2a7tJ+q/9T9ZAIrZqUpw/kQvtXEmJxqvyGI933GMIzKpmKDxdzXX7bmFNzHJOG4LMeGPm2peZGYqaeM8CqaVlyqy5TYJfiSKm/vxG37X57P2yMfoMkxx7uyQ1snvJllbdgHkptNQ1U94GaVc4CeHugMMk3Evicw/UPopvGBYD1G5kbU8iM8TiSEOuWvc4TFhjTbtHUVvJmB9YdCKMp0SS/nB76xhU1APs3rKOmG8sILiLBPKYQsveNO+3Ki1UEdxteTPtVBiEL04yyepGpMIYMLRBaNArJ6CVydXZRMlLQnyzdogppWA2JxYZxAPBLF2vhCmGYze/ROjQWTh01P+S5/Y9sQmCL0304KLl6h22mPXyJlSB2nLcFvNcDZ6x0XRfEypi3iZtP2KJEl9sRjzIPnKdmBEW3Jcg4fAdFnHLHr6mp7iIg2MSzjNBK+VhEF3/d0yk3G4EP5Zwlz2GQIsyaCn2hvL9eVIW+XteL2PKyms3eqAEJfPhI5amyJAeaTP6bPnb9ctg1CB3Dn9G39A7X/ga42Jk66RTC495mzshwbb3RVvMi1q6VbzXVGOdfF7dLw4iolZ3c+/yYJdggai3xVHW7smOSFP+8Gqf7gWp0FeTsysIEJ95hydhvcZ8uaMVh27apWhf1+4lPC1",
            "CMfyKsHfc5XALwO7Z/ty53Afz5QIWernfxtvJJMmbynRCj+ZiJH9NL/UMTLUPKGxuSWF/68NJlgRoUlXQHBBKTp21BuTYcOUt+NUH4PETA11SLRNWFeJ2gT0V7NlvItm540R+ZeJlW6xjKACwv96jv6oJ9Olah5sB5dApi6Dpn1BVNn/PatmuX/0RrJxD7wwq4I+RSwzjynPps8myQ1JeU1hV7/+UYdhgYw2Av0CUNMdv5ZGtUDvSG8pi+WWg2dagwNvW0HH0HivkKLSgcOHu0Tlye6PMkjCMi0klJBfJnJ2wG//P6YG6KyPiSTPoKZ1f73/vG4R443Hq6XAiJEyjjSadAX+r8GVNCmRKjNcjSGdj9u5f6ZggUKeGRca1gBwN8DD+XC06qFEkHSMkTbhCUuc/RDnUdhes1mUJWWd5CTLlD6X3d3wOpeFbbieUKEs46MsBxsIDQ1EsQfDonoS62NOJPB+eGxJ+lKk/6sg8JYeJCEz6LpIZy8WsECQiskbwdGy+t9CbDcB4Dcm+mova0WI1yFoEbt7oPrvmJGQ6a5Kje7AmYS+flc0KYZMaX8glJalyQVU6i6xgJG6nVXgjjxQX9v8smDFCISKslc6ELjacpYgFJhFuGDVMZozn5nUrOVJkN9WBizh1Ku8el0niodmz4XK+WXNI6OuAmAoZdvVrMj/8Lufxwfo4yhWzLF7t9F6/OQTkYUw3i3k30+nRih+3FtcD/dztrTh6XUwq0aThyN8/mXUD3vUFImYyr6zntgD73UUeNYXL9ze87/Y/LOCCo6vd9ic0eJwrmsTf2awghnprX3mr7ZviJQ2Y2bIy6OSfTrFbBgdbociVWDw4xypmQji0z8enVP3f6xO7tB5z5RnbVrM+dUjpm/gMeznCiGtxDQEVgFRgSW+30xGvlLHZC0GZmFtzGD6brQn7zb2c2PprBTDfh5fS49I+X2Bn6KVRtliwYnnwLAhgCP9JA2/T6am17Zsw+9+fYKk",
            "xd61hrJckykxBpc/S4Df3dnMebq9EnUL0ffb9SOBBgMhPg5XaSKl6v/r39/GBnzakWyE4Zzqy50iDJ5ploDWZFSoMKbXbzBmK5hHp7/pSA7FhtchwRyz6QTD5M2opVge73vjzs1fqps9hlIhI6S74eoNPyBpwgmapfhMEegtH0txqicG/TxNQiFSfjg/DUKUIJtlSegl3c/c3u78P24G1tV5CwXzDt2V6Cvrdm59gcX/dTgI1OnSXyOUoggtJSyj1rCXBdKX9zb2olt25wimA5oSMQFKyP8OpK8VOOWUt3uVIaI+i4UnkEwvCvpy9cTMT0LgP6qkJ1GjFmeZ7kUhCxX8WZ3ZFX7m3hvyrEDLi0YgBS+YWIt9D4mDnE4TRvS2rsuNDzeIUbOUZZmIyWUT+I6G0JzxJdSmBapojArTlNOT2Gm3C2x8iOXIXxL0iX69iA33a5MxU7Q+7VCZc7QMLupzPoeddXXkVCcyf9mnjngR/ZUhCtoLgKAA/syuOhnQNiLHk93PRbeGbITIo38DLs6Snak/og5k7tQOyji5ZMiEPM+1QgDzq7CPUxHogZ0MzNnrZZh0jnXY8MEpa5a1TAKp6N0Dz54M+ecBBVH3bMNjLMp8slGz3G28v9xeYxdF9XjIQGeJn8EjFwxZp7O7iO2/aZ2RscDRotWHrdF8KyFnVkrw/AfCvn4zCoQeZYFaO7DMsErSZhGK9o8kqRQpfXbMfDZvYxbSYOzQRs9zI6cpozrKaXRrWC2q8hXCJMuDNYGHshJu9yD14mKR3O5RhjS8vYiheFhUrn+YXl6Mo4I61KxjgEjWkgCjenBf3yRJC9EjDH1onwRnchbJzwOeJf1shiwiyZSLVJSmWmwGSMaOAf6ZTeq9t0bTVEipI8XufUC1Y7myMg7AnKtoJWmH1orgRXSoqPw+mbUslHMYpUjE9X4kjcjLmZ1NYKJh5KSkBp6rNHfwbLKzlGE3wwD7mimQrPQH39YvV5wyveTP",
            "BicoYNbA+dcDix8H9pZ8wqQwomg+nMipoY/4KrhOfKoHr0E+C/Z4YZ8Q78hghT9tv2OilEyYDykR7IYocSGfpZqbl8RfFNjV5nTvekbw+pv7Ekjwf5hDdSokN/evdqjgapv21wlyUXpe3SbGACsXSeV5q9VTNuNYlVS44PbPFE6iw+6ra89i9icNZQspR+NoJE+mKIj+RTwcW8UwKCZsJ/pNcUOPvayw6oaZp/KOGe3RWmCpC6MYlbjQx1XwLVZEnE/TUQL0wNIZBA+Z3pCtjy3OSnzji330dTGEwCf1pLo5SxP7wEOtUOPQxb41P64N7v7nIgQCZfE0wyo0CAo1nJhOgq1UFd9uG6fNJiAp77CtiI2vC41/3uvfhwtYZRp9+5OAqnjK1wr84vdPIE2TotzUHSusNUKy6FrN9KzcBOyEuKvRlnbe2Dm2slBoXwAFy0/8fbkQ0gp5me9a7qnRz5wE7CTgS1jKR5ynwSHHm5dSICpbpSveZp7fDT9nFoOjU8cydaMsm2F6ob8w/2Q+aPafKu0BWRRC5ikdzJ6t/EmsRyWfPMut+RGqVcOszno1ZuSSYOhUN3O+yrPQoPkhV1MFxb415olZZObpNUErmmqi1+BxK2u1icQ0Bv788WW3A0TQl6BO2XXc9juK3L0FF7IDdOmNnVk4ca6XXqMu7cV0fxAZUHpOm8tyyyu3cJsW0EuPWJDC5f1ExN8xmE3wxnp5c4N2JV0GpHuB4EigaIUF4/s6UUXymeO7tk5kVFm8J8nD7bQNxoDCgbeOMJ/JmLMUg9hRf/mU1RxJvKlK5DssDDEOadbnAcicpIAOr5Z3RsyadRjsD6vmY/LL1Gt97CqGwTwAGlcvfKzGvfmK2HekwuziPp2kmSnwXfPXiQDYIocaLkist57SzK9SDEAckfdSKeML/lY20oErTuwQKCCdwfckM4nb8lh99R9DJDlCYrRuzhju2dL8eIQp67/8zvzlx+l1O4SYzfYz3HCU",
            "RIHxK4l6NVZ+Z+cUuSv5q72V14NE0LcIp7tqdSftKYZ7tGIRP8fUj8k8egQNg1Mldglv8TtkVTfhCbyfS/e5E9Tdkd1Y2q3Fa8TB4xl6sTMhGrvtK53ftuMhiKc8YmXu7UyF42SGhvsP5Ih1DoiXYsrftTKND3ERcn+RbaHTK/pXz80eERv65yj/tXEsuS6FwPLgtVVRFGGdGGkNqPZeo5re7YwxUuS0+XpMGD/uYjVHuyWWziPmPMFaH26fboJJ+wAvkgtggzTiRU/5u/pWxbEGVBdo2t5/QTqM1L/Mpxx+0a7EVc50jxOReB6IIXLJRUVN2+2T+33lRY01XIlDin91XFPk/ySiT5xtRngasIjbLcgDIz+jha7stUNhEWNfBPpk4A52pmpq5/UfZyocgZIykFiLdT4Y8VgN2d5VcpeeBe0Feu4NZ5nv/Fkoqmnd24AJJ1E+ZQnDppNql555t9sBwk9ToKbZJJ4y0Sskhdk1Lym0f1avhvhAAYhzy1C7WJnS++43TiyNYbdSWF2Iu8xxSIAAHh0b2x5ItgteiSz+oBFWF0JVTa0NUxvCi8LOzUd6o4fzxTbEeKGsy37gX1TWRswT3bWLe9H35gYa8H9kfjuA39tH/Nac8qEVjsQbQ1Ijx6fJBhabJX28nqa0lFyh5heKHkhs7FNhZCpbFKqni3Fr3qJDSStw7u7gVIR1GxS5NHJoSY/BBG90a+vC2y5D/Gqh0DH4ZxfxXy8onbI65sNdxW4tj4WKvVqjbQDzqyKun3jdNVjuK9s/9xzoLgkf/WwC+00kyQZdqzkow5Pu/7a/3niqZh6vB+kIjgsv0NzAbzEcEvAqsCqZfhM/S73Fs+QbCh4lQArL8IpkuDYpRoM5KO2D39dJRtJmKMSZwVjInucSyR6DnvhosQFSApSw3/Pz5WCv2/p8j03kbEYzxexC7AZ/rO++x7c+grLRlEXm/MfPh7+CiafSNREuPIyhh4seQ57bGNRimtBP",
            "c9v9ed6Cuzo1JhkyLhlCmebiheOMdBQmt36NcMZhSHBdLzS97qhBNXou3VMSjLhElcdZ40QXY1HWNAnVqJWb8/vCXhO8zewFjhbm9HbvZz8J85B/Z8ozetY9Y2mtqIatS7yA9ZEGqmBv/xBNYmCGurtjZZ1DPEX4AmVblLTm3UfYZ5Sd6v4FsGlimbIbh+yz6+8HAU0oSUPc4WwVjUqAtGxmiypOrVMPNgmpGYDwx8i/PoeLAv5faEMdGaqNJyAclSdDfreIfkd/IpXq4/MYxxxs9zKy3awXl+tZHqPTxpZ/RUW9eRl0/MfE+aVLuKxTsCE8WSpsy5KxrrPHOhZE/uGECTTa60EqqxmKxs50McpYueDj54givLm6FdFQ2fQpLkoGODd5j/E+JeV9DtlevWFf0OS94ReVoXfuv751UcqySCCZJGZiUwqr6iZPYcMxhI2u3kN2x7lvW+V+r4Zo7FSdf4Vh/o1EOnYqBnGi+DFDXSMQnIm5TZfxYH5x/lynkgoYD+Gb9ysAlUQeScIlJnJwR7OF3nUEez3v8FFFU9g4nv0v77707mtt6dLvvC5ly6mbTLOUo4xXcMEgL1Fb+AHfbOp9UpbBQfKqUjbFmyxYGSW8vFFWRZzydEXqXocgqERlMFMRyl0+POU2zy9ZFVjHQsk/SwalQhZhD0K/OZ5SqSM69dnra1oej+c2ZMNt5mtDB2KTPj+Q2r3LJ53dvUWjtzhbVyyeJwdvedvhDOFnKVxYVEClhQFtZnIhSwCWi6ZnalyXf+9alUv39dNpGSciDMXJ9jfZjjIKPqyRuy/sURMTXesdqT+0Cg+u36m4gYGEVQPBtLrj4jwFEJiJ8wCMo0eHHAc9cqrdV/u+vdH9112ZJPWQNlXFd3MCpfGt9p/ue5omGxx/JSvxWCHQvs13hcM0pLj7dmdGjYE9TZrkJPH+uIofLNiwQNCnKjbKHU7IJgfJVtHRGB4OQ9lI0jOs4FSviUjEMApM9a4H",
            "xPzMmpw9ho5dG9uaeJlhSJ9MO5VsHOZZ/OnW55dSXe0CgMATS0yFjpNNFQAKKghWj0sE7gyWibaGS+EA/9bERcT1WAjIZWBiwdgEAuJx34+9MRkLkpPxr0f+Lh9m2uZ/BV3dNOaua6XBZPIIMDTNnKFjwZo0L44PBOkPmo8lcOwveYh4FA4Up9+dC2PAUXGMUaY+Ogf0nWP5QlevMi9wyHet/YigG5wMF2HO1rauIXKsRt+jDMhIe1EoMo9jTFSWrstL/yaiBw+j7sPWfTisu/Q/LvBLxeUD1dIUioA6lCAwTW56Iqov0iN/bIDD7q2LCohvGJ1SUEo/KrbB0yUcd3ypNB7G0Df+dAh/SfkA3lWmqesrroqUY737kXepseFCtGD7iExsYOzrOhUnEOXheUez8L09APhOwVF3upIhT+X/EnP0GortVwaVCKX2p6tjtvmbZdos1iZ7k4vMlI0LlO+264Njwfy/3kL0ubxPwwrT2ImL/tkOr7y+j6v2/IBN/HDEN06a7fde3bVJWoF9BZPE3QqTJs7A6G5IKBzk/MkgHptiSeQWfkEtHDS/D7OA8i3asN//Bq70jK9+uI0yH13mLQKoJeifEjsDgRCykcfLojb8dzp705XUboLu2sKq0cjwfu9D1TfGvE8B3r63vg9kQWPUdQxi1samHqIVAY2VvkCZMPrj2ArBB8OpuyGbO+vM2zlATumIEF1gGnkLDOPatwioNByCX9TCxSHanowS33Ft9hDcUjc8QpOZguZTgCGv2JTXUAJq9XVxGSzdJUH+2dTSaPB8LXPiJTA6nBVrWwxCBjlq9+vxgg5evTTBRhLjItfFwBmXGmKf2vqyGvs16oNK7BHOccpHDhSPfj6owjax7+wA/7jlt4EQ8MEKzENvmdvkarqth/IuF0/vv6Q79wtGUQ07VBnLH8FPCwgtwSm55/evi1Ndm/RjKDqMO9tcrOlLNg8yFG2bkwc/BjUnzYKcaru4GEuwc0pR",
            "0FetCLUMHk1KQ8/uMyOKQ5TNSsPtq5/pFQCg0eaPZKAawA0sodLvjmuiUKI+KCG+m34AFDwi5ymi4HkUn6gkXKGd2hnV/qcL5fYFiosPaU/8cTQzxtzq8zWki+z9FdxpRPisu9LYucgnmO1gbUTQs7GWDAiI3fDPV8q0Yp5rAOcyNPRTQHbQfwEIUwGKxYYZdXfkjFEwnstRKqh4eTPIV9vl4/luhAHCwo6fKe/0XQQGEm7JnlZeZjYyuOm+RHQc+k43vyzXXldKZr7guKUy4BOL9Hp+X562yeWEgdorWSCB1fJ8bfSVkDdAKZBgQhyvuJjf8kj6VXYsxzRehKoWyYvrvvijZ4DCneP7en3KrzgLHEba35YVh7X1WYaMwl+8fPkcBU9bepTK+IoCw0NtIw4/QP0GYEM/+ujbPRmkf+cefhyCveqU1ThSi1qN817mxU9IH5EAF+K/HpxXgpFLyeEpBhnHoTGct7GN2c9565Vg9NPSpdS5VzMOVetM7dzLH7XzKlBbRqNQMiODNhpmgoN+fqsESHp7ajWPwxLMj6JDJV7qaYo/ci27WxkvQ5tlFXxOjkSHV1MgFCRBgaPvHVoeymrG1GhYDNf+bq1W9ncJQDquNWvBRTgHCKH30lLdoDyxO96GGyMEa68Uj8MxmHmAorWBTNB/E846NUHkBZ1xWLDMUO4Jug3TNo0L6FCXVWn1EZoaXpiL6ASt/P9V+OQOlYVZjP8qzW7opFh/KSw8PsBz2gpS/P1PgNsfTQS8m4rgEOdcHWvqAzLCpqIwX2DEWjROhfUNjgOu6p7nPXj+FpqvrSlxxslsfcBrDc+4l6YSEZSDGDhRPeoSSH/1zu2f10kBqKCfPcA+9leBAYpeBPdNQbntAhfvwk5Kb991XZP38OgPaf9nhsvJkFTzTT0M2qDBcSx8yFkMyxomQ91nj5ciiFe9RJvDSZZJc/kGN4H6r2ExwWam7Xl94y9niNEFUZ9Jwv3asiTHvA5/",
            "yVNVzfrnYcIYw/ITZ9rEC0Y0mBRz7dKcKYU3wKzI8GK7L/+SvgtV29MW75HfwzyirxhYrNpAu7VDGKmjDnmQgcsFvSE0vA6G8Z3/jX7EciXxdxIaZUnpc+1IdOtW+K4RYhoe/CPKwF7buN3OaU9k8Gvc/SAseJv8rnnAPaKSMUSiFQh4vy5EiMUsDd8docVk1WBu5mmODh7gjB7ghOnLE35nWrBUR7Edc/x6feKaEp3vdkimeTc1tB7iIBFPLL/AdwJgDY/kiRzsCFwwQAlyNeRZLjhM4eH2LQhvBjtb0M9+IGnpnPC8dVMUsbVYbwkxnog6pVdoIiGz+94fTy02fTFlx00gdFkjPSRVwuZRbH7+LITBaj4HMKZXQrA56yKPlQvi2xTKE/JV72luMwKW+02q3pWkFf89syxun5gDwz/Ou3K2+Nd/L4uSLoUgftLF2PMz+n4emqKySsLTE0vPxSAa4wgIcwxXiyHrP0/2Vr38GH7c/zKEVTIKW21/DyxRBjrZQdhHJAgKw1wmMOZ41r/gGneXZ6XYSex7GfQmaa1UQSGUR4TCDqRcmSBqA5BI0x0k4Ihvy9ew+HmbA5i6d361Hw+vkmFnzhsMzjd5H0cHXJt+cU1+4tnVeDEM1GQAc4t+yhTL1j7CiuBPS2I1Tb0jcj1QBghrKuMXA0P/yVnezDX2VK8bom5ITGLxDHgwYiGSRVcG5HFdjawY0Nz1Ejz8dpI2GqKWqflI/7lV855JRuaJFtJc1FsH2EIHKPENpTwehLUluiX2/AhwmG3yW8Pz3tU+rOp+bdgUrHb1hzf+a/quMliDCJdYrEK0Dj0MAi22ot2KTXhpO0bIiUKRhhn8LtsHj8+6+68GiS/rRR8bXdwAC7qvINE/jxwrajIcBkFpBEasK4c+ONIw8f0JRr7CrXbwX3umLC4L19iVfwg8gWvStsxZ9MHwzqS+paSd489vMrfVr1myq2SeMtnXfLc33zC93fIQLYl25xV+",
            "SmW1ndMlrGexCDxGwiri1wfa+AFkMA9nzRcnJRo8fJfC63Kq5AuDfwAWtzvwS8wYFrPjJzCPpyN0zOlLgdFgFz2GNrKi+auFBi0j/f14LoWNv0HuXsmZCt3ERUR4hlvJExLZ3k+XHcjmpahnWCrwOQYSRNyaErchyWlDnsAiW+ACdPEnMob8S5mWAAALDgN1kf/whxoLywT6EKrTHYfmOzq9mvHY+I+QlVA7hGCnAgjrQQ/5S9iV+6EwrwIVUeyKR02VwJoMmaiM+6qVHUts+gKG3GA9BED1RgrVQAA/Nj2hiQkjAfyJCgOnMe5sMaaD6guBs5NiC3+saFXWuteRi+eYfLj+cp38cwCZC0d4Ec+lQYCPtEgWLJlc6eZ/5GY6VSWA5QYlOLuqT7l4j+KiIzSkE5ad02hdXSTGR9J3VoV2+YzpInsqUB2PpPpgCX02ZUJs2grFK74RWtdBL93aiPe8D0IKqFfJuttuilz9mgo+ct73o748X+BVnXhY9WQ4s2OdjbygRrN8mTafM8KdWRVjHdC+1NaqNbHl7Aquurt12zeAPbTyZFSwOSwO596yynd+rhaWiEelCMKn8cDYqD9cPls5/uNIwxh8ac4BqFYfa7HCrKyExT5APPPVsjNp/74jpWuRI87GcscvWPUiOat4eGv7z+v4CI6CWtQSj2z6MhGUKfsVvmidw+6oVjBFY9DaCpZc6opHegWkJAXCIaRtysr2LWBEFso4o2xqBagZwdG6hSQOo2iHuLmstFmNbNI70ipGKYh4HursHKKmJPSPWx7fG941KWZTkUuxySPGfVTj4F3wN/7CUs4w2zrCC0+8elnqnN4lOlcdYirk1cFPYx5kQqb5UAg+ChZdgxHbL2MA5FqVtOl19/6qYb7jwxt1SM7NBsGTq8Y5rRsW070PnaEXazyE30w83rlQYvk0YzJGsX51gQfN8TLMYa3GoC7QvNMx/36mTu9QA+zuGs/rwEJPq/ApOp6IbN1K",
            "klegBftY108ZR8s0HmD7h+IUvfOTvPoLuuG1SNGk1p14DiFK+QDMjNyBoiRVx4lazZ93QdfTl7PPNPnP8mRFBXqSO2QDxD9YuPB2BikmvEKhafiM/WR3hTkx9FRvbwpQcR9rfXwe6Ke9RvcA5ML4b26mBeqvE6nXw333FJyLzQayxeT3ri647hhWl+I7Bip8mT4NKfgm9LUX47+dZck+tZ3k4R8Pi/aNtwCxVsDH0yyiot956k+Pt+7l0WhoS48EQi0icJcAP7uaGWIQP0JvyycgugRy81W1D6oRekBF7J4cjU5X1nHWyhVG8xolNxzSIZevEH3d7Yl+HeIKgMeThccNd/ZNcdwnhi1LISyED+9AYhN1u/IoMcWwxK3bL7FyL2Z8SqyIF/xrnvT3VAEE01RT4Qc1ja9HKMXutmCQqdcmiIm8NNp5kRn7TWE2IHJzgforx+A8EY9/DW5xGu4N2OVkp7n3QdxOmM7bKYdm2yvC2vPVgl/RFk0RMdpl2JfTHVptBlvMqJA2XYZoTA6Cmag2OAyD+D5LzRT9sixi8+vwHfzOa5oYTPkcWiGPiKCWOVkWDCosRXzgRWrsTSGdH3qXqYN8QhcYO/eG6QjWDKUVCu8fzKcnhJn7vYYkPIBRlv5/zY8mcKQ1rUAnCK5SwcMsI96kp2lZ/YBjc3S888xSZhROltovftsrN82s1tGN5lddPUm/j7Ga4MqABa8XHhaou8szokrg/Komy6PdYOUu1a1G42PbCHFkB6K63f0onj/+LmX15qvg4PnG5ZSRkxBNmDKsxrUpRpnS3Ufj6ietS60vd1XuJdb/rjDilB0F+EmeU10ecUaID3eZzbLC1nbRaIVw+HldIfNNm3BnNDKnaRix25WYQZSwKC/AZTpW221MHxxgmIWhe2r48Q1Z+P4kqhnyJojXXidBzH2/h9QLLcRF4jzfkqeY/KCq+XadTU8XzhxDs93Z1qcA7RyRFq4Y9agmu7uXqNTefy5S",
            "g4OKSVgSB41Q/RnUoPTYB+dydsJ1KQHP85dISfEL+l756ZRDeq0e1LWTDHRcAJUBI/IqLZk67zjtROb8H1FK4zWRDpbxXea+PEJ2hbc7j26ryY633xOhPNNGNB+VgnPxOM6RIY1H5bP7CioDPcopt8uN6DGkfxw+3r4b+v6TWAU5pUzIQYQpRxnlO0JL2e+v1MPKV62jqmP3Bnx9Y9Lrbss/zDMiHdqOGr6/TsRUddznxdjbEwjpuDEuhqoqV+ZW2cAmkAPe6VfxBYXi/cobSMCtNPWJZLWVWkVDxQqEfIK39wF8I2+GsWwNn2+o10gvGtmGgdn79UkGTjUK1mr1e65NQ1Hygi4G1lTbibwWvmr7Ja+SRM/HYa6YtElVQHAn8HfYslFhQ+HTRLeai3zXBRNrjtOMllHwegSOA+VSpXfxRfO4asWN+jw97r/KFGCuKZqKhGHkkVUHRmqBdDFFNJeoJXORn73Svu2+/byHNu8MovBmlzLyCbmo+Qr3vf0k32iq4WBPxkt3C6bU0Hx3U2SM6rlexeKYsPqZhegkddVtwft4njsBjZHRN3ZaXjNpxeNDZY/SFXU+P8gYGmBJcq94KfXw2SZ7c+tw/J/81l8DnWeOBOV4ZmIJM7PdYCMUqwsGGfqt8NrYjes4uHcfMcrJjOIJBIUW4agVgkwagFefgvhsVktNTjhP6yl51/dK5SVKSzr+NiBngZtOK8IzzdUzuHxf1k1/FpItMYDKwFeA1btO2k/aKZZE6h3N2HVHEQGM+2InYQL1BAY5FOj9RsHrQvjohQNePQnDL2ROf+3Y6yLK456Kmx2UVhtuwvAP0GRdUYxIbLHwT56cH/jhoKSaxY4zaFTuBU3rLJH6iWeEN/HHe83TD4W8irbo5Rm6sve0wemQNZmVRz0RYNLOC3+9b/EFNbDPkkPxraeLy3D1Rl3D0yGbmAeHvATt7HDyqkTo3EnfWojg085OIgfVQdoFu0v7CPLRKM0iKqqT",
            "vxgyOtxPZxb3Rz+YbM6jfz/hFC/8ceiwGEyMwrt53binxeoDzMi5BpVj72mQ3UUU6V+1ml2bdzI7qASDJgitfUEf14Y3i3ZqbEr0gE+kArbm7TBOZO+J3qH+Xo9kbw4aOzlGNl/atydaA+ilzQ/7aSlCMo/VjR+bfwom8beuAzw5VFXSlY2mTrU5kw/1rUhu511bGmRBT7Nsyx+N4Cb2KcE/hMufnB+dbgytzcan0C9ffiAeMGceMFIzRtgUT5jFMy1RrT6Jx8x67URST0B4SrA++07jX2s2ZIFEkrTXb5tWLK6okGFI5pJbRVpvEwwqH4vx5JadXkSkZldNZDT0XoU2XXQQ6mOIM3YAjW0KruS61KltKnjockn7xu87GKBemwEIkD9Pps7pJTkMVAuRjx4y4sEJUDnUXfCe3DzkOj1Wbk3T4OCHgpCbwBvgYpnvRPr9ennb+xTnmTJXVxsdtETKHqeU1xmhah8QwM2aRnJ6qlhbM4C0Vyi02ThUBwm3AwysunU5XraW6g58IJbXN4KBVz76lVkQddlU4NJ/EXOPvBOXtkJEh2tfPl8sz6KsMLeercHx7GeHIgdbvDjai4NQ34UDEzZYE+61oxQuPgMKIsLxtOV4z+yiZOp/VAFuioCp67/dltFHmlVEBeWKcrI9op+vcHX+AsADraUGs3qECvNrhipxj5uIBck3wE0n7fiZX6DANXLcJAVzr5fUiBreT+dl7V343mek67ADE2wN4CtNhzPdWx2RZVNy/CpJmTDkgsPaCt90eTcURRDhYdc0B61AtC9bMzhhGWTufOvXVrcUqIRK+KmkpL32Hsf2Fe0pLaOSwlwRZ94kz7/AAH+GFfob+uvgsqRCytgWVlm5judF34XX/0fhWkSswjtJfUAfIhVEwV8i58vtTkgweOjnAI6nLwT4DLJO+EEvQDcdlLF+cXTj/v9DyPA6WGYX6a3Q5zT+Y3BX/qpSBdACuB38Xbp/KglWYNfnlAuW",
            "8gGhtr2x5r4B/2uMBvlGtMHw2yxy2zKlRv9+O9ve8E93aFWP8XnIUG2vnc/x97SihVZW7qlXLFW7AzJTPOuiYthRERuDS6wNTqxcgmKB8THehW9neT022MpnG8A6JhD4aCMslKZXLCQVERYAWRJEH3vatKZR5MV25RarYShu6ICyyrTKZUxfj3DyTIh64KrtkF2UUds4MNnYx9aP3Hm1bYOMx7Fix5WdR3Xhh+zsoaGVXHzeXwgq8xO+63CttjC/BJOaHKUnlfJRxF1NfdItt8cLnMF/nBv+G9uNb6U9Kng3+Iyh6s3FfEMxCW+rvQdi4Om/p9aEHBudRMOs1/Cr1d+j3Ln/xRMhie9OI1cev1uyJVUWso3IbULWx0/V0g67LLi2jAKKismECWNNCZ6RddPaKupxJjApP6oEqAB34+4ly2NVPg9CuOc42VjuVP3AQ8XHxA8qAVGEcnP+OquhJnu3Pyq01vBduduHFowYKeocN9wfPFkUIbZevHkVwffYr6mN8KZo0/DkQwDWNsR2LkR3vRmWaeP7VDCwfRMUMo36ADA5FPOgYE6dS0UtQx9YJc0kkTMbGbCqpCZgBsaKTwfLdwgYAErIEe1q+ci37Aew64g/MVCjWHAHae2hrpLjaPU9zPq3larXp2ZhuVLeMiZ6WgV7Z7mULDbpRWewbi6wixHZ0Mxg2rmKEdYG8JYoj6U744TQQMRIcC1T6NZMAGOmrAiMuHpDWWvmoc4ZxQb3IXEZ2meX/Z3eIVsofM0QphiM9PpFu8gLief/YMw1ZZPefQmZcrEMcVOTlDwuM5IJy5OKEb0vaZE4MUA8WbP1ygbX4z7VPGAUsASkJDUPvKMjfmoUzVu1plKyc7m+TMYUqNcYVFfM9GVPDNPVWLRXUz7gudWFcAueh8/Yrr4NNTYJuFuzhFzBebAdE7eRWOXHi/dFDuEfLLUaBVy5cj9WQKTZ+SVEk6TpbPAAJ7GBfwNKgurBvS0qCG4lRTO5",
            "P7t60q/fnaCWqmWTDgEvKmcsU9TFqTmwEtEvRPUjOj28/7i4CxuNmiALTnzeYe1eKyFLsLpSMFhccJzvOAo73o315ugXUei3EwU8iDubKzWHzWZb6oyKRGV/vfgBQFbFGd1x0Xa/LEHdPcBeLK01y3u7lg2kV0Us32ID61fsqgvA3upDADZIIQdjLDi9pAXalRg8uXbgVjK8vicjEBdmjmbgzqe8hYAS6RmgngH1V9VYB2/LtpnzKQI0EJd0ckzmPG0oVN9Rp5yxLyjOIt/MHJ0tZMVgaUjz1888DcDDpZC6BJOtDsQS4PPVzVM0tqBNOkP/wcrHOQHLblR/RVCbWnvWERHDopWJ2mktr3WQKHYTbkT6Xz2Ep06Co2A8+qFnhts2q6bOifrXB8FIwVGKS0QKw756LSrXib5OgnbCu6JOPhGX8tHscc0TmPnE40oi/tHmJ6R6b7vWi1caxGaUrpdDhtzDSc5dGIditZ4THEoz2oP8GFizzAl3BCttUrXs2ER1xx6r6lDuNXrNLn04E7QRsvlJhgbrbMqRgIdDpnI0wSqsu1crtA/J4jJ412y//im0uw+73mjJLX+1lz6wE2ItSPLHeqcMaMhBhs1Xr2hm1sgxSpfHDsK6rK/YbqH/eU+YisOtvSjMSqyNWrkStjwdQFxG5lO/e7PaYn57vwJjEKiUP/3cSL5qzkfNLQ6K04gMHWmI6q0x0AcM5ia/m3teBAByZh2ONIidJZY5FfWr+6EDKlWSxgWJLjgwsL3PdVtEZUAXIkorRKra1U6tCGAjRSMinv+jBcv/M3u2afnOCHsMPpPP1XbrqljqbBJzz52vfv68nfQ6ZS9AsfuzgwCoqpV0OyQA8z7qcbpw3BGEo7EgImRCPG4uLaW/WYogJO+43jlyGrYrljL0eGQYyF7+HDGqsjfhbZD3ZzSYIQ1pNBPGprtxI4onuoOP7N1Xzk+MTs9O3R17Yb8GzzWNzJ0R8Jejdb/DstUZB58Q",
            "2o/9ZZISazt+53yQFbz02V8Hr9/VkjNqc7gN8BkE5gZiD+5WwEWAZv26maDF7pK1EJx7fSSPQPw4+eDGJjpyFxmONghYXhqvV+fkMtl4j1zE0lKgjkSROFzxVde1FrJjQWbBHupk/GwTbP4aHRPjiHw+P+xRaSWfNO3evam+Vw1APdR2wu5NoMZajYAaM382cAyyqkGxED6dLhzvUW06aluJPiLPUJkCtg0mSQ0uBJY3jgzftTd0Z0KMGnA72B5o8Hx2oujM47l/g4+yPcgE/JWHfPSBqaDsTCXQ/KTaqZXxNpTersakNjZMjj64OJNclh8zKKkxmTprRbTcyM4Px7MWQoiXYjN4zgxQmPu2IK478Juqp19ampzu0uTeo8+a8na29xzmg+ssMexEX07iEY9i9Bwrt7U3eVcFf6r0tkj+jWNY9ZrAhSWanhnFN+lRfXG/dgrVrA+HQ2FzJZAJ5GT5B8t84hsfV83iASALyHafHZ22esZqKZmgXJcvrc/8/j0RaPd4udFZWje9c9VKlommNf6j4PSIcIdx9FjsYrWPJdo0k8krxcQ8EDuqH02fZdn4qwJIsO8d/rWlr5y0lgrsiYmJnQlzD0BsehYyp9l+sFszIyHphggVvgvqliKpLudha21i5vnxrUe8w9adySGWLnJtjr8SGYGBjDka1TSdtFMxCIr74BfGqdW0Am8Zf/vkAnhcMlsjuXnqvlHocCCrqw84E3TXW5X3YA5ljIt5zpY/YKLf5bPAd26zd6CJoI8oq4DbdkklCCCHk+rleaWbOBXTXJDJ2sQOnMxHxa6wvngzdgR9W9IbKrroysZgZpoUiZLb2KFhEaHSAvPFskUmGqcJsse8p0dMEFBAZDUphLFUvVJAEdO5fTXy8DQIo/Z8LjR/2JDVIWQmkXKMWYd4jxp2xL7s14SxilbEhcieec3JDplOmgh6ZXUBeI5nIZ0QUxRzOZ0zAeHdj9BnshM7S3I0OVi/ZSlPmief",
            "ScZ1LxA3xYuFZH6gNhM5z492pyJLXYsKQPxVhReyGWJaaQKkjLo+3oUR3GpXqsoUkkbA0PlthKU4fVa1q31pDtqgW1adQqHKCgr5rS11lc/9INS3Aa+QcXMChJB+BH7YXNgapFRj+2vP9zY5/3FZQS7/2rj4VMJ0TIB0qjQM59/XxVAxdWGX+V3PKuiAjQzP0YN/3UUflNG1Mr/iipsihdrfxG+NPNJmMA+vzcoOCTxeKloCJTsQjKrN4K1DT5QTrWoHxI+vkZ47imXaLsR/qkyCWYFJw2KS1zulOLxGsAOTCBB2AAgycOmGRnzfU+SALYYr+jGWGRa+EplPBGnDyRl/FuDF9LR/Lo25yrhk0VkcELx/MYLBfEvqHYEzvcYRZgD/xvhHiMf1xu/1lG+/k+aRob/a0BuLiM+Rqlz0kroKr+IVZ3Xv3ESmDFWet2ExPvaFem607yZBsQRdKGl8yQ8Gh0/GCVQGILWXSYJJpOET/rr7sLW75RWlCPuXuXVWakdIS2wLTVFWIF/T9zRazMA4+h29fsF8B5qVw5Z0QIxChxQYtC7rx7SX1vqC3YBwUX/f5qNRza24P5lhiJZYWw2G+/SANSQ/DWtVvWo2WQYtlbE6Fy7qnmmbQHDB7zQqJKYFkIUhhDVfFPsK0EJIgjxWVpZ0oio+mmiPjROQCrpUqXXE4XvKQwRtsvAYZicxd7+6lNrOSOJyGRkE9Vwrs2rZdBDuyZVb45/gvj57n4nbudLeP5lqtf0XRyaNcLuhux/FvR3Jb1I7E6XklL4gqqmlB5QAlZv5rxj8iRj5zog7OcafMvyX/1BXGW3CjE1/icUh8h30wtOXoscCMFzb3zEeqzgWTVE5BEyLCuk1X6BvSXGP6mTEoH8s1h5++FcLYuNr7hXNdn8oPEY4CrELk/5RMpRqP2LfWpKpnh1ksyQenf/ABzBQHjuazQN6/zeIebMOcRsZusYqVPbJjP1ETBMk+sLM78l/GAugOsLj",
            "cR4nxnmNaoM4fFlQfhxmTRJL4gvKWS0fUVkq5F97kp/PQc4L/FRoHSymSM2KFHi2TwVRVzxtOWiWf8h3g3byCiYYbCSzlytXzxFoD3mZgHBbAHv0xbHxWjtrVuYv4Msu/TEeQ55OS+CSKlUMegTrrX9s9joU2lZ92mLrhJnzhyZsFVImbbkwCM3V9cJmsLxFsmdVsDCC2BzBfPErzlnVbY2qxR3tyTl8KIn8l7dNQtuopQIQtMUrtEgrmBG0IEOmDWqbWCHhsx7z2AJJWUtf5KrrwNkD6+T1MYgD1okyzVpjaDxNeAvRztxV+PxVqGZZZI8c7Zy1W716xIuukbpAPtUHi4tNIOYXXquMITaKyv8uSA8hTq/XXdZ36jROtsKOe74k3luKMpWcaI4eQ4kPkrAQwh4x5imlcUWqCTfSSoTQnOLX1jM8oHg9seW2bZRPac7nYTlFDRCJkaCASFW5YOd17bH887kemH2HN0aFG6QqD9cPTXYavGmcWnXyOlrxq7RWkuiObDTnfvn8260cnBBfUiDOtlYzCeEE/fngXZJIddtFryfLz416LI3Wlpo3yzPCAn/34BNyXSULRdg1M2eltnMgmrW8y5jDA/Vh3muk+ukdBdwrCQxxut7WCKQM0OsXAAwYUB5GclTSwzYYtYHodF1XyVo3AGGZQ0RnN1Vjil+/8NiFR2OVL/mVpiFZ8LMpOs2XcRevz6xp0P4oDkEIgD1+Zl6ukhIZHQFZUY6r0pktiyQFStUC/CUGL6DfN0vHxvoboZo1FZFMEmxCkh2qPz8RQb/ZbdR2tw+V0GctVt+wUBReOCcN7mjcHxQSDT00g36kmGBTLP81iL9xxoHSkicNDYh20Z/DRlLKioEJlv3AdjTs4xGsSZ0D0YxdbHK6gn2TXg2IacekCF7fllRGVNIMCJuR9Wv/yxvkKnJsZhYAPS6AmWBEmdI4Y7RyHb8VAy6RB5u+ChNzSHS7+NK1LBLOhXaMlzdiSJk2",
            "0iNdr93GB3JOqmlkqs8HpPSYwKo96HYu6gbHKtn/oVWiqXLKyeBgP/rkyrDd7tDEslZ3SsMoCP912k25kncWahDz3JHeBFTnL8gEhhwucUTe1x1i7Jkm1fJvMx3fxv5Z43dhq117loKoixATQ2S5+grcFcZiB3lZz8kt/Bm+bU3svY3t/7wtK8xl6hn7bcyVrZXMDsVg7VZaQob9/Qve0AgcFiWBZ5D6IB9M/LU2a1bT63oM0e+sxbarBG6m6a4tvRzeahL5TDlO6MFT5dgvNpJxUIJen1beA3rNwogKNRTbFjPaIKG6g6BA1wYXj8sWX39aUjX1YtCChcqS81SUj+8nhv7BvLrji+2BVciVgyAqXfrramxgRmvmrPL/D4Sx9kNaZ2001kkCM6UT6L+uluIo3zNoR3RER/WlIJvp78AB8uePl3wdYvLd3cp+TBAhJ2FoiYWKthj8Eq+Nu6cZU2vTgKNLkw9Q9mclezGRsj82EwexabpkzStvgRGeZhgZv39aUieR7BHd6AdHj+fMiz1EgGiWhuTi7LMWw+o4DJSOSYe4DZcScyXFgJKTlxvsdrJXzOahSF5gYDa6vKYTb0aNU4f2RZZKBM9VT2RZy6baL8Yl6EiO3gbfHUnNRcEOd9vWF0EIsi6qAYOO2rZr5duxmOiBT7InHXtQE2L20bqG2hQ/0T0d9D5zGhi0GK/L8wXIT+rrQQJYI3YJNMXIkBzOxcYPJz0Vio5eWvTNKaXojigeD85kpZyuWDzTZwvrEvEpdLMOzpw55ogz24eaE8S9gg0FjOqsVXYR/EJ/HoMmHRXY2LKct4rMSIrZ7YHOgi0wq0EnN12Ap9R0XljLKzE/vWOl/AbLp4tY+ZdgdNAv+Sk94gKrxd2tspO7TlKT76SKqJCQfTcPOMbiR1a5tIn+NV/HD06hi13lDEOmi7LvSBtecLaP4X8ZLxJvStjUIFiV2qch++yPDeBLn0/oNGQoqrImBoMUD0ruQ0Es",
            "Mzu97BrGb0J3iiODYTfPgQHJEiPwarGcRWzTimkchZR4aJ1hVsFt8fTeKZ9LveaC8eFAANrjyK7jiokUvrOJucHV2Xft2qzTA2UYmu2XCmWeSKXvJRcuhbNTC5YDqzrwCFB3/wOjTcTJnkJ9krHFsLnAZWOzpH80UDOMue1zlFQf65BH5dKF0Nx28e6o+1A7hQMpcywyAFJXjdhuqaeMmL6cdxiwukA3NT2Yscy715JXWE8LEwoyaGCUJJGfgWT8SMh8nMgbMTCX2vWBfRHRv0fz8YWV1QULUG1ab3T4NWYcpkfPT5gT35TinutzmfhZ9OGRo89mqFQ9pyznIMJNFJ/fyYx8VgegaQFsLMxAGQKmU6P0hlBwneHguHJUszhKD2VBE+m0qykgpWVd6GIOmCpgBUda9K12zhT3C/wr96ZCg9Bvgbc0+Glx/ddLf/QMRgUJ8pbjcUqANUM89q1M7OtMLJaGH/sFrYEi4i7VuoOWuYF6ph+SslpL2sF509eF5V7YxFyWheUUpQRYb4lJ+TjmHWtQBMHBTBA6gPcazqCWVQsXioIuQm68ve8017fO4VMG8Fk32KrkYsbGXWOYcyDSAYw0xvn7xX9QJ53nVBMfcmHIURpxCCm7pmC4CRwBhefHoBIDqgw1InBqHEsnKNL8D7If1xdEZkZfOoA/SY19ZFL3qBS0HmMLka4B9G58C3eSYmenMoGDW0sg7a4gOsypjcRatOchELaIQuw3x0s7PptqYcmG50T+i4hpLKYBpbPF1z32Zo+VDZEmeO1plDXO76crgWiWQAD+MbMBZ8Yr9kMuzQ3eZbsXE/qBmt3F5XV/RCmyXhJrffm2M4xZ4RtbZhyQAdP0mj00yNdi2BzqDHY433bJqXszKYze3G3l0pCBUAiJ1OhFSfbWFe65h2CRJkxjQMW4v/DFJfiKf87lIMriKdunDVW1cvwJmKOWBtEreahCr+5Q3Wu/toOe6AA6jnHqoW0MAkvrQYuZ",
            "pINszFjOxEj9khSUTXqa4iyjbDtJ00QYnDREZAlvnMx77+2rSxlczf3oAGVf58XjqkiPNz5q5lUNYqjnpTEfbBulEn5ZK7MpltjMeJp+ZJewhk4H7tTuz12yTKvptKpS2or3mSJWuCXineft22YQtAHMkQtuls2sxUS3oimjrYkiBHVknFYi6O73WUD1PzXTtwOnAyfvoopatX1gT93M9hN5zPzkBw2NQlgBAicd+QQC+Hth3+t2ATIe9obvNpNuPu6Do/lCKcXiSTGPhxQRcvs8qUJoTUIzD1CpdBg7L0VnJ+L5iJSyIkuCYwF2s7QqmPJ32IXSRBEBb0o28o0Qr0tibLlz8G69FlFhwWz0MqEMUOLudY8mazNNbiKyKiAkMznKvB376BTIStOQU2AGZcINYWgag34sF2bOKIgMUexrVd5Zpc3Ik1Adj1py8Rlrf2GKgBlnUOsSj0iBIFkUoAUu+9f8xsiRLPwd42T/oWzsk4VTuPWNWIXz4QRJxaYY5ubWm0Gzv3HdVr0c1TsPhCbKMTfsx9FQRp/PJEAvEpv6By9gbiCv+SZB+NX72P+yAbS2vkGRbxFcL1ev4mV6DAA335GDqXNBBVbygj0N/rWrnflTBe7drz2WCyP/h9c1ZSHx36vz/xmn6rTFE5hgakIDxloZJJeiK4DhULsohrytIMY75LRm4Ye2qDX5UDa59QyoFHaUVDTo0/8QWAI943Rck532N+z+B50OtEMw8LZa5hYZ1Ffkbj0t51QVdP9lQbxUUA3XgHE8QwImymxz3oD/Zidha+jl5NoaK3Ezg8JiQc1Zn0nwkV1ui7syvBkx8bUfSIO0E7NFiCkc6AD0lzOvqOp/1Zu1vEsOISuqxMs43TiOboFo5IFn+NxcjX0yFDzirSK0XNEIuXBESYP/jfJPFPjqY9jae6wDVHxa2d51Mht5PzzELMKDfO1scMEWRL4I98RuVJopkZu1zc7Zh+uk9gk4NHp9TTrWjPbk",
            "rtK8FMQ+mH63D7ZQ+UwVynlmGXA3cxoHyPMsGSHzHP5h/qMLwGtkMGjJQVukjoGsLp0PCoibPljRIMZI6yTCcwlG833u9T0dBK8s4NiudjTcsqjxq5yxyYNrqk2Q7GXIzY/viHfHK2lPJhtEt2sr6VGkgKcMSGGWzgaWARMOv1zXOu6K+xYuJMbyWPIbxo2wi6PxFL0CI0rrJ/DcuSVD2fcxPPUym8maJdxkYaFl6RAhTxlCgroRcaiBE+aIpQtG1ljEL6UGyF5lZEMsja7b5OxKu7oDS9bnQhpkVHFjopWKed9RfV0+ZTNTc+mtXFfoXbvO9b/nggvUWX1gwPdM9BeVdPBjeDvv0eAe3L3dBz3jfTFUqDfKB6qiTsIuvFpQr233oVHSFisr74ElOkW7HqvfDQLHk0WQOHhmlY1tebFihKqO/cVzyjZN/dawHDtI8xxsD9A6vHs2z3O/gOmcNBrIUK6aD97B73YnQFKO0iwOnGke+pEQBJ+tW3VZIcy47znkgs6QIx6lh22i2lhcJNGI+CH5oqFsp87zUhW1Fc0Fxl54sagD/+eKrRglE1RCVQu5mu1GsUawbRe94+/6o2pdZIhw9oQwMTGvputoxQ/NmkO81O4hvBGEaXlGkmkVbcHtpBo6YqDJW8HABGbl3Z+3wDl8TUHSGNNc+isAqiwVe9Q7YOYU7NL1KyutrREGqzkaEErrBxZZ/UFLK9v6ngTBFeOpyoM0y2xknHBkbSoiFFzXFZ8a3C9Ku/ZkSiAlkzH8vbRaPkHJr+zyD03U/N5NCAXn20Q6p982porpkNC514DvhedwHPhB0fu1IzsQlO9VHkaMBg3YWcdMIrCcMoIZD6PBjxAl+MtuuqQOSi7yRfe6zxHo7ah4yeb/tjXAB93jQOMejIOUIhcNaXa+fBFnGpoLoQTVEZiK97nUqeHRafC46svOqY5Jm5QGLAVUVaAc9qqb23HltmHzmhZC1ZoMVKxsFxhnTXlEpXEm",
            "9pwXS/n4HY5H6sdA0jF3sHJ3mLUu3RPthGOMRIHFWRdWRBeSZQO8kvdNUvQtkZsAJ/k/JuMk3UocFFB55qKAVgK80lafgqZ41BMS5ED3iUMNZbz9o8cd6AVgvxmj6R0yIAy5d3FX+4bgbdkAuSOZw3CVEePa+U57X0u8aWy8+AoX1pr1yiBuO0/fOjAz8CMoUjJxKXWLqhytJvJ8Gp5BaWGcrPoS3VUk6UNqT8lk/0mfKvX3iV6GntUtKAx6CYWumoZ1gxm6kWkbAGeEKIEJ2RhHvA1sVR0pJtNa9u0kt8LMZJzH0jMI6vrnXh3OaD4ClNvwqC/Efjtxk1kvsGkj0O2fHgpEFgUawIYlntoCEAI6Ipu1/cnUYoFXLHH5UMyrkXvs16CWgz7IiXb/d8PqWcCvOWcAk0nm4dgkBd7HLuzvBAv3wrfDDEtHV0isxRP83p9JclNd3xiwkMlUxk8dw09HL2b9dub7G5Wy1jXCoh4YfE2UYBwX+RbU/w87ymM0hb3Dd/XUaWD22nFB5r3yWLye87J3bTwiZmOO03JatH08RnJizIoIwKZhD3rETjOcxAx4rVcfx1HDbi6b29Hfwh8+h3M4evvx4HYWC0HX1tVi5oDOjU2uSAN004A/je/ES5F5Pjv7N/N0YMd+qFnc/5vrJCQLpRbfzW0fxXiq4hWmevVfzU+mGEKegcMExaoIHKtsN/B+R5gzdHCDbbwmOKkG7UCwnziWfpIe41k/aCGnEe3BePhTLRSwWkhIqX4OzlNs5DnG4IN6nrpD3p86GzIP62tLoeznXC3E12P2g35InD7C6egc2BVmQlV6HFxY+GmjIOXsb6Tj4r6OVY/gKn+lUb69sf/S25M0dIHgo24mMgLiSsEsON9MJq4uQiw46FeL+aLZAF1Y6fV1EoA44zBSl78NdbSOVwv0KwAqMzT0FZn+LjVRwj05kBruFAcGWq6igOckf3DiirZY6+zbjD7ajV+0VJCOtmazqwnw",
            "45IYVGCAjjsQmmv99N2HYYzZb4avw3W5FLQ8e0SJNS68eooTlpPpBXF64r+v86oUcA9kvCUqEX3rdZVYPtEgY+VkSHxEg/siTbAkEsLeJ0RqQLXd2BSsSP0tYGFF0OtzUTf31JoP5XEKUTkGBwdPU+NpurI7xA1NyVgkb0sZnvhHi3PTCwGxtHjMvAP3UdSji1UiDKjUjyWD8BwETZaCsP9LcNfCC8TUKzpUJzSrd5ZyKSnJZgko7lGucGHI2cmHdzv0myLJxQKqsfdzMLV8Rh3yuB7z9hfS/yvv8ycxMXvGbRbaoXvcj6xHLu6K4GmH5n2J/nYNP43KGRAYI/o7DgFx1bIp8RTIfFE0CtPsGHU9WXH2Qh7Y9yr9p63p9fBwd+zQigvfPGhgBjXSIC/clNXB/06iaAPOTESQbryB0KNtfZnYfnMEw+zj0EZeyqak4Sgd1xg+bYPNgNtnKp6FtZGEsHS3qe55llIFVFKd2CAkAl0FtfXM2WYTegCZxj1bwNZ5MDTqKBx1if96Ap9gwt4RM01r9shOgDOEdTS24meVYrScP6eAaBbSdOeRecjHYi3SHZfgj1PJpTbg51mCWC1FfSX8RRT4sJlMIi+VlRRUc6CtEAatVhYeE/wxJwxlbERkHOh3jfhLQBO7krli0oB1aczF+3xxHFlNecZnH+5XG4X047eDsLqMu5EUwvyfsceHROQZsQuiqhspCmPqmARCl0hXTlNqiR3tZknltP1rIGWrhK7fTmIq0+w4rPAu9h+1mUQPkhGqDXfPK6EAyBF3/nyGGcowmbaxmQEZ8L8bB6kG3klyPwKwNROpQiPI3g6x2MwNlFPb8FXtbwKN+7TNGxgNfQx9gz2oU8tAZmf0I7kypEtSYnhD9eBmidrVA59SkJrgE8Yz4e4fuJc2RrOgrDnhbEgvmb9DoGN7AziOOZdhO8+/Ce86O96gBjJyam9Nwg7a+S+yFs5Ncgc1LqQUmrpUGTf6hHDl0wfm",
            "ekM3omwNhtD8E/Oke46f9CTdN20AlUhS9nI5KEtVkP13AifZraHe3ziXKxuR1If6UdAM+ZzlkiZpamvQXCPsR9qhjHoc1Jvrr04LSIo+9wXLDPrLEFaeLzKEXqdf9WSXjAP/A60VXO2m6RuVjRjwl9bIR2VJ8P+7+qzcUaXzgL80nUPtopPzj6KwjZisKvjW8v7DUIlUr3uNNvDIWq/kKmi+tetmp8KU9bc+pphLJB434W99gmshCQnzjSihB1SsGLs4amDxFYcrn4X/O+zPEXan28BX2NSS8x4IRUL92a5f01185xCkWZvQnJe1fjOv0PLCUhfXZdKss3Yh7vQ6RjY/OpCi7h88EYa4gLuCHqln/l4/J9LPeQRfp0544KZnjYcWaYxPHxCEVfAxPd2apUj5/Wiyp/6e44ROojWdnVSeQCYO0GbPVeO4TrpR51SuIRrzaf8gyuhCkGk+VQZMphjihfG+eoGHI7Zt/ByE6EldYN/8LxkF5I+yxj1TXcTv1Q/RXIjBcdG0BvVAAGAz9R+6iA++PCtrWbAYeGblP12PVCbcrNAmTwaO3ncOPG/s+1ve3npwwmruk+t9ANreTQqTfjYO98osyuYZGatg+YAsJ17erw18o4gzP1C2Ec2CMS9cNXjzoeerPcBZZy/TZq5q54F+zOGSAviGt3yH4OXBDCS7opyCztJQ2nUU4cYEH80KpeXtPWsDfnEp1q5PMOtOT33pli6ACiGAQtIT8iLwPtA0XaGzNMstKGfcg1BYUATb//7/idwgkwFvMloP6TJPIoSdydwPx9p0HpUZfepNPFGY92M+BMoRLz6doV2kMfBjlgnRbMnSwTivtLirHDLVy+Dj3pwjAkfuv28MH8FxEl8rd2DkOiP9AA7FrAhrbaa0vFn1l6Zq3pBDFturym7piyeFoKkX+XGAJu4pulCkfz2JWmZPKpziznnOu+lBFvhZbEwOLbyMrc489lwxKqC5Q4BpccoWXkfQ2rRQ",
            "j8zgA/1yJ1JsQTVfCp6ovdujZ2x5VXAUXOmxkWw67ck0+mI/wm5NxD7hj6EvOAEnNFGXwK/rwbsTWqGPHK5j/1twI9rmOox3xrYJdVvqkSmdfAIXuSA++bvcBcYbfYsyA9y079RfqYqSSt6t+eEdaVw+AU87vdu6DDuCWfig0WEpo9PBN6vooc49qAsKK7M2tcihZDBJvNLExZJ2HPQgxi44c7n9wolD/2btTZjCyZPUrOqXPMxAR/YwtKJqrB/sCPyj8gTVkkIlBLfHUvgDonD9+Ap4/30IT1fZUD6GxA4C9ngtPuG5RqCkWYuEoJ7i81+GLBPfoRgnfmX0ciNTL2sFGC0uEqb8LfJ0MZR0fIQvWzQcGyLLJ8d0QCA/ELJ5hxmrjTxQCniyFQf5L9iiSsETk6PJnCzIckloumru1iTegaLpr5tmcm62q8VhiYHJroW6h5tNFARr3YfleUpTBdSo/yPAvGI/6XYHWyDXaI+OfTlGy+uPuYpkntM+x+bLdoeuKY2YqKEaSbZ5FLzfo4TvgCQmXskECG1J3HdsK6py83PZwlDZGOZFQrRJfi7U4iE2A5RwJhmwX2q4zpPu7G5aScxROw6oW7pp27DTWzW0VN/v6iATBM+VmUazVW1iD1yShvTzMYuSTySwO3I46sQ2S6dbK19k78aFcS7jJjL/HuNVmmPQKp+kjzuAg1xnNa3meW5rdDzBsjznGcwtBRtpmxRp7HmYzTwQ75xkvFNIQuhLTNOdzbazX6bXtC9NEB+tXFzWDkh2dQ9AFoGDXwYnPrLCgQAZi6l8gt+N67uUudAM7FV05SlF5yVolYC+rQjZfNu7jUzkca+fNKXJqc2nrAJ98kwxS7lH+e/BkewW0k4r3IFqroAUuFk1hcKGqh0+42jXodjj5abZTr6nXR653eqnOx0tZccT8LzV/XkpcRv+DXCFH+76ZESlP++ruZKz4PoKE3jes7Jm/ABtMVmkJI8EM6BrEbu4iGLh",
            "g0Lfi3MSVVo2gmqYuRnZh1Buw9aNHaOjpwk/Cwm/lkzd6c5ObKIgqMOUm/Fu8eomczqptAxDAsbvOJ79ykvnzl9087IdOXn88Uo10x5CUoyotjxikaP6rv7OXLGASrUZMULAeAQklLA3OijkWGyVBk+W27l6dLGlOAtcq+ezT6kwThi7TEHsEZL/SewHUiHvQMfGsViVC1ier/rzB2azOEcuiUwwj45geRj50OHWWlPJgdmxP6aBYHnk2CdZP3Amcybno4t+WXCYgi2pbmfSJRQOD1QaxsCyzVXRfgzrLsLvLk4SIa3bk7eTtuOYmeLl2EvnDMvhdK+EytrkZrCFshsuSGXXxpzk5OhlQq8tuc6qTz9uM4+WOJX3cj51THMwi1mGLQ3Aq5Su1+hRB4HaCXcYmiq+xzMpXG7Y9iLLxlMf8LSkLUI1va0X/XfDs5SDs9xlNuTYp7tsGJqhl2beS4mGSjeBo9OfKgC/SgJ2S0LjW0NOE/UHoxAlJV5HOrxXthTK3WN1An6kACVXXgjZP/OBM39RGi/4l6I5Md832GsLR3S8ThJib6QYiMySsGMlTWby0PVj9nY1VJn3w7DcwJOZ75tbxuLbTHvaP/HEo82if+ItsdgsH01N+Nr+b+mirF0hKU7c2/zsI1gjV7L2R6O4Qm2qzDUvHhlbWGfZs1FQUbfwUkBO4opGiZMZuGkk8FQpdLFX0a9JmoGIihYc3Ybc2z7IFagqbDeBwzKMerBBFSxc4y7ewREiBzwLyEmjwacfNa9GveVmn2zDJBEJbQMY3Z6sc1qkmFjy8xSIahhPxlQNyFLED7iwl98zerzx4EcLPZxUgDle/hDVw2eooNhqVOse25EDCxbiLFp8Q4cpRRu09X5LtuMYz9EfCEy3UlPazCMAKA12s+gcYQI4byt4j8sUwoaeMtRq/mdfIHRYwSSrRRF24eycDK5FPAgTIxx/fkI+vGxukM+nhuJrKJu5j6nGcb7r0MyrOlyM",
            "AnT9/AmrhKojgTjeSfgGEUTCo2sdafNqD0/S7Kz2cXF1HOT2Y2UGrLBEY4Lu3cISHIDaUheUixAwsDThotN0OTiENH2A4ltrhk/yDMNN0ctrcmncpRCFxV7lxrq1rDVJ29kIR/GjLPH4COnBLSuq6N1eC1/YQsotOTL9EanXtpo25X/23H0Km+GH/iXggeDAKiiYASXo4WAyC4pSxZ/ZnO7ol3A5meluMFWLkQHDtuRxlw9ITqNio3L3Ep1HxCnfTI2v1Iy8sflVCjI1HJIqSi28pRuY9HkgIIUrq0cK6KChVUXZTfZ1NvUhBlIiSSzFAcFwPyA3qMhqpeJfIR4NfcgHuUQmvv42RsHo+wJCRWQEh3HSJJS3dCqzeLG3yJuqxkzP/0LAT9llE7dbAk70rd+j0eZS2eEE0N6UyMLQ7V0j3nYrmRIbGJs5po+v3fbiDnNuXjeDaFU6LyZRxBTbdkjxGWTXci1DmAnOtPcHzgzT8uQ0BOui6s5k69B289a3yoYK2SyucqeBIgShcDUBzaHsOT81DDWYGhZTr9Ckhn9WVnT67CdPfVsIvi5kClzDmVzCWOuZcRFvJ2d7zE6H7wXh+AQqthfj57srusEEDM19c/oaMvQhg1qGI3T7OZ+/gVXYDCSoLIYT6t/IZ+eFsp48Q7+k/scvOaCxB5r/KvAQubbytRW703ZcbLrJR/3QGyuZJLhxDZP0hhWrPIKALhisO+5GAj+X3oxQ/UpwAljuBmdnUQw+cEHCy8MvGSdbdLLivgy3Me94L8nbPxBtzCSE+XEQzICsVtVYvMrQ9QhpgBR8Ix9oHRRz5GqW50CNdoILx94fH+B3y1HQB5C76ImR7avl8oxtmLy6T4XRpmFOvWnAJiLj3gARyIkOx55KKcGW6OCtzvrFBYKL/F5OKliEap8zmhzrrTt+RMJcfJlXS5AZBp7v5/8M02cCATU5rIHdkZkzAAc0RDfxO1lQhkv6aQgShB4NfHANfoQv",
            "5kLToTSh23LgFbLLvY09+ZEZWQ8OkaNIeEymsNwb1A3ZOjl33oZohmcSw/H+bY/zSyttABq4JvcAlkzz8xhuq13spUqYgOwr0D2YIvd/QvghYpXYFQjyuiDC9SL1Uz5KMTG5cRNScsdPMvTsgUqXzg4voNraSeePUy3ae6uw7PxjrT6h5EoMzDGwSzmW9pouIzQdOC/uFR9yFypZ4TwgHixQ9XQ8X0ax58ZMX/Tks4Y4PAPbd6qwqXhUaozrIwpFhzcDBbvvY8UaxHYRaKdJuSJ2P7EDsqoxM9o/M0fCCwk2UennyCFF9ZsICZjjSaTFVX7ypMCTPymMs82V5f8V8FloxnHc/+sRxqQp7w6rT9okukIruPNl9G8cm84rUtybRZ7B3kQj4A1yJF8lrPv8EgmhL+1Hfa96WWETL7Nn2QiLLNEOwsUBhxyLOSK+uwpwf82lzRY3CWuGKHsTS32RLcOOi0UHuTtvDNdTy+qApu0ItgZExqF55ur5sjkwKgk7ORdNuqVL+3xkVDkf2ppaFj5x5SDcshrPTLwz8bA4JsZNXZHo2ivPgCI7vHOlV6a07iEbt6HRLnYKq9Wzm2Ft9Zmnhx4lZfcPnAY6kHXbna/jRai0B4v9m6S//Bz/J5U02o3DsNb1g/gW/3Q8anRdiZgVGMvFCINsunFhk9J/wm98WnMT0JMXeJBqHJIITKnKrhQZINBZPWIeTyx1MoUMQ5W3bR25G545St6SjT4f3wy1alX0aqfr8AGxI4Dx7jjr5jyDHPVs4l2x0XoLEEwlRIRidrxSAz/dr5FT3tXb053iPTj3nahlgv2CFzFBSeoZO8yMagTYgb7meDj+nskHUCAxEpdVtGTpLwOi0kWrx4gH26hXhzAyXOuvrRaQtEVH7GnMwVXPhDV2eqPpqkZeoT0WHx3aDywewQooZNiafe6/qt5iAgP+/bVvGrQjzuxsGAkRGRqvdKsAQsMaYSR4+mMrrOdVGU9RjA+54kxE",
            "DpTmt0r2WOIotNyYEvCxsXrjWgtwKMaI8cLRfg5W+o7xA2QcA8pGrWHQ6I3YEekH6EDyVdPkgkVOg4wEd8YKfjfm2exVzqpBKm4Qvzgw8QTcXgZT3xUAfZjECsoZ6/Tb2tk+K6pPzLxgP4rRO1hkNVs9o55eW4JFsEuJfGOvzrDDJfglCalUoiziIV4JS9DAhaiF5zKtmZrUAB/W06EMbBjaGyK5/hSbxB4qGocSlVQdCxl6VpV6Ad5lVJVbXn5TH31YQEZuinVNKiVIXaM7WnnpytebbIrpGk7U583qMY33M9dR70eELemwXpu26NCLQT9frEpMfAY6rCmigaxT9IfHA0zuoqqhJlQBrr2vcJqNBuJqjT4HMmMBrDdFSS8RYkUq8KtAgJpekEAdGGOz8FWOxPSvyNoQjSJlYjENm0FW9bvpY4Nhx/XNLBRYdlTfV0cJLGcKWE6G7AQ6D3U10nQB4TF/QLmHVlKa56GDEcembYe0Hj0sG33eQ1OAT+1z6ypQ/hp2FtTfU20sd5GFGWsN8781cjQgzj6yuVq6IDfLTarNVPih8McHMaL1qSNh7D03lOjBa+1qjVYLbq07Bs8ERrYH4bJ92s+hCxo97zOGWdEcP4PtNw100sfEGltk8sefPS6GpecqoM0LSIgZGibIf+LrpQSdovhtUIbpNl6bQ1+lJ+OCqdUJMkuzFvIxpf5M15s4+doeYLBC2J63HfKFxOWLhVtW04fUloHgP62xwL1VD+4RiE1fDwRNdSV2SIh7hHo9Xh70Kx/MA+pSpr9ljrWf+ZMDbsJBiJX8ikW/F9EBWlV34RZa39nd2uxPXGoL2tmKBTQMm5FvvkJZshemh4DOfVGFnSdyKYjTiwIdmY2++ie9jIj6iYMdUVpmskKCuhIE3AnKNUxhjGxcNFzmEIH/oXMDhCkW4LsrXtWD18GxabR8h/fpXOKEyxHUmK+UwT4AheMkCa/TfA1EpMJ9Jpz5JZLd/WAvrrvu",
            "1Vsmm6HeVkVdFseI4OIhediwRDp+eOJ9GaXA9UjkJETMqJZiDdOeupdQ5pXM3NurssdzB4jxil4KI8WBCVxmcVKfa+uUKkDvF/3dYktoXlQ86jwoREVuH7VgpvaP4gKtuyTme0isv67qrhiDzNgrfsWvXPX2T+dHF1Uypm2sxKwUlLOXm9W5EBlHVp0RSfKTNLOFWacQEBpXOj/d9Y8yBoHOSU3nm2oF6D+ITB9uFW7lWww25XTl61ogzFS6XQPY8SKWH3qTY2qJOXNmTtfdTtLqtOwZcwnqOcsXXqyHXkQYQDHfRUBtKkzOTS8zKq7OV328dVgVHLU21wvr7LIP/4b0jlylOZLOOyIiZsswppZwfav1F+BUXvTifjcsvzLXUingoAkLRzc/A5JmvHYQUHKxDDpdLr378k+rNrTO60mOr2yvc0gLXgLh7ZtW/Yakn59qm+IBck6SJR0xMdKPMPTg+lFSzKR1MJ4UW6Tb/hzA2SUYn0KvnxjKzWfZU7iNNT3UuPGIIaOSsXmuIcC9wmXVBq1HKjJa1kjcr9cQy483bNg+q8qM91xUFPM4VpgGMY+ThTMj5UYEwR0KYZutSKfUfJlEi8wbYLPyIOxXz2plbfx7lOutnyNtTQEEW1rTAae2sY70r8p6hldML5wc5kGzeAcDe1kfRFrLQhMGU6bJeyK/PWAQFVHB+9/TktSitY0RIKNHxmFskFYCOxGdXF7EMSlFsD5SAMtMZUlQIFpZZNQZ4ktrlBYopb9cjq9d+b9OGKfmRMptMcIRfqXxEoIbG6Hkw0TbGka/cLV+oAvSWmafoMlyGJwvbpGosZov1YnhYa8+TLL5ovkhCgO0jh8mE2sOZvUv5VsetQPD+nkcyibciKnWso5fZBYZtqwxQDjiGwGUFm670E2rIBSMmBhLr9ykrY/bCT6k5tXlO8jGaxvvM8SzXUMtWrUEwgJ3xpiAzioIulUJpaIQdXE45PV8iawNBmSR5q/G9UyK",
            "kDRUo/hIz0yxO+JkGCiAZRV0WlwgXBFDcoJ6Y/BHDtmhYu0MZpDCTgZz9E/NGvhGDZ9YTG4vddESBfjsvIGRMeWqLQ5+1CKCwy0qYKkMfOVRAp4acYR3nwdwG7aTrh1Tzgr+tsCfUYbsbtoL05KeRFN4sSCY7E7uvEM/sTuqbpxWsottsC51dciD9/h7FnKY8t5fO+wga64Rw3Tn+cM40Gk/rdLB1mjpscy3Jv9/ZWcFPFjK+fJ4Pr7N9FTuON/Fg7rAhHzT+YLz/jFSJOXljR5Sesz3qJe8sil/FgLqKMg7KSc2C1EdXWR3K1KKgidJ9aWOq8zwQZBIzLXhRkuVra0VLG2pZf3/n1m51rEHsJkh1CxAX+kJbJ/464Mi1Jqr/By9z/NbUdfFkiniUk6ljzqKgwjIBBPIZUhgzSUM0rVm1dGikSzFTwuctqa5aG0aPEFgx+JIpmMUpXGamZRSzBsI0jkjOArsaK1JnJzG/7ww9+kR1gY5tHmLQZabI6PXBb2XatjBiZSRF9YIhEjW8GdsK6DqVWBBxJy9RiShjA56g7yICffor2mU7z/Mjyqf7mv4aNn3iH+v/1t/jTaLNnwiDwOvnyRY3Q6m7yncfBX0t6vbvJR3Iga3mSNK+/hwOjwob7Yik+y+/iiuW0o7Hm4dxuUupGNLsjTN/3KOCLzNQ41uJpNnw1eL36CF4QEAVFEGyj34/h89woky6m+7/YVVW8+tDd9BWK2kMaEMp8D39KR7ltk/cwHN0QIcqx2WPxONUooc9b5K/dOBswckBbnOpWsebYpLwbpkKE5uLQNpl0BD0iNflR1pp1VtQri9RKm8Kw3LIYl6hPYlD5Y5J4CzZOyzfHavC/oC4nFYQTiyIitscn5favf5EjENlXAG3Rafg7CXjiYSoyVzGZxtvWl0Y099hWBkkNiXZbBV1J/C0St0oU6Ry5QhGGUPLi//PHLPgyar4igh7+B0ttKTm9gBwtplj99WS1LzOKzM",
            "pbdiuU6wFVKIpjV6gS7v9qSFYe6ZXqJ140zSBQo1thuchWtEPxD2J4BslrpkHM/2JOIjBC/lqjCVBYTnVmDJtatQI8aQ1W3QYfu6jl79Vzw5O4fW+JUSo+qif96JgVRrFvPlrEUB2g28xL/iZ8vNAicIYWmg2m5ynwIz1EK1endzKTHxk6UTI/ruIunLVSjFHSOTBHkB//5nhYuzmU1kVz+HQbW2iO+BRjdbLndXYuRp/1kD92dAth8TTGeXXGNGfFyNtlmtISB7JuTqajMhWURe6punm/Ku0wQTGJ9JsFjh0dR4QgIRYz78hd3+XE43eq6aqRt/Ebz0ilshvawI/rR8Wf3CEJog4GoR1SGQCe/fHmAlMpGHb/HwvZ+nf2NatbNSeAheX31P3j2DU9YePyeVAndjJvNSMVniIrYsVtT859J5c0gMgKUgMUfDd0QgQV+o8PkFe5I9EBxm4T7FSIuNefwQo2xLK314T+/mcz7ZnsS6Qpl3F8de+Doaj9etnicrutGICdtEqqyaWrfpD7Fx7dM/eCoWjWVYllWzEeABeahB1g0Z94Oqu2KRSVsNl1tTTHr47Fht5Df3+1dn+PPRIMSHKoRfAPKdrbeVbWe5tLjjoqt3ckOyQCiS//+BhV8asw+p2H2BahuljxG/1qDKt5NmxCQtiVTQkMMyqzDvnrvtqXpRj0OiBioLL0iNkBN6f7Nudp0UPVzu9cmAHqe+vEsxNz302VUcJFO+PxjS0wiQjuc9aJKIE0bR30V43K0EYk3ZI/9T0snxknG6YAmJbslq5jGzK++CC8MjQWlp8QmBIoSGu1uX9Aqu/WdWstADhXpXxeqrHIfnGE6+KcLzPM3m933hR5w9JQaRiymGZdqOGSbsmuLpzX+2peZXrFZ4sMHisHD/yEUsTUcl6tK6nZlJy8wjFzLiMuAJ0pbgOrNYgLW2Cfy5b2qff+3uCiO1aWtvUCZDUP3dy+RjitgO4KlWe+AuA48tM0Xj",
            "ksH61ToWAtM6gB+qd18CzsjAFSC6Uk0F0wKQQe5MZxL8JmLgOBHX8viAJVrnl9CtaWaOLElTn4Fe3BCRFKXi+IBzE4pLKuW1788XR3+DFaU4+LWYIr/IEzyTJlbwywlzGRDH2JOWKj8FGgRalCELVJG1/Js07BdXpSD8zKyR8Sae0Dwrlqg0X6W9nS211Y1Hkc2VtivncAt6d18DzhJQDX8Ve8jeyxSrn/rQePqlQ55/TN7Pe0BEDRmkR+6fw0m+PfbtR4paDLkKWEBA6TTC7q4uMx5WN1xWlr80caz4GpY8D4+CG6NUKlXPh1XwtKOZfBam1lExBbWQr27UibYHUwbUkMDsTMQZLagWGNJPuVSpaZY23y6mxZqwakh2Tr5r7CxjUTBAo+e7m1Rkrvnra/eW+HXocxQDIquk0/7xbf/G4qpUk9UhYLBIa7iRc7lEA/EqmXSYHGdsdkskHRBITFp5D2IgHpSZ7/7+up73UqUv3V2eIqGz5sKc330QJ2mCwvmJpei9lWjaQxMJcS0ERPeOTR8pAOCtvgrwrSKdCJof+MsCQVBnuIWlfxYO1PYmom4JvRLKGzyiPPLfAOGpTUq7nTc7qPibz3rNj01obFMRlSnTtiQFpi59u9zrJrYRGQMO1QPEHFz3gug4hdEjSXXz7+QWrOHosa0AxoRHb5J61JmQvdwmuysreQQ2djY7yIOLdzB/vQKE69V7DljWUD4ndxjkxCthI+8bACC52UZSoYFuMV5aNGjlolfTNEK8BDFdSsALQyplF1QOvYs99wzNdXy31ffdvxznWr5ZLCT9rA8ImxBaLo4El9RG2smBwtLCueJB7edS4dllRTePvVFqDbZxFW1iPJjVNGlW9VliH+Pgez5RnOOy1OfoVFYcDiNaADCho1oT9uXyxmTyvawNbJkTzOaTjJanOfQ5hoobgBBF67LB6d2c9ayqDf0FY2LYVGrx1iYDxxKu/Yhe9bqTHhTwIO7F0arSrcuU",
            "h5Jr1mlDTIfjsaJyQ2h5KNZ7Sa/qghtXHfwPEy5oT3yBF02B+WlTolnxvFHK88HvAr5dS88iiKgV0lCuhTlO2X3Kc4xeeAIBwtVBpzmBoV0Kzpd+UFGqkF9JMxltS7EePY+AeCvnDdJQ76NtK3R/u/pQHeCAB3F2pvLO9fjXPrG0dDGf9QTYWn6yWsY/G8YnemR1nyXEUjcNZoG3Tnf40Og9T8YlnOUEwLgO3NAV/w47KFGVxEC/7vuCDnTEx4gLki/i0x4RGvkUdbu4ypzcUp7sUKcFGaaRhsQkVGrMkIYv86DpvG13WhUNJw033p4GgYmcwZby4qXKux//Y8Nb+m79W52je7ZmqNj4fdQtuOcUhjBzfIiuVfJwSfWvCNi0fFz+7q1trxq8N/X0s+T2Q783xWuYrp1Nnrf2r1JcmCSa8x7GQbH5p86EySNpLWIBP+B0T5dWGWisVKc+kJzVKEklcmdSrGtqFZUDSkUfVnRwCgWbFjeyhvG7VBJGKonNFa2GDvKKX1phrI3wSWmIclp1VcxXapc9jQNwdPcnSJRgbANDmakrbnbdvBAfqDNPvAqEmW6VSLOMaoxkl7m7/ShkI66qZ8mYe9ZyPvpHax/LYR6CatKxyYeJwepNhPbOE7gAksglNklM0Gr9xr9J/bTkNjoaemOpEwy/EWWW40tK1e40odvZkzeAiNvRFUYXRbJ7xgaQzI/cewFq3E7lJzbpSISup67rrQzjJL3cNnL5UL6AUnYVsLqSBJxJMmkHi/R7X85KaqdQrA3e9cCicF4AaOyDXvakvIUE8gGJRAp0MXXFkyqyWqpurIBGyGBIo2P+9nxMIZHdT8h1Tb7gdaN4txFpGYQDoKpIwdYlKaJRcsVjZAA+9H1aoLlHzV5gNnhrwWJ/b3lkFcw7brdLLFQ+B1MR3w1VpU0kyF/m6TixVvPmqLPQUsa9PxSmKK3mAiauxTexqRQTsi7flp/D7PtP6h0Iv6LU+OeNQvCD",
            "WFgkK55M9pRX8wUHri5Ua/obCDBBFeb4RoUCrZ1Ww5YPHK4LO/uGdK8GzENysckXEPX6OF54fYmT5Ani6hZjcuMnQgzfxwYee5tyEBn3qaplUoErjPBt9+pw1dZ21wsXt9mKUT3HIUlnKRp1OZ1RSQlAr5d+C9p/BWEEfHuzVp43Ei+KuHy3VY94jkvvcuWetl+jWGUR8OnOgrmohsa+y6gaKItqmiLGwyzOuFOEmF55hZ2twsksslnt7Z+FcZ0qp1FvcHuiu71NAC1rraNqzzJbcQI2CB8gPAabXqSIWIuKeILKq+RtUJ1z/8N083CMNpPFwOSejQnam+sKikibOiVLCeMcDbDafKZ9kDEoIp1LDFl6SNHEMEA5WkBaPmF2/aJPUcjRZV+1arc02Pnof5sTgnnKv58HEVJ+PYw7nCyCZUwY69BCE92RkTBYko4uNQ6gZevv4ib6MHk5Aw5RZwEPPLbRWuZpjBxKYBro9ZEG19Njet20J7Veo7gp7tqsE+gdwBRAhphtOv5B5tySIJlku44VRCfymATLpnFfGd1T/KyDjYqDirtMcw8fWUzYHg3NluXcL4J3SFcdPBpgB8eDXK6nlgcDn9nFXGGpnjI61hfWLTd1yiz8LsOzpGll2QhqtwfXbX8NEdoKYnvWUHpmyJgzRQIuFxzjK4eSRi6FeGjm6M/mEZANPDMCj25FqpI4F9EAekcVGs/TTu5Ow75NlVsgnHpDcFnsfsmmMK1M4gaNXvyJtMtmwGPZMdYaoRznuIKaHeMkVMvDCeWGToO4mVKny6ryy1TAfQdjdIupeaZybtFlcdbg3I5caO36QZdx4S/La7e8ocIvbfyxvtaUADqgtpzqvJVApWduxC41/L8p+zd49EHYrcAdFu3Cu0IcU2LE4Uqkpq6pS6ylW+Jo6qw9QNf+yE0m/wYBLw2UFGTrruLnAwWYZTztoDgKw2vBTWy29EgWZ7UGc+Pf1xK7s+/J4rb+vNW46Axl",
            "zCvz+5o2mMvYG2LLM7SwTYL4cw7D8BiCqf1BDUANmULpZBw7xnHb1DRNi7Q+SrHffaseTeBMgl8Mv8bLjhlswE6DxROd3ov1UG4MSRQ+SaRzurYEyLllM5zcK1ipAAkM04H7YqDksQQle70nSCaUQrVD5d295E75z1fvDu72BhX6QqxyCYsVfIvDPLnPhbmr6M8SngftbM5GkpEZK/jlbFh8jU7G0DbrkpyOOaByvPaLNXNqCoOQn2x4R6PT6zUPeVshyRwhpte8KCHb1gcZ8S+Z98CvCfu9y9apSDELpbUUq9TqJB9PEXlpjKTW5zF5e90YqUEPKbe3LPJzUyxChcDOf12AJhXnwMNiJIz1LgXnuuJ9oXb6aBQJk2R9fgoFF3ur8rqmeFAhP0oEBaGl8/ZowNy8GqHvqipTFUH0JqdgrYWiLbxa7qfR8U7r8T4R8hE/nmzGVe0/xyOL3NXIBeLvLuz/lj74D7KrG/CFL9xnjyZCSmf17pftdp1jKio6RWrnUpyzvfUXrBJN7Pis/PIFOyF2bfEOMnGmbNrLKuW34uDmdVqgsGEjiQV1jqnp3q9pKTcTjCEJAkmyFK2GXarraY5Ej1O6BeWZhmm2+iIhYXeXSf7M2HJlgvdu38FbHk+G3/NHsKpkh++HnejAzkLPZcC/IpbxeIW+uL1sNer1Z7IaJugbvAbOJKra4zJ6Zp0q0xcW2bLFsoyZeHk7sOlZakAhlvJidErUTE6hKfc4fCh9nUFRvQAyv0C+gtKNeW8zO0TLpKb6i2xxIaaZB9bX+JcA9JX0zW6jw1JtfKJkIxyorhidIwc+ZgAVH1tWUbXdXGczO4Q2ge0aR4AsuCNKJliQHHTqesEkZYarJKs13v7tZDot5lG3fyR38w7O/he5JPYaxOMgAO9yFzW5HzAhka+a7rXuhQ44vvAc4osxPkHxzBaT6ixnvZElgAvuFh3istXL55KFdSRZTQ3Zcj7XtqW0OpCBjZ/JQKpg",
            "uFNHldO4r4e+x9kL1vC+cEvGFbWIhPfyPmLpxD/wl2rWQHoEWhDNUBDKiWo2zyqnmOz7KMxj7ugtoh8NYRbKKYRN3FNtUnZG6VXifaAdXEajUcIywBFKmTPcPXIsv9XBpuQZoduezw/ZEldQWsC3qnNn8UuF2AYrqmnjhlt/vtbZitljCU8Im+5C+27FgENO1PaEjixNdFfThSKtwsmhgw/BCJ506w7Cw9lh+7IWv9Zx7T0IWhgFQHkDXtfLW601WdfHOEq2/3AP53W1v5xvhjGOFMsYAEAm4vq2tNmfXvhkDvW8RNdJ/pmkLVzUboLSTN/2DkRzhUwQGoWc7J1bkm/7oBZj3P8w6OLfErR881F+SDIH+gX09p1Mlv5wPsbL+tXTu8xjvT1ywg5ajYjza0Soae2e1wF9ReKpj0Bh/VupZtDOIAple8LQK+spgHEc5yJDF8eLo/cV57S5c1lhmbaKeXpyXMjZfXrapPY6F5vOwfq13c/a2UOuNhSPp85kupDlLbtXMK3ru0Vs/o7aW8mBNLJCD6YGYjDp4kjf/2ATKBt/1GtYvqCLEv3sZjSGZ8pW2cAC8fR3oh61YZXbpE/rDMlTwEL5UTr3462dNln3KymzNaow8hbaN/zUBb8AlB28DYQMKSR3UN6z5OqmFwOy/VitYPTWpQLSO79IqjqE0pQOR16z4IQndXfSwZQgXzHOoi++l3dd9yiCORy62W6MF0sAX6JCJWXRM+4/Op7OUzpJ0LKA2dxfUGFVG3/PBGwJAmxfbV3nwMlMeINGiOhqahdMO2J1T79mNTMjuAPyiyNWJ3VFZRn7pCGNPHZsmda/FEmCKMZZ6yvkLIzTUGAUgCwG4uYYlY0GFVH6Fsc+2q8yF8GZm8qkMF4dmNtlm1rpu6pDEULGHgwdswWLMYYuS43/vShKt8aTTBIMU7fHeUrFYIft38YjqlrXqmzmkwmsOJ610eqR/2WgzJn4A72Qxi8/Ukae+RyLAstX",
            "k2l7EZHxB0SLygF/8iG09kfH5COnR2WaT95Q49l4Ewgz/7LsFYMi67X0gAApSHn6+1XGSk/mt5E1tDPLkiIzDDtwjIaXfvipTfD5YeM/uZUGNiGL/73YETOfMPMtnRNSNhuONC1CsXLuQ3gC2d+vR4bS7O+Zwjmhv8oEBu1AsbbR6aBSv+uLZbMOFi4yJ1Y/LZE8fHgB1LrRNdJzv9kFFH2DRTVMrDdVB7l9JulIiO3hhat2YhiUsF4ag5iqqFD/It+dfFlxLnPSFsrl9Irqg+G13WCPjGM/WwvAWb0l8RcCzhk35tcJa9DJlW59sn2rkvxqy4jBUDTWY/YNBN8i+7arcjc7eMv9fjqy5fT6a7pBQaj12dEbyTSr5uZQpDtJpad/qnR73gT75solugYhynHjGsrvPAg9sXJGUKdJr7y+CjWR7JhHnm4xXxEQJTNvCyXXk/xqe4R8OkDFtPfKkWoVeF/3YhT/YvcoBizi4dQLa0e6b3I495BSeYBBc9ECli3oQUyb3Y4yMH7MsFzq8X2ZxHIn64Qkm6yva4rWz8eadkDzMQxm/yqxn8A0rlvH+VyAZAv6ZPN0xZh3JQdpQzX6ATjcaWkY5UcXouPm+jzjIrgL25/5q+7KjTsAzrR+ObZ7OxS4eKZiQ3skCvn52zEX0aSFx3TEQze4pYRTUrWxotaa2GY+shCeOIlWgPGNUO7AiTQEmCqjvX9kGhrZNyC64QiE58Rvo7L6GrsBg14vie+7MbAojrsQIvkQO+k5it9rd5B8+FNAhFCgq+yb9tGz2B8EB6BqVrLZmaarhQQJ+Cv7sP7Y4PKsMaqAMJZgy1xcRUxJ1UESiuVDqxecvd/18qJsNzvwGgS/ZbSGQNKtBICCkd6DwF/hntHeVyDZe7iYWzHBREgWbfM4KxGkLhyUiDYXi03BO+vVsdU/4gDf4MgsoojEwiU4OPGDmcSI1zUEJzf70PgjWjBsuF2QCCNQ47/1f3xqMYakwUfh",
            "W4TWghYYgKCro6FSJtordFAAcuvfUAuH7rKZUXyuW6DtYJwwSgAqhTLVB8ztAH/uZibRkH3ZBzckig0nAgU60BoArQOQP8FJLXWy4tsJ//Vy1AzTcb3kdsD57BaNu190ruBuTxesUVrSoCnoA5HtMkjLKd4DTJ5lZJppUuLFy7Al+OSyTiMSpTl8/VBr0yCk2oz4IbhXgIcVZd3dL4DE1MjmEiPGlaKJE8AxXfpxxSMJvbOUVieDsd1NvZUnCVojQeLPWYe7bsONQIQMQLW16XHHci1r5YdDneDK7R4kmF0xMVJmHPIPJW4jw0UzXND0vBDlObCgHGe1/E6QaUDjjrlFiBoAWHAB2V0sZmHqMyumoixmCjUyw0S1KsMkEg6OK+8a+rrp5AHsuVQK7roAaJgNho9waK09JIg9YrbkXLO1NmoXV0gEUPCnOf8kekEBfvr+HAdN3yjsa/CDkPs2ehsxr5741jGnhxHG+6PvW9oFt6/ZuJrM26zbFT6JvX99kwfeL/vjIuz8T3XZj1zTqZI6hQhFUGzPa2JjeLGv/8C4OY9kFUxGDCjX/xXv4F9hBZDVFs6maViaVOUwb1fc0rRbCaxfqMAnBp7T82v17t0Vtt91XyDb4JS+crSEMhhb0wsCPhHCiI2OSvnbc6LQ5eOFk1SOBX0udREFjqUKfAF/8sPMmJChbjy1b4tIvVOFTWvnlhW1kD/ia0GPcnpj9MSJGBXNkP8rfbC7smu5kBHFFtCg0uJiIM+AVZiH3Uic5TvQUZCC15jzJLDSWelaKhW0v2aAtEvnWGQjsw4MzP5yqnIYHhFyQS0Xks+XDBXst0Nq2eDVSvgE/DWUwpI7/b31TAUHj+omerV3T2QxF8ktw/7eRq/foFB5CvJtinlDSSBlMEJM/LtZ0RSsk1KcZAgvI0tmerRdWAXeT87uMVN2Jjm7orf18JR8GXZZFCQngUkrwALo5/3OanOuLfeQyXLihuPIHV/twR2oyyFZ",
            "Fygmu62+LC3/N7GZI/RM0V/QVMz1kXBUebHoKn4hK/U23m35jB70aTFadfwoYQ8mfRFI0jMNuq2c83RqHDePZ4iPy7hYzK8P5XvMqAr5khFidea4HJPycdZIrVg3t+0aU9JFB7IADGBs3fPubHW7QY/sEqKYtSdhCZ0cwx/lCJPRm5Hc5hA5z/6JIgXMjEOWgcmbBHOCgJDkL/SFEVj+mlt+buSJo5uwpmkxQS8VKW8tOOBJ86okTC1lrCE9D7BH6F8CMtckXtVDerNUm2Kp+zhqDZN7yJBJeEzAhqEweW253SFkgL4qG9Zno+AAdfOFBN7cQEH5n40Mx07w9H/BNAGdIsHEVo9AWQDVokMZUcQgdBeZLpkmzTQclDyYaWUSd8HIUVUkGJ8Wi1FVkK+H3XaaNo8KpIzzIzOKq/PMfjIxuiRiN54wZxjncRUEGPTxAuJz/MbKFHmvLlLXRVCB0/bUYsA+gTWK1OFNGp1gJz1SStdrfeAzVPm3wmOAVoMpcofkiDQV0jsDYc5SxoFVoXAdBSlBwxo9ViZ4miUqmRy/ZtyFM2Uwhk1Q5sC3IjRuKAdmMI4NYnmWNa6j9dmGl1MGl6bc3woMyMyP/27aMvmBJhA4FZI2cNgn7tzCwN/Vg9dDULpDVBETxRtErbZR2Dn8mnbBV/S5QxXHSkV79VjMPJnmijOAYcNZTjD/Ai+NAnNyTk5FbgbTULYtYCGaH+Tkb19nutB0xKpAeXl+hE6sZdIkZvQkf47tFt+N0xVUnq334gGI9POYYx8J148CbVr0lvl2ThVqpotTcmYiK2F3QSWO1GKXyTFP4ewk20f1IRklJZgOVGAVXHCi433gP02nl3Y3/qYTrVQkoNG4XvmuEiiyvlAXxadLbfH4z+IWTgASlD70Eh9TAek0QgrPJwOaUovAV9xmge2CbZO3wqQ00Zk7NuC/6a9F4R0FmRbtWIYeK3vWNKeoCGvjjuz7EwCkfLLZHnxyNqFHRUyN",
            "MFv38E7jzp29dWtiz9nHsWxl2RBQGqGG+k/37HQM5MFbpwhjvQNPYMD3LsYPPx56zmqJdwtN4QYpjRU8y7601u7ptAMI7Bm5RtmoHyWE4WlWsDXL6oGKsYymqbmc+CRMKIAAJpH8F4rR8UYnpDCLPf5QhbWhuPLezAv2vfX+SGLXpclr9eZDoJFe+d+pJKYQ44D1YbXwaxWnicfXgrwtmqKvdjmx0XP7biTzWNwNuCcnnCZ1ScKlSGeVbdVHKcE5/3fOF9a6PwUco8qMyY//Z+2j44Olgo+meIbBV0Ucs487/PUtajRtAozUjcZtgNl0fcYI3WvP6Cb9MDGr5ZLJk1YWUurSdPPwVM2kpu7e/QTPrp+ySyrXSXR+BbpRImGrTLneZZxUfsLjn/PAHyqX10/WGE2ZpyHM482CpQgQrRxyGZ+NdbHYJ0Ye8/e/BBz8tnrPQEThPuWdEs9BYRpQ9miJL387oc9rdqBqAf2Nt2S7Rl3M4Q2XpRzp4Z4zSpO1jGQLgTC9HG3S9l8SHbgA/swcbHk1Q9KdMUH5Gx5QbyR6M9paWLU6uMiq1Rx18zrly6GJ5+sqQucNsmE4Ww27HjYLWp7GhM4pVvKHwCyEcZqY8F6myALAX5RF52inABG12FWmKqRBr/JtO4C0UU45Ln04WWezvuukragG706GWUURFpkSGhWpXikf9bF/2qa0SVAl/q/ZGRe2APkXBKZC5JGNsGrEJ3dJPC9p8t7YYb8sPcWb3g/2+K4IB9I8FRM5MhPaMZG2M+1aRHZr0vZu765zasokxVSDOTmn628pFH1dtlBdmJsBPoK0TeZK65MPAXxPDP/m9G+Ta8Rz85PE3xyuLwn/NaPP4jKO9jEHmtajYG4Weo9pLmPVn8zQhdO5jh+/LbS0gYNWn3ZkHSIgGUe3d0RSUlh1OlPLEsqMXmjISlSYSSDJ32iHm9XcoX8pBjoXPnsaA582l2VbBS5LUS8jb+RKVoGbuBMcQUh3",
            "Wf1CPHpYHhkKOwg9PYc4po8gaD7bXunkPIDekw2+V7SCBiUSDk5k4d4i1t5JaIWc0y5A6oyf8MHHCeMFRkEaf528QhHOOgngx0ep7Am9QeLemFCrd5UhViSsRxPBpn2zDEy1oO220h9g0cEBW/1Uu+cd2ZXrH0r/lbxewBYvMwlnolKeC8gyq/TIfUVVpqTgRnV+PnmVNDNpxzrqaGSusf+74m8ZJNLdcb2O2fbhN+rDuapuHgQG4xQpFjHL+5PHIbILSo+eNJbEueKuMcq20XSW/HQDlYdWLqNEM7mdZXZi/hcKVNxUxmK6vNwwRddopIQU0Bn/CiancDXRN8VUV2eWHj0JJBd+xkD6qqoKqkjJEp77qvEB+5hYcS2XUHqH/cyjWtJtw4eWXIMMo9Z7yJA8ziZMmLocVgRFKB7MhvDFMo3Pv4Dg16otltQsiVwldwnpOMTtRPjOgKNGvCr/jzAPRln0V713DGZqysaX8XVyKI8U5jzZg15Z6XEicuo9Y3OosC8XuRQ75B08E8EWaEHjQn3nHyZoRboLSzSdA1dxtgF4zkbIxQFZJgPYCHerQbOaaTk1yibncPOsDp04mYSHNCIhsMcHZ5hU3aGT36KP7AXCErn0kAiMsUlGb2zsf3xFynTYtBcCjOwqyExBdCx+R49NEqv7KTYjlNZXLfgaMaEdsMNIFCjnXRE7umNW7OcIzXegt+4wP1d4bdBjqoa1+40yqgnEzZ0Ba8y38X+GbTgz0zY1n0XApiIiBFCUVeR3xBShmeLNX4uaLEb/v6A3rjSxNxv/z1zFgWjk4RLs3bnwrc+iDuM+ME4MPhxOxj2B3Q4CsThOZgGw2yBE91HpnSi3tGJByGR+Qlgj8KhR6tt/hy8Y4mF9iG2O+CpEQHJtBoGpPbCvdQxDlAp1y3Uo4v9pVlOciPoI6LhhPjzljPIborQueBfVIwRpK126UPX42GnrrgjS5H3II6Is+sVcWPiteCeuw1xC/CnF",
            "DM9evEQIru6YiFhh8Cm7wcyle8uU5KLNXhrzcMk9i/3ohmFI0WZyrEAjK3sgFxHFV/7O/3upFX93VOcIrizwQIerlFBdcd8+rZtKx0jAc+JK42991eEfZxJxvqd0CO/2OoXXMUIzr8bTym1F0is1mcyGFfQmaOz3unVs/xT31xgf8qlY/4YHYq6eZsp2naB9eX+gh3w2MeLJoqGeikLIJRrbu+nhGqwAwGNPumOfcpA6vqdahHRmvoL11Vgrh/ZEhcF9yKUOjve8zJ9eZMD9jfICxhvjN54JdpavPl+qByqkn8/iYJTjOcQycf5AU/2nmle6O6Ei4tWqqoVA7gZAJD18pe8JpsFhxYOVmlZf+TcIUlzO4VXThZF6zTUNeOqcPIXflYxryyMe4KrvlMonRgbPHLQNps6FQpxQirVX859u9qzn2YFeF9NVBltD9p22SPX+L4annSF62PEce9etWVZpHuxU3T8eurugut0eAXWt+gtndopuA+wLCTGzu/OXlUCGocwK356CC6CApu8szCx7l89ZVghlV13oKWLTxF+j2Tt5nphRpHRpZoxRho8/kf9vkst27XIKIbx2fderzsGdPWGXS9prY7FcEDYlSUQyF3oxbcJNaxwnNsb53fKtO/NIjOkI9XrPz8RafpU+IVyrBGNn84JyajTZtwdmko9cbsP/LDJEW5sU0RhiqbN8kbxGEMqmI9ftzZOkkRTyJJvDwq7JiYedw3g61I0v43hWvNouRVylnMlXsZWPExUR12tjxEt9ddc7eCaktgM02bNbgC9gT/pkeTp1DDf8JzJlS1PEgsgCWuegY+9srRlVOuxkjk6yxjYCRSEMyUUbwKb48kMomtRVmdkcCbO9sdc51iF7/FZGK7rKsogxyIk8DnrxS45fkVBjmAps3kU+TxP4q+EtwxhoUG9m+tWAoT9qd8QoZu6Tl7k5MCwyIj2zFRugjHbje0X+8eDs5egKiIVs+T+sk2+/iCFfhFkY",
            "HV4gUveYAOOlEJGyu//RtWEIsNZd0Oen13XoCC3JeZxzCOODJfHWVJATS08cfW1MjBC6JJBaZPk8Llj8FPUGXVlHiZQFkP/ttoFQ1iB9Me8c8I8Ds5OmMiMWFKLsO9R7xdspJzazeaOY7Uhx5EAxjCLOGlZD56y3ftzoHkfFDzIkdaAadUhKQNPMhDt5Lf3XU4+FSDDTCwkxvrCgF7riDWHqMA/IlChrwt6ndEeRJgNTUon4O3r347PUTaqacAZ6t1vhtrarkr5HR1Fxo+kY19gdO/LxGp/uxEb3FLL1p/kQJw+4uzJX9vDE929aJhx0M4Fk4RGtTc2BwTfEKFmbRCpos4YTlp0UqIZ1QD2ab2V+ekbwKBsxlcPOnMsFbpGLUELF6MYEbk0fRskEkIearB+X0S6sTdugqbppJ+N9j5Eph8WYXOA+nrWp9gZ6IDdOF+7qdfj3k9/99SBd0Oa63rw1pAdE9L5JYGscDOqkurzY1/TDtKFtB+vG+T6rysjb2yjtGFqXmPUw1gnqIZUKXl3tQe4AOW6zi9XRUvfKicvA3+u/tX6DhHskOgo6ULe0FoxHatxfuI71Fq6N54jpd1vloTSXLZzweC7eo0Spe5l/5jDudNFOxIe+Wq5fA7VwQl7QMGQ0G1SgXjojxRrONL84/6rH387UU6zKqHpjW18aU43buK+p4+f5xPUFMesthsm5fa3gRN4pVkrKSXKHalSIZt6nLyOI3EkgDoCHPbvtSXkr9Hj8a8XXrCLpVQIs3Ji4SKeS65eXfm+HrBseSEZ+50wr7geG1Q+5bbqcCgINbawjAGWcZt2/Z8V/HLS+I8jLa5PIaR0yW/AwAOtRjsR8/BybmBYFbeBErsWLfAXU+hGpgXRpoGMsvbg7ySQsVhoqbUdnfdYigUmLd9ZKUx6yr4+oekQzUxq3Mrl3+QXfC+aIgvpuS1tWT/toyy/EaA4TgEA+Kud8Lwq4ycbVYaolCfHl55e/VnpXPtF5",
            "5FCMVN44HurlUq5mbOEOmdgTJfY7cCMg0/K1aVBtKOyr3vVp3Bkd9KgDj+ihVELciAjJeWWdJxggB5807rt/l7ow5rrik9l5191Ysa3uuUS/lTO1qf3b8KeTiIBc6XdJSzN9mmzlcWdHS95Hqwztpn0L9UuU89AcSW9EjvZuWnxVkZWY+hq1QGc0x/Ob2iNfRbpHuNQaerbDNssbAtPP3LZsDNpCVIx4IM9GKWc51uBhUFqftaxo/lvar9kk+X43ppNQ5a+YuipcgzMk6sO//LC2nUaEiAmwRwYRhJD03kw6yf1wPfsNJoGEDavOhorYU/VG84xyv3lum4/Ix4TKencH0fw8ZRmGCXZWZ+usfHi5vK26heYk5HsBKVHp/WoZi17rjceom5aErDg3zGaSvAbNWEjVrAK8bBzOZcxg56q2zIjOEcZgq3y6m+1MH+3aLJqnCT7U147hlxusfFmX+6IDu2ftVrl1TffBhHWKufz62tjn39MW///3zb0XdAAP7b1Lj0uUad5TPkxXtfBCAGAXcdVW2HNhI50DQRdDrP+12uY1Zx9nPVgpWTFeEYEErWePqhgSkzfoN9wpZmnIckQP1ePpYIm3awkaw3FMWKH2giLaOoue9G/q+nFb5Mws9xwW28PMZQmgalesWm3ab0JRTow1XGCm72r6OzW6aezeYDlrqxxwtvkyuodFLVPg4SOYEQPOIzSMw37xMe4dAG5ZM4Ra3yp3iK/hTI26Hi98nKPebxs0uHyQzEkNmNiyB6A+4FAIlSQi679QTYOb2Ofb9qayVrAYSB25F+5oodPwKb49Lo/km5FSD0kuEkpk2J9TVck6ndC/WW5fZ9AkvjXIVP5Y+IVETdtkR9scqy55aBVgrMnRwULy2CAqqsVd4wr//AuTELATJcpkboTh8Tet339MLEhY5dkdMj7M7zQRrrtZlyJm2i7AEv1exy5Aqj5CUsBn0oEVCLm2TXgRTtLF2A+tXkg4us3evCEZ",
            "NGzurt2SPWcBKgMPOslJByDnD+PPgRgNAgz+HDwiVlkZGNreVSgxe4EBUcrmllu80dJ2I8EcqLpJ4F1K2QzLNygMPHg0Tn/MfjoakF9dBfcRAsbYOsyYbr6G4JfDHZkFLGUWJmg8aFXED8XJ3ycEbk8fWbFDF6tuT8uNui3FtQcK8Q2vdnzvrosabIndzI9TkV3vrKutUuxGvVf1vUlNAgMMOIRRpH3wtaGfwZkYZOHTFWVC95yhYA0MLwuvHe9BpbPFdAn2qhW5mgpPNc7LUGUrDHTNuGV61pFdE4wa+WE90h6iZZkfF11IDSYr2hkKTG329mnvv8OonpXDfrv5VBzRDLHWxiDfOhnCGOu5GV/bfH0Xt7hVi6TU+lZZ4hXJcjwsBTsxy/+/W/Oewj6Iyd7Ile2uZIDEwDezQcb9w8doZnigL8vHaNLGqKqJ8U1JpzMif31xwdvs9CTZ2KRmMzOC5nb2UfDPJdX7lCuG3nrC0k1K4Qo82+pzsXERtQ0mg5VShGEE55C9KM4Kk42ejgUE9z7Sds+tEYKvh4GXKeNjCX3vA4HN2XaP3JxMmp2tGuTlLKav/Zz7jA9xT0UlmKpUviVAIt1W6pLqlCrk97M4BP4kDjBoJzsBzoVAS/YjTolXjPnaALznDtnR3QWf5Itww6JJpcTij6cfk7GyS2kFegLT7ic7ZCvLKkndC5V125RZq0DrgnbirrobE6xgzbUe7x16abbkPyYnyEuBVEavL3oMHC6UhWpg1v+CxSvFbmaf/lnOBJ7zMNkU3dtjAt4IXPrMbf3yRr7ETesPJb2Iw4NN8Vj0bw17Dyr/8Cx175cZawXs6a6+FGWwKgR4UepBG/UB4LISeHQlEtMsMxCPMK5tquHDrweVn1F4D/q41sMLTeVXzhkATg4ehaq7FkYIFxCXOYgbJfv8yr7r+xdXlsDZ3O9PwuH68AA3FMvRfQ0SRj3+df3PoBdSbmb507gJLeQRcAC1ytgQD7nM",
            "/UTe0IC8aFxIzo2ctM2tkV1LbETwgHamfUw/pYdgmdl77SZg57Sho4q+SBzO0+Tl9VK4URn5occCRngwSJt5hiGN9kKg28AEP8NAv9iU5mb/yrwoKzsWlyzg2g+7YAQz4psH0kpvSF35Py8u9pggZtib43gC86kL8e/D84TF/e+k4+5d9KiXdN91lLIZSsVoEZBjHWnXwFx2BRSoC/HbvqQ+kZPCwNMqaYxN2/clvG1aWHgxe2mq01DbHX/39e2oi3tYqHsV+zu+BvUkW+wV59wGJzLhVzg9XM5jVSaXJReeZKa+0WizpunPWeMtJFQVxbap2Uyz+eZh4AP584VmQhfTiYR4sX428j8Vg5ylycDXXYRX3GMCSVvlwccMMxbzP9nbloxCbk2fbIDaHO4sJakJlZbx9B/Tmtpr+LGc7xKRX4aF7VFXgPyHhMChEsYhiPppAXDfL314igMYkn7sCgjZqCy2iHPeJ63xXIF4QI14SWUhQSfcGgSI+LWlanqpNZ9lwjgs6xrd0+15fmqHy4hVve3isG8MjKbT+YTD8eYaUVLQB/f9IyA7KepJldep3T2wJH6mbcO6Ya8fH4ILNKhVKcdYHqmXmgQDaoLNFwCBqelhNaKWfXfIwKgoVTxdMfJQu06Iyve3wxZQ2EyhWUNJl0/qz9kI5gdO7Ajf5WxL10xbHsLKrPqieMqZ5YY1RFeZn1ppKHBY6kWh5WhJGhvE7ILAFeETN+t12ytuPh6UQ5MZZ8GHb9sZB3/Bb8yj5HXdl3QZdJL8HJZJKvB+c5qfyY+k/ChwicnPM0U7+dkiJVFnm0NkThOUqvlPm8JSGK+RaWMkoZlY3dw0EyP74wW8mxQ6uAR3wqTAHQhCQ2p7LLKw/+UtvypZQkjzC3xPdRpoAdvejA3xojHdPUdGn1klsN7dkhr6ZDq6mggJ2SoDrDvCYMI4woungkHhfQLa5JO1KtrRLbIf0pYNqNBH2CgrC60TPAUmYCGhOS31",
            "o+yRqm1ep6RHhdDJ6fwGi5ZXHtYGeJD4vp5BNat0U0C1sV7Q8U6MKmeRV1SWO1mPU+GWgaHEkzPcJDuI+RLuzgBJ9hgy8UxU1jFpKaWl4ti29HmzbGlJPRTSfjcR6g+rDEoFpTuvuvbTiq2otRrnHDbKmDggMMyQ6PPa4hvb0gdhKUjBcm3ZlqfjzMnRpB0O5FCBNAwfLUpzCtg3H9bbNbOAQytHK4rWkyy51Ro0bupIiPiBNMXVGlX22oq88TL3tFuJJHZ/Q5b3Vx46xMAwAgfVzi04m4x2OMn2FHSPNdvTzCI/3apjLIesnrtX7lxVAmF99897c/pJCqmUIm7jfNl9Pc0RPRkHv8pOD4IUvc51lc/UqrJlDtuRNB0AbmK1rsmnZGa+JChFINeifZyVZdSC5fFxtmniLEI4aFd3wJSoy7tlzyFDn6U6NEsI1VwyLaNEv7ObHBUPPdZt0gpHhzrBdDXJz/lcOEQMmPyz7O5pIxsu5nX7Ccil1OFGmrBSPCuj+TLHsjFoYaVJjv/DFfcuwL+dEnuWOejNZNCPJq1oYB7w6IuLud1XA1SjSDZy14SoAJ0GHHr1cXV24sbXqYkKKDs1H6nje6YQRWBkFbCpgtkGYlLHTqyhkTqwDT1iEPxpu/qi9qQoOjARTFRdaifdHIceIfFKxHBS4PnSpGpPIKU6qmd6c90pFmGVR+G4P+RhTbyDj4yOFSpOQjX+xU18+V/CLCd4C80kXkpMwHPpW8g84dBC3YNkS96VNZn3K9HL/vcMP9aLASUEICnLX0IpL/AHe3ZzMXM/5tPL6Z+zIcX2x2/jaQsY/MAdj58Uajo2xoDSchGjwi4rvhuySEL7wD/2hvVOU5ZaSTifqHvSOJBhscqTTgXB6M0sL+kPUHiToocn14um4G26gqhWYELe+3IhE2/cPb1rRtGfJJjMQTiH1BONCm6w0VnB130B8BYZm71cCHd/TAjxmtaZ8fw3Bb8rZtnX4i7ZKHSu",
            "lxAuQTBqm4xp7W9JLOtvamWO2hzrvkFPOG3xTCNezJgx8eQPGPIUVpXirlkC5xqacYvaPqdMo1qyqmE5KAah9/ggiiZYGwTJGBKBqd2qQoNUKENqf6xYI/riJ2eQ/vIOgaswysLHhh+bXGKd6ETPtGfL5EYVlvJMnQ2zBgDCoSBjYel25yRk12TR+X9VuDKaBeKA3OUkJCVqPDLFqrIc5UdSxD92RWFlFnu1BBmf8OG9Fq0Z39ttqitS0CDxECWIJRb4gb0NF1PUDDTEgmNELJ1kI/aKKby8l0cTE673FNu5CIi1C0ufE9e048fVaBlrU4+4VMvfEWyTJxuF86DB5F5eJWr5uc0loN+gWj5daRmf0A2j6BOEGiYC4VUIh0y16BxZsGax5lxSTS5QgVernRWg7GycqqAE40Uo6QndkL/xRgomtgpW+TCIB5TiTdA3AgUnksNpafia1yYRiNazo/oiCn05OPRVR92GU3nqrciFv0tOVhZZ8aX3oDJgfjl3tiEQZsLbgJeXxTqRKjpXD7WtuhBpDKUFbUxh4p1cNPEQfm8bnH2MH++M3quUK6fJDjV2Q65/WNuG63Oslntdu6o6jrv/vHmp9q5QUuKonwW/pcK9m5/sBg44HOOZaKkx3Y/H016F37JjyhcZHIuO0r+EpYdr0v+XOGmKDl6gymg2VgmgD1XhO5F+YklNuOIZVSC+h4RASv3F09CFSCbTYM9DJ9BjoYTXaT7CiF0UQa/9CY39c1gvllMJthRPguepiqoX1mSBx3ZzmQXlkxWcu/IcW6eBNje+ZyY9kHtABBirWNAp+dgsKi/ivAhRJ9q4VafQY9WLgg/INSDyIXvSiQ1uUNMKJBo9wfRNB0FaP+KoZtMc9veDwyaDLYZ3pUgRxKa28vg4NOu/bWh8Rr+VBQ/xu5+bBTqlilQG9Lbm6rfU73tJ1eGlblv7zPDzfBAej7qkC0obNmHLhoRoyBwOD8KsGTzAwX0kqdleew+8",
            "/4OW7idWu3xn+1nMXyvxUptGQ+6Ny/qjac/k7zcNBJ4SOsKdC88P5w7Nxn6A3Ly1qZlL6zHJ+BRxC8zuOwHgAqTIWCf9cBTR0xrVGnHYOim6nNMO81dxu1FkKpAgJH2AAD/fyIO5a7YYA7sGnUzpdaM0JJalyUD+/SWm5lIGUtZt3jYK5goCuJcRSZLx2X9pXy5Wo19rIlmDK4Tl4DC1R0uVMU1uNcDO4T36TaHlcJeLQR2DEO5BXfisHGvSqIReKQq/FyootC1OO6kqrkg2xGNaCFFuj4c0fd/BQTJeg5HQO959KGoZt4lWQsDRytw6Epi5Qg3JwnzobEYYtkG9XR9A94ZaFlsCo5/3F70tx/6tqWj+nLDcr9C3++v6F+oWea39qNgXV4bwStQjK/KRNVTJHoW2Ue4EAhMkQlR19Y3MFzkqQwhzobu4crtdB0OxOwzkkLpo37kG00Fz17n/vV1FkHlcao9zblBXx11AZUZVlrWkPWrDZHHmx7mVVX6+VdfV7RrRB6PQLaw/AVCYqcW3daQHGGq3ntqoEY9GbTVLmhQQkP+IlEkfmrd1NbFLGkNFQ7mfsM0yveVBKGbErk7EbXinkoo6VVlEL8W7CaThEFSTuyMROPtAO9uF+iC1DVb9+aRqpzrI9RT/1jt+Xk3nweUuzI4pu0ZPr3mwa1J7SyAbxvVFsesYG6zAbZ2m8kQ9m8rSzQ5LxxXipPcFwsKQcN2x10+Ih/DLj27cc8dU2L5NdVuAtw47K/G+bQJFR0IK0rYZ7V6yrvZB2j/vqyFQDMr6wFPU6bkEAkSoGdylaF7Rjq+WfAufqje7KZOxko3hJGdjBTahjFpYMhcVWRhvcdWojiuonRc/j7rIehMGks/c/5UOfD45dsBdUrtEEw+49A44o2Z/WcmaV/9OTdB6DwgOl2QL+sFUm1mfj7yA6aH+8YOgSqY5z8WxLtyrG2TeZaXM4dMIVlwowTmd3vnXZwUvHiho+AF81YEW",
            "mdytVY4vFbo1q2rfkHRLoB71dOfFzmFROZIInY4X6pnL4CbNICC8zWym6r2hJbaimze0yJzbj4X2PPK1p+xsjcUVdpsIvCJIE3IHnn6+RxRok9INanyUjkDKuj7llcD9CkEGFX+SmJSVCGQDYFWJ5nuY9nn84lfHZTj8SsLq4by1xZCFqPtdqLVXTGGZkmLGKiHnziNUx5N1OM3vyU43BqzzEnKc4TG8FAe6xFaIbmVKYHSjR7ufc09kTk81ziMg+YifUF6Lf+eCrYsnYEmPGWJeQtqArvvop+tf71ChVYOdVQiqKD1nFELRxy28ja5LdaC1oR4wC2GWdr+mD/4Tv0l9TyKpBQfymp7qstvcV7xYHXVVyciGM0So9p2jQ8TJlcSQ5X5d1mmaonCjgPnyEBbG8SRqWJsLLBXjCEdmZ8dwNq3M9uNHzu71PW6ZOLc/Fv/tcw663/E/UpTt5ZHTuHH2LjHp+luHIp0kC2nhG6eGzokSjwNCEv4btW03YZLX+fCdnlrO1crAC79U+snq45uKfAs9cm3GhxE30aomSsayNJSmgoWfsGn61BQO20dI5R9vBeDyzbjmWOS86yp0EhXvk1UC6DAPJY7PblWij+Xp1NKgcUVDAbMbqn/TVsNlmNjI1rkWUKmPqJpwWu3dlxw7vXIiEbqY5qmyMVVKpk7Qe8egnInuaH2Yb++P7b/tVMNsWiZsZBUkvZPL/BIEGmhab36hPOsVq/9DAN85aPu1m/Wsmqa+TPn7OinX80uFF3BV6f2AUHMuG1+tAvQmurzyKrAGFue0wV4mzDkaGV4EnuuMAd+xCEk+poE0K7bQ4ouqzWZ+1ZlfQxbFIie4OdqF1Mzk9Wbq0YRpSWLC/4M4Vq372/p1zryRu0PfDZuvaYV048xcALao6BvFWSeSCuCbw6NaWiPDnPLNch9Y5uQc8r/swHFSfuz/X3nlYtWVS9U+gLmD264I6lb/mf1uvYYks4/re6lLf2PMiGek",
            "ocuBSZW2AhLLzF4XS0M90+V8xTj4pUDG0SejHQEtB4rJU+fGB8DXcPfG541gnZfk/QYIUWZh4khFp2W/mYDIMCD6YQ0rRmO2+l/4NhVZXqufz66POT2m+uVboHusbrx3tioULRwg2LOGRWj6pERG7gDY41tpe6MvDZznH8xucA9/ufrFRe6YCmJ3ULDsEnEAsE4u79TkhOB4Me/bPGEctSw6d5sBHLf+xKHi4TdN7DJSA1K2jdwY70YUmZvINFE/785JQM+eRpyn6rmkQzxlXWpdpY/XPfyCdmfDfXiHcf3L1TaKhQuRCAFJC7EGlit+f6xX+cAldoPlHOC8agCJhchAEXT1fk+Vhkt3TWMjitFHNCwwLFuUZ5S1wTgEa963PXu3MX4X8kxZwBru4znTT+ZqGxi1ECGfADevFFF6eIQXmOYGiYrkdzipqJV1qta/GOz7iOF1ZrUV4FU0jrbQrdjxJWQIs/Fj2DHptwEQ3BLsmuG2eJ6pMR9AXvS2X92xJvJIb+5M/BfL4oixuVEkezbhSUsiavIjORC9sMkpXYyeSXROhhZBnQRmKLZfyNbmFo9i6xvtrk0Ex05d6+nbKxu0IdI3tuiLhj7aSYeMnhDNz4bUvmbX1YqzzZ+1yFnAY4dQxKHJWnMMsBcmoSUBOAm6AQr6M2UiAD2OmGi5K2LMvpjs5bkzMUJHbAqFIAHC1zcjY6LLRhzsmdIGhF83TM6vjP1NsvvuKPqhAK9gFb2VF+PV3QBANsdAk+Rz6FnrTYThBMzWMU94FMwogLPaj5MZkEBjubi2uy0JfP8+GglZdvxgjyN4OBDJvS/Rtl22BjU0zb7j8EsQRSwG3bEIs7xnyolTZHeAJjhAA+Ueu4RHuLtKyCF9LQuH4ixJU4UTGRgCaOK+Up3r3tnhaPKGV2XW/HQQJChUlwrZhaTdx9rZse0BC2XJWP1aeykrG/tE9+UUHON0UWm17X5HOp3AmJ8zZbgf0BaJa0bR2qvX",
            "TbvHPrRCyABfRW3J74mKAqkW9yN3X2kNDShKyHyJAvvmnxgZmU0R/4MgRvfHIrIXwDlhXyoC/bBff9T8EEaybFTeCyrpGCGut58IiMc2fHGRPt+hcIA2uIhcAAo96PtLtEVuUTXyw5aURIpwfHsjEsauRl+nqZYDIjrgFkfdxjDFuwoAV5t6FYPVPpOkTELLPd8TMakv1k8qAUQkWBDOmzCMTaQVRpX90i9yLZMH3gAqMHhXMASAD9NOCfFZPa4Lr0HzrttRxTYBCDQ1qcYSTiGqx6QJgEaxmrP15Zeij6jpmOi59Q2DdA4crxRQ69MZKQIdIvEwdW3qaVGcZZ4cgYycJDv3Ac5wp9Ktk/ckGmaWBmWJ0hiYScWE19cl/clrimoiPqAvp/PF6HhEfJviQTkYADz+6C1ksCycXUEjcRqqIEW3/iISBty94hoJmUHMWym5V8Qtz82PbcI3sCrlBfLfnehdqQlPuhoKNj8aSkl9ret2YCnKJWjt1nGOXF3jdg2j56v5d+tXTwoTN9b1Z47e8YXyekd2prLLnr4rp7rpFZBmf661btdIwi5KRnAbubpXfphf/ZlzQVSaRlBsUG8cJjT6RSswZswU9JVE2DpPzjs29Np0v8Bi/AOXVWrdUFElOI2M3rVEMEa5VBDQ7hFDPwh6Z8eNwEk9JaOZBxi0ETJA+KEr5V3Ptjd9cv9aKrRwV3v5h7UJ82lWnU4G4iaNJaMfrGdo+pKVaF9i3zTKdr4TKMj4hBHnTKZONwIVORzdcSVD/uPyFVtRP8uKUD9pP03nddi/cNOHTQcW5e7mQuUyPKJ7doNsKNWvmhoAs33GbBBTNpJpIJHzJV2hQlO0oewMkX9NzqNH4FI+OxIzWTAZeUcIgLotSV7wsoMhLbRSCHiFfh3znYuL1P1s5AuHTDs8rX8V4gZUA6yBTG54c1kKIWDwLBmwk0SqDHsPy5n4/pagyM2T+9mKQkzsLMMfagOvGOgyZrJzHoac",
            "Rx1xwISP/01Di+7cL23ZV7aum1At57PxS67e6Yq81x2M5UyFwnEcmE8wYH0hgnwdiQL80FrsTXWyCdK/JYatEb8u4w2AmgftPEM7qWqOt2tKz/+iS/VNQJ1YPijfqo6c29T/j7PT1Bj6IBOPIVDOsAQ8ywtYKnxElRVXoaHJuoBmDwPemI+vtQAoVUuuvLSZ8fneqoa8pY9htB0b15nY/RjYVILrOys0e80ifdhEqAtvB40kwMJ1AaGe7GDO8InaSUwFfKKDbS8EXba4nmMiWtTDSeKEuBt9xX/jGlLlCqt16FQiMQkr+2IWoK7lwDGafLAj7USFpegaBeUCZVXL+HxmkRGzyg2Pd0RHr0t5979Dm+pwo4Rh77q5KPoyka/2Dya66exOBL1SVrzW8/IQk68BOCXdjmK6cJZ8dA48tCh4d9PFT19u8yRe35hnp/2d9VothdA+qsh0W6NBj62oEouy/E3rQzqim7ircp7BP4ZqyqmV2h/K+yhr9+W7cOCRSGX96tOYGn8/3ZyRsFpleZem2ZEvlPF2MZRqrpdGtM68nz5YedOZqyocrKq4jILhyLXFLyaEDFX7CC9OREzrtc1SElN32oS4FtMy5Yp+GOH2hK7upQxNeOJAk1d44hq3ZPo2rvHoRgjTk9+C5HWxEpelQg5neAGXjn6Jmh/SeE5uw3PLz1ppnK+RvZGzxUYZHtnFplWAeZwHOh8jQyBQ+b5e5d/+/P4C7oji3FJvB4E79ioDy+5LN5/iBTCsXVtZ8/Z58FCrdaOx+LJ96h0UhXwK42ZHf/FAz7hszUtI9MK+QffWskmenZrlC7tTBBmVcJBMdgq1LHlHt1sKzROc+CYWRQgy6jtddedaqY8kWBBHdO2mBlkCkIlkjFAlTH7ScsP+styEUnewDN8TvTAk2cxrwAFIBkEicsv9FbIa8rKVfAzFIa6qfEOkBQec/6uuDRYkBkqfumXOBawA21rzL7KHQWvbpOV3hkURM//I",
            "naiwYG8tlEzWGlE083qZWSqYDVAsIvBP8F39s/lSc/d6kgsD3DS3qIB2QCR5nlPYk1A1ZgSwMnv6efzOnBDSYxK8lk9sSu9puXNjmrDGYJh8KsNsVHFxbsb0BUqk0DPbvidUQuwCkI5Ip+ngErV9zurNbhAEDntYLu/nSE7708Bq5pecPcWgAtUi0r+eR15gH43bIWgLtxhiyxooiUjNMTLOiHauSv0OQ5ENOkOWBPgXlRo2a451weEFKZQnFiF/UAQh7wNaNc8mUmD8KNl8GMlRr7WvMNd1WlBTDKCqipqNEhpdTtaz6UDGr4UZIMid2pi9YqMiJzf498bCYRdpYCKXSe/0vGBv43NtDSXrTeqea0JGg20j5f8R7+7Q1FtPlNbUYgsedUI0XgRwFsgg6Ol/4dJjUW5zN4Hi1mJN0tSRIJh33zvpUbmrgIcFucyxGjmgPxGo9MeHIASEuFdWaSwTueq/QUJNG/yBQ5YIzBevWNYCogaNaHBqNqR+Vhbl/qr4s93c1pZjkTTONGjUz5hahxbtRmPoekpqoqhBREwlF5reoRZrEwAsZYx9I8KeCh8d/Bs4tIhvsbHfTf1JtFdetPbqQisz+kSfBnZTvvLpvEcbMoLIyIKEb/wERt9N/pqX12UddWMzM9aywvGa7Yk29YmWOSdzmTwhxwQZ+cf7CY6jrMsVEic7K7jxAuUxl5HTpvZ+FZGRSxLlvpAAsx31zTaLuKbksgSAfaAS2YnuoCFx1KOG4kw2PrUqS58N8TcBzQg9WnWqxvUcT+TSwrlQHFpP1xH5mq1lbrk3xHNRIsp4nqwqszx9gNmmLlOh+iXJWKWjLZarmEvlsywg1npLhn7fkkU71UVaa1CMf0V3F8qCdhMLxK6cgYTba25hJRHI9lyAaRz/Sovds7rE0CTnGUCMtq6eqc6cDH9iFesPpMf1fZU/m7JQtz0uj4rppc87RflOrER5n7RnuhbTTnHTZxnBOpE+Hd0jNSMk",
            "1tZXpk/f4NaZ6edf75pmdzDaJDjpqXIMmpraNoctfWmg2Ki9vylM8VxaysJ714VNPOES9BA5A3oogHuEToQSfr0H3dDSCOacFMoStsU7Nx/Vz5i82tEt3X+zjyHNBYG/7hekZg7pcHG2vSvPlGgJT2GYb1TjUb9RUAFm7eedvYArgP7LLh+4NtX2vlk5UUzhR2fOABNKE4GyF6ZEumAXjEEOMhx49/QoXzKZRg1r6LjNR5d4fkmnN1S4+oBUFekodkeGbNwG6/cI5ax5EwcKWsCBLfMj09MOfdsJ4jvYrxrEMVwOWynxB/E6nfBq3uLYj47WVG8tZKdPKP7DIL7fFkGbfd8v7H0CyDa3r1ZDnfaPv+mErXTrB3TPC8WA8z5DU35lBhLw9ARc/vdCkPTHwqdHeN4Lz6ChWAPlTMkofodhOXJ8xEkipPMkVEqRGxLkfAWr5+dKt8U5YrMNoIxLVWPE8mYPLYub0oaZE1hZ0wqNwP/0Tnn+vlMqryqr4VYqGiKRixCZH1jNPxbPkaSWon3sBaamkF300whLLUepvjQyDxlK5Aj0vvQdc+CTnPblmHxZpvm9Sgk5V+ZTW4zdVcjWz6Y6kSO9gVCrIlWo4ui2ON5YXntnbCnfgZ93Qxs3cWuc4ItcA7e9bMMJ9NBO44FPP41O6Vrs+ZPQW1k0qtEG8gq47G7GlfC+B2ekzFRcLIBW81CMe1hXwjJGtHNg3UcvX7AGi+Qrbo8oSEX7nyXS9vnkox+ZnjWdHVvFCRhoSp09FMX5dxdy7eze9BRJ54xo7gLD5mqSaxPEji4ZgLVX9hcoyK+RB8qxTj1P7+RzhFjv1pXqiPHlL+a1W2zjWgvY973/ADFyNfqlUWMIHGSCySSateG0mx6PZWJrMTbUC3MKffAzpTXTTFZZMHsaphgRzTyHXY4WdnMQ63B1BsbOOpazdye5cxLCOAAIkM6hP4x0zbMpcOigst3Vtj4FuHUCy5oSn0ZS78BzPI7E",
            "LVFaMsRDrq1hsSVlonNZFYwKhB+IevLl89l0GJ4/0530eyP2PNe1QfCVrMZBrEALos/IVFeZYZfaSKV5DdFU9f7PQVYAHatM403rdvQYZL4Puc4EKbX/wd+lfcf33ORyBYlLexCV7E6JY1nd90ewrOgozVhnpeXJzCOXMa2+6498xrBasQW1+wvuEMucZ5GQpfMj0zXPTG2yRV2z7Mj7jelIsy0uR5OVVZyrTt9sicaxoD0Bjw+KsngXRI3Wcm3OvjzFRzxTtzOw7GnEB7YhgN6cV6aur4SHueGjcRPLiF1wWRsEklU2Gz9z0TgD5w8plH+mk//1kTUsB+ViMx//dDz0R4K3cdVNDEOTgZf4wZK3dCtktYpegWbBs0X6YbcYKYeTffLA50yaIXA339d1TPZkflYkCSbT3bZHJxn8bhcjzYuzuYmVTHZV8S8fIL6YXKjvePAGY7k92Atjc+Z79DBjgE66FuxshIZnybsCw1+FKRzilbc4qdfEf04=",
            },
            {
            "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",
            },
            {
            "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",
            },
            {
            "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",
            },
            {
            "YsWZw6L4C1bhHvEF4kCjKHHIfj63Eq4nQ+VAgpUzxfTNwwRurj4TkNtXH9xDS1v1N9Vu/ZmxNFTa8W7PZQA5997mJ8t04SIKd1FasAS+EEpWbqDfhfhJfQj9H2dZ1ZisH4E67Pq4X/QA0Zouzb6xdApZu8KMXV47EKitDYNbw0fEGjUpAFYu1i+dMG+zty5ow50LBMIo3hDGsKwN7HRiqOpkRLg4slAnxO+pmjoIau/N4jwQx+9M2narHs1qxyGRFUDWi19Iue5k7gfZs1ytA23vgN+55z2XYtXxuj7RFp4S34eZUnplh3LyZ5SQWEAeEEIaRNxOhceWwd0zTNShdGvA0JbQidVfXrnBRLtcMvgHBpmFgnbCLcTcPAgjc7By5D0kBjYKPytyy93W7KMIiwtATeMdiRmQ6DTkulOxO+cs9TF9whhj7kkT/lbwzHmUtOdOFoXXYepxdamK6xOf1xwKrAdyPM8pHB00wCfyuhp9Tg==",
            },
    };
    // @EMBED-END

    private static java.util.HashMap<String, String> embedMap;

    /** Returns the decrypted text of an embedded asset, or null when unknown. */
    public static String getAsset(final String name) {
        if (name == null) return null;
        try {
            ensureEmbedMap();
            return embedMap.get(name);
        } catch (Throwable t) {
            return null;
        }
    }

    /** Returns the decrypted bytes of an embedded asset, or null when unknown. */
    public static byte[] getAssetBytes(final String name) {
        final String s = getAsset(name);
        if (s == null) return null;
        return s.getBytes(StandardCharsets.UTF_8);
    }

    private static void ensureEmbedMap() {
        if (embedMap != null) return;
        synchronized (LOCK_OBJ) {
            if (embedMap != null) return;
            final java.util.HashMap<String, String> m = new java.util.HashMap<String, String>();
            if (E_NAMES != null && E_BLOB_CHUNKS != null) {
                for (int i = 0; i < E_NAMES.length && i < E_BLOB_CHUNKS.length; i++) {
                    try {
                        final StringBuilder sb = new StringBuilder();
                        for (final String chunk : E_BLOB_CHUNKS[i]) {
                            sb.append(chunk);
                        }
                        final byte[] enc = Base64.decode(sb.toString(), Base64.DEFAULT);
                        for (int j = 0; j < enc.length; j++) {
                            enc[j] = (byte) (enc[j] ^ EK[j % EK.length]);
                        }
                        final java.io.ByteArrayInputStream bis = new java.io.ByteArrayInputStream(enc);
                        final java.util.zip.GZIPInputStream gz = new java.util.zip.GZIPInputStream(bis);
                        final ByteArrayOutputStream bos = new ByteArrayOutputStream(8192);
                        final byte[] buf = new byte[8192];
                        int n;
                        while ((n = gz.read(buf)) > 0) bos.write(buf, 0, n);
                        try { gz.close(); } catch (Throwable ignored) {}
                        try { bis.close(); } catch (Throwable ignored) {}
                        m.put(E_NAMES[i], new String(bos.toByteArray(), StandardCharsets.UTF_8));
                        Arrays.fill(enc, (byte) 0);   // clear temp buffers
                        Arrays.fill(buf, (byte) 0);
                        bos.reset();
                    } catch (Throwable ignored) {}
                }
            }
            embedMap = m;
        }
    }
}
