/**
 * Hgd Google Sheet + Apps Script License API
 *
 * Sheet tab name: Sheet1
 * Row 1 columns:
 * A: DeviceID | B: Status | C: Expiry | D: Note
 *
 * Example row:
 * ABCD-1234-EFGH-5678-IJKL | ACTIVE | 2027-12-31 | User name
 *
 * Deploy as Web app, Execute as: Me, Who has access: Anyone.
 * Copy the deployed /exec URL into RemoteLicenseConfig.kt.
 */

const SHEET_ID = "PASTE_YOUR_GOOGLE_SHEET_ID_HERE";
const SHEET_NAME = "Sheet1";

function doGet(e) {
  const deviceId = String((e && e.parameter && e.parameter.deviceId) || "").trim();
  if (!deviceId) return json({ success: false, message: "missing_device_id" });

  try {
    const sheet = SpreadsheetApp.openById(SHEET_ID).getSheetByName(SHEET_NAME);
    if (!sheet) return json({ success: false, message: "sheet_not_found" });

    const rows = sheet.getDataRange().getValues();
    const today = new Date();
    today.setHours(0, 0, 0, 0);

    for (let i = 1; i < rows.length; i++) {
      const storedId = String(rows[i][0] || "").trim();
      if (storedId !== deviceId) continue;

      const status = String(rows[i][1] || "").trim().toUpperCase();
      const expiryValue = rows[i][2];
      const expiry = expiryValue instanceof Date
        ? new Date(expiryValue)
        : new Date(String(expiryValue || ""));

      if (status !== "ACTIVE") {
        return json({ success: false, message: "blocked" });
      }
      if (!expiryValue || isNaN(expiry.getTime())) {
        return json({ success: false, message: "invalid_expiry" });
      }
      expiry.setHours(23, 59, 59, 999);
      if (expiry < today) {
        return json({ success: false, message: "expired" });
      }
      return json({ success: true, message: "active" });
    }

    return json({ success: false, message: "not_registered" });
  } catch (err) {
    return json({ success: false, message: "server_error" });
  }
}

function json(data) {
  return ContentService
    .createTextOutput(JSON.stringify(data))
    .setMimeType(ContentService.MimeType.JSON);
}
