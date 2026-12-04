import crypto from "node:crypto";
import fs from "node:fs";
import path from "node:path";
import process from "node:process";

export const argv = () => process.argv.slice(2);

export const readTextFile = (p) => () => {
  try {
    return { ok: true, value: fs.readFileSync(p, "utf8"), error: "" };
  } catch (err) {
    return { ok: false, value: "", error: String(err && err.message ? err.message : err) };
  }
};

export const readTextFilesPar = (paths) => () =>
  paths.map((p) => {
    try {
      return { path: p, ok: true, value: fs.readFileSync(p, "utf8"), error: "" };
    } catch (err) {
      return { path: p, ok: false, value: "", error: String(err && err.message ? err.message : err) };
    }
  });

export const statFilesPar = (paths) => () =>
  paths.map((p) => {
    try {
      const st = fs.statSync(p, { bigint: true });
      return { path: p, exists: true, mtimeNs: st.mtimeNs.toString(), size: Number(st.size) };
    } catch {
      return { path: p, exists: false, mtimeNs: "", size: 0 };
    }
  });

export const writeFilesPar = (items) => () => {
  try {
    for (const it of items) {
      fs.mkdirSync(path.dirname(it.path), { recursive: true });
      fs.writeFileSync(it.path, it.content, "utf8");
    }
    return { ok: true, error: "" };
  } catch (err) {
    return { ok: false, error: String(err && err.message ? err.message : err) };
  }
};

const loadPackMap = (packPath) => {
  const map = new Map();
  if (!fs.existsSync(packPath)) return map;
  const buf = fs.readFileSync(packPath);
  let pos = 0;
  while (pos + 8 <= buf.length) {
    const kLen = buf.readUInt32BE(pos);
    const vLen = buf.readUInt32BE(pos + 4);
    pos += 8;
    if (pos + kLen + vLen > buf.length) break;
    const k = buf.toString("utf8", pos, pos + kLen);
    const v = buf.toString("utf8", pos + kLen, pos + kLen + vLen);
    map.set(k, v);
    pos += kLen + vLen;
  }
  return map;
};

export const packExistingKeys = (packPath) => () => Array.from(loadPackMap(packPath).keys());

export const readPackEntries = (packPath) => (keys) => () => {
  const m = loadPackMap(packPath);
  return keys.map((k) =>
    m.has(k)
      ? { path: k, ok: true, value: m.get(k), error: "" }
      : { path: k, ok: false, value: "", error: "missing pack entry: " + k }
  );
};

export const writePackEntries = (packPath) => (reset) => (items) => () => {
  try {
    if (items.length === 0 && !reset) return { ok: true, error: "" };
    fs.mkdirSync(path.dirname(packPath), { recursive: true });
    const parts = [];
    for (const it of items) {
      const kb = Buffer.from(it.path, "utf8");
      const vb = Buffer.from(it.content, "utf8");
      const hdr = Buffer.allocUnsafe(8);
      hdr.writeUInt32BE(kb.length, 0);
      hdr.writeUInt32BE(vb.length, 4);
      parts.push(hdr, kb, vb);
    }
    const payload = Buffer.concat(parts);
    if (reset) fs.writeFileSync(packPath, payload);
    else fs.appendFileSync(packPath, payload);
    return { ok: true, error: "" };
  } catch (err) {
    return { ok: false, error: String(err && err.message ? err.message : err) };
  }
};

export const writeTextFile = (p) => (content) => () => {
  try {
    fs.writeFileSync(p, content, "utf8");
    return { ok: true, error: "" };
  } catch (err) {
    return { ok: false, error: String(err && err.message ? err.message : err) };
  }
};

export const writeOutputsPar = (outputDir) => (quiet) => (items) => () => {
  try {
    fs.mkdirSync(outputDir, { recursive: true });
    for (let i = 0; i < items.length; i++) {
      const it = items[i];
      const modDir = outputDir + "/" + it.modName;
      fs.mkdirSync(modDir, { recursive: true });
      const outPath = modDir + "/corefn.json";
      fs.writeFileSync(outPath, it.json, "utf8");
      if (quiet) {
        console.error(`[${i + 1} of ${items.length}] Compiling ${it.modName}`);
      } else {
        console.log(`mu: compiled ${it.modName} -> ${outPath}`);
      }
    }
    return { ok: true, error: "" };
  } catch (err) {
    return { ok: false, error: String(err && err.message ? err.message : err) };
  }
};

export const mkdirAll = (p) => () => {
  try {
    fs.mkdirSync(p, { recursive: true });
    return { ok: true, error: "" };
  } catch (err) {
    return { ok: false, error: String(err && err.message ? err.message : err) };
  }
};

export const fileExists = (p) => () => fs.existsSync(p);

export const printLine = (message) => () => {
  console.log(message);
};

export const printErrLine = (message) => () => {
  console.error(message);
};

export const exitCode = (code) => () => {
  process.exit(code);
};

export const parseNumberImpl = (s) => {
  const v = Number(s);
  if (!Number.isFinite(v)) {
    return { ok: false, value: 0 };
  }
  return { ok: true, value: v };
};

export const parseHexIntImpl = (s) => {
  const v = parseInt(s, 16);
  if (!Number.isSafeInteger(v)) {
    return { ok: false, value: 0 };
  }
  return { ok: true, value: v | 0 };
};

export const charFromCode = (code) => String.fromCodePoint(code);

export const escapeJsonString = (s) => {
  let out = "";
  for (let i = 0; i < s.length; i++) {
    const c = s.charCodeAt(i);
    if (c === 34) out += '\\"';
    else if (c === 92) out += "\\\\";
    else if (c === 10) out += "\\n";
    else if (c === 13) out += "\\r";
    else if (c === 9) out += "\\t";
    else if (c < 32) out += "\\u00" + c.toString(16).padStart(2, "0");
    else out += s[i];
  }
  return out;
};

export const joinStrings = (sep) => (xs) => xs.join(sep);

export const mkLineBuf = (s) => s.split("\n");
export const lineBufLen = (b) => b.length;
export const lineBufAt = (idx) => (b) => (idx >= 0 && idx < b.length ? b[idx] : "");

export const escapeLine = (s) =>
  s.replace(/\\/g, "\\\\").replace(/\n/g, "\\n").replace(/\r/g, "\\r");

export const unescapeLine = (s) => {
  if (!s.includes("\\")) return s;
  let out = "";
  for (let i = 0; i < s.length; i++) {
    if (s[i] === "\\" && i + 1 < s.length) {
      const c = s[++i];
      if (c === "n") out += "\n";
      else if (c === "r") out += "\r";
      else if (c === "\\") out += "\\";
      else out += "\\" + c;
    } else {
      out += s[i];
    }
  }
  return out;
};

export const sha256Hex = (s) => crypto.createHash("sha256").update(s, "utf8").digest("hex");

export const stringToCodePoints = (s) => {
  const out = [];
  for (const ch of s) {
    out.push(ch.codePointAt(0));
  }
  return out;
};

export const codePointAt = (idx) => (cps) => {
  if (idx < 0 || idx >= cps.length) return -1;
  return cps[idx];
};

export const sliceCodePoints = (start) => (end) => (cps) => {
  const s = Math.max(0, start);
  const e = Math.min(cps.length, end);
  if (s >= e) return "";
  let out = "";
  for (let i = s; i < e; i++) {
    out += String.fromCodePoint(cps[i]);
  }
  return out;
};

export const codePointsToString = (cps) => sliceCodePoints(0)(cps.length)(cps);

export const isUnicodeLower = (cp) => {
  const ch = String.fromCodePoint(cp);
  return /^\p{Ll}|\p{Lm}|\p{Lo}$/u.test(ch);
};

export const isUnicodeUpper = (cp) => {
  const ch = String.fromCodePoint(cp);
  return /^\p{Lu}|\p{Lt}$/u.test(ch);
};

export const isUnicodeOp = (cp) => {
  const ch = String.fromCodePoint(cp);
  return /^\p{S}|\p{P}$/u.test(ch);
};

export const parMap = (f) => (xs) => xs.map(f);

export const expandGlobs = (patterns) => () => {
  const seen = new Set();
  const out = [];
  const add = (p) => {
    if (!seen.has(p)) {
      seen.add(p);
      out.push(p);
    }
  };
  const walk = (dir, ext) => {
    let entries = [];
    try { entries = fs.readdirSync(dir, { withFileTypes: true }); } catch { return []; }
    const acc = [];
    for (const e of entries) {
      const full = path.join(dir, e.name);
      if (e.isDirectory()) acc.push(...walk(full, ext));
      else if (!ext || e.name.endsWith(ext)) acc.push(full);
    }
    return acc;
  };
  for (const pat of patterns) {
    if (!pat.includes("*")) {
      add(pat);
    } else {
      const idx = pat.indexOf("**");
      const root = idx >= 0 ? (pat.slice(0, idx).replace(/\/$/, "") || ".") : path.dirname(pat);
      const ext = pat.endsWith(".purs") ? ".purs" : "";
      for (const m of walk(root, ext).sort()) add(m);
    }
  }
  return out;
};

export const finishProfile = () => () => {};

export const joinInts = (sep) => (xs) => xs.join(sep);
export const newTypeTable = () => ({ byJson: new Map(), items: [] });
export const ttLookupPtr = () => () => -1;
export const ttIntern = (tb) => () => (json) => {
  let id = tb.byJson.get(json);
  if (id === undefined) {
    id = tb.items.length;
    tb.byJson.set(json, id);
    tb.items.push(json);
  }
  return id;
};
export const ttSeq = (tb) => () => tb;
export const ttEntriesJson = (tb) => "[" + tb.items.join(",") + "]";
