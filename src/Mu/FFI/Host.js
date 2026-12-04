import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";

export const argv = () => process.argv.slice(2);

export const readTextFile = (p) => () => {
  try {
    return { ok: true, value: fs.readFileSync(p, "utf8"), error: "" };
  } catch (err) {
    return { ok: false, value: "", error: String(err?.message ?? err) };
  }
};

export const readTextFilesPar = (paths) => () =>
  paths.map((p) => {
    try {
      return { path: p, ok: true, value: fs.readFileSync(p, "utf8"), error: "" };
    } catch (err) {
      return { path: p, ok: false, value: "", error: String(err?.message ?? err) };
    }
  });

export const statFilesPar = (paths) => () =>
  paths.map((p) => {
    try {
      const st = fs.statSync(p, { bigint: true });
      return {
        path: p,
        exists: true,
        mtimeNs: String(st.mtimeNs),
        size: Number(st.size),
      };
    } catch {
      return { path: p, exists: false, mtimeNs: "", size: 0 };
    }
  });

export const writeTextFile = (p) => (content) => () => {
  try {
    fs.mkdirSync(path.dirname(p), { recursive: true });
    fs.writeFileSync(p, content, "utf8");
    return { ok: true, error: "" };
  } catch (err) {
    return { ok: false, error: String(err?.message ?? err) };
  }
};

export const writeOutputsPar = (outputDir) => (quiet) => (items) => () => {
  try {
    for (const it of items) {
      const dir = path.join(outputDir, it.modName);
      fs.mkdirSync(dir, { recursive: true });
      fs.writeFileSync(path.join(dir, "corefn.json"), it.json, "utf8");
      if (!quiet) process.stderr.write(`Compiling ${it.modName}\n`);
    }
    return { ok: true, error: "" };
  } catch (err) {
    return { ok: false, error: String(err?.message ?? err) };
  }
};

export const writeFilesPar = (items) => () => {
  try {
    for (const it of items) {
      fs.mkdirSync(path.dirname(it.path), { recursive: true });
      fs.writeFileSync(it.path, it.content, "utf8");
    }
    return { ok: true, error: "" };
  } catch (err) {
    return { ok: false, error: String(err?.message ?? err) };
  }
};

let packCachePath = "";
let packCacheBuf = null;
let packCacheIndex = null;

function loadPack(packPath) {
  if (packCachePath === packPath && packCacheIndex !== null) return;
  let data;
  try {
    data = fs.readFileSync(packPath);
  } catch {
    packCachePath = packPath;
    packCacheBuf = null;
    packCacheIndex = new Map();
    return;
  }
  const idx = new Map();
  let pos = 0;
  while (pos + 8 <= data.length) {
    const kLen = data.readUInt32BE(pos);
    const vLen = data.readUInt32BE(pos + 4);
    pos += 8;
    if (pos + kLen + vLen > data.length) break;
    const k = data.subarray(pos, pos + kLen).toString("utf8");
    const vStart = pos + kLen;
    const vEnd = vStart + vLen;
    idx.set(k, [vStart, vEnd]);
    pos = vEnd;
  }
  packCachePath = packPath;
  packCacheBuf = data;
  packCacheIndex = idx;
}

export const packExistingKeys = (packPath) => () => {
  loadPack(packPath);
  return Array.from(packCacheIndex.keys());
};

export const readPackEntries = (packPath) => (keys) => () => {
  loadPack(packPath);
  return keys.map((k) => {
    const span = packCacheIndex.get(k);
    if (!span) return { path: k, ok: false, value: "", error: `missing pack entry: ${k}` };
    return { path: k, ok: true, value: packCacheBuf.subarray(span[0], span[1]).toString("utf8"), error: "" };
  });
};

export const writePackEntries = (packPath) => (reset) => (items) => () => {
  packCachePath = "";
  packCacheBuf = null;
  packCacheIndex = null;
  if (items.length === 0 && !reset) return { ok: true, error: "" };
  try {
    fs.mkdirSync(path.dirname(packPath), { recursive: true });
    const chunks = [];
    for (const it of items) {
      const kb = Buffer.from(it.path, "utf8");
      const vb = Buffer.from(it.content, "utf8");
      const hdr = Buffer.allocUnsafe(8);
      hdr.writeUInt32BE(kb.length, 0);
      hdr.writeUInt32BE(vb.length, 4);
      chunks.push(hdr, kb, vb);
    }
    const buf = Buffer.concat(chunks);
    if (reset) fs.writeFileSync(packPath, buf);
    else fs.appendFileSync(packPath, buf);
    return { ok: true, error: "" };
  } catch (err) {
    return { ok: false, error: String(err?.message ?? err) };
  }
};

export const mkdirAll = (p) => () => {
  try {
    fs.mkdirSync(p, { recursive: true });
    return { ok: true, error: "" };
  } catch (err) {
    return { ok: false, error: String(err?.message ?? err) };
  }
};

export const fileExists = (p) => () => fs.existsSync(p);

export const printLine = (s) => () => {
  process.stdout.write(s + "\n");
};

export const printErrLine = (s) => () => {
  process.stderr.write(s + "\n");
};

export const exitCode = (code) => () => {
  process.exit(code);
};

export const parseNumberImpl = (s) => {
  const v = Number(s);
  return Number.isFinite(v) ? { ok: true, value: v } : { ok: false, value: 0 };
};

export const parseHexIntImpl = (s) => {
  const cleaned = s.startsWith("0x") || s.startsWith("0X") ? s.slice(2) : s;
  const v = parseInt(cleaned, 16);
  return Number.isFinite(v) ? { ok: true, value: v | 0 } : { ok: false, value: 0 };
};

export const charFromCode = (code) => String.fromCodePoint(code);

export const escapeJsonString = (s) => JSON.stringify(s);

export const joinStrings = (sep) => (xs) => xs.join(sep);

export const joinInts = (sep) => (xs) => xs.join(sep);

export const newTypeTable = (_cap) => ({
  byJson: new Map(),
  byRef: new Map(),
  entries: [],
});

export const ttLookupPtr = (tb) => (v) => {
  const idx = tb.byRef.get(v);
  return idx === undefined ? -1 : idx;
};

export const ttIntern = (tb) => (v) => (json) => {
  let idx = tb.byJson.get(json);
  if (idx === undefined) {
    idx = tb.entries.length;
    tb.entries.push(json);
    tb.byJson.set(json, idx);
  }
  if (v !== null && (typeof v === "object" || typeof v === "function")) {
    tb.byRef.set(v, idx);
  }
  return idx;
};

export const ttSeq = (tb) => (_idx) => tb;

export const ttEntriesJson = (tb) => "[" + tb.entries.join(",") + "]";

export const mkLineBuf = (s) => s.split("\n");
export const lineBufLen = (b) => b.length;
export const lineBufAt = (idx) => (b) => (idx >= 0 && idx < b.length ? b[idx] : "");

export const escapeLine = (s) =>
  s.replace(/\\/g, "\\\\").replace(/\n/g, "\\n").replace(/\r/g, "\\r").replace(/\t/g, "\\t");

export const unescapeLine = (s) => {
  let out = "";
  for (let i = 0; i < s.length; i++) {
    if (s[i] === "\\" && i + 1 < s.length) {
      i++;
      const c = s[i];
      if (c === "n") out += "\n";
      else if (c === "r") out += "\r";
      else if (c === "t") out += "\t";
      else out += c;
    } else {
      out += s[i];
    }
  }
  return out;
};

export const sha256Hex = (s) => crypto.createHash("sha256").update(s, "utf8").digest("hex");

export const stringToCodePoints = (s) => {
  const out = [];
  for (const ch of s) out.push(ch.codePointAt(0));
  return out;
};

export const codePointAt = (idx) => (cps) => (idx >= 0 && idx < cps.length ? cps[idx] : -1);

export const sliceCodePoints = (start) => (end) => (cps) => {
  const s = Math.max(0, start);
  const e = Math.min(cps.length, end);
  if (s >= e) return "";
  let out = "";
  for (let i = s; i < e; i++) out += String.fromCodePoint(cps[i]);
  return out;
};

export const codePointsToString = (cps) => {
  let out = "";
  for (let i = 0; i < cps.length; i++) out += String.fromCodePoint(cps[i]);
  return out;
};

export const isUnicodeLower = (cp) => /\p{Ll}/u.test(String.fromCodePoint(cp));
export const isUnicodeUpper = (cp) => /\p{Lu}/u.test(String.fromCodePoint(cp));
export const isUnicodeOp = (cp) =>
  cp >= 0x80 && /[\p{S}\p{P}]/u.test(String.fromCodePoint(cp));

export const parMap = (f) => (xs) => xs.map((x) => f(x));

function walkPurs(dir, prefix, out) {
  let entries;
  try {
    entries = fs.readdirSync(dir, { withFileTypes: true });
  } catch {
    return;
  }
  for (const e of entries) {
    const full = path.join(dir, e.name);
    const rel = prefix ? path.join(prefix, e.name) : e.name;
    let isDir = e.isDirectory();
    if (e.isSymbolicLink()) {
      try {
        isDir = fs.statSync(full).isDirectory();
      } catch {
        isDir = false;
      }
    }
    if (isDir) walkPurs(full, rel, out);
    else if (e.name.endsWith(".purs")) out.push(rel);
  }
}

export const expandGlobs = (patterns) => () => {
  const seen = new Set();
  const out = [];
  for (const pat of patterns) {
    const idx = pat.indexOf("**");
    if (idx >= 0) {
      const base = pat.slice(0, idx).replace(/\/+$/, "") || ".";
      const files = [];
      walkPurs(base, base === "." ? "" : base, files);
      files.sort();
      for (const f of files) {
        if (!seen.has(f)) {
          seen.add(f);
          out.push(f);
        }
      }
    } else if (fs.existsSync(pat)) {
      if (!seen.has(pat)) {
        seen.add(pat);
        out.push(pat);
      }
    }
  }
  return out;
};

export const finishProfile = () => {};
