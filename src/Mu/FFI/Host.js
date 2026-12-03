import fs from "node:fs";
import process from "node:process";

export const argv = () => process.argv.slice(2);

export const readTextFile = (path) => () => {
  try {
    return { ok: true, value: fs.readFileSync(path, "utf8"), error: "" };
  } catch (err) {
    return { ok: false, value: "", error: String(err && err.message ? err.message : err) };
  }
};

export const writeTextFile = (path) => (content) => () => {
  try {
    fs.writeFileSync(path, content, "utf8");
    return { ok: true, error: "" };
  } catch (err) {
    return { ok: false, error: String(err && err.message ? err.message : err) };
  }
};

export const mkdirAll = (path) => () => {
  try {
    fs.mkdirSync(path, { recursive: true });
    return { ok: true, error: "" };
  } catch (err) {
    return { ok: false, error: String(err && err.message ? err.message : err) };
  }
};

export const printLine = (message) => () => {
  console.log(message);
};

export const printErrLine = (message) => () => {
  console.error(message);
};

export const exitCode = (code) => () => {
  process.exit(code);
};
