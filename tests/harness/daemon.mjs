#!/usr/bin/env node
// Released under Apache 2.0 license as described in the file LICENSE.
// Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
// IDEiL harness daemon: runs one app under node-pty and exposes it over a local HTTP API.
//
//   pty output --> @xterm/headless Terminal   (text/attribute oracle: GET /text, /attrs)
//              \-> WebSocket --> page/index.html (xterm.js in headless Chromium: GET /shot)
//
// Usage: node daemon.mjs [--port N] [--port-file PATH] [--no-browser]
// Port: --port, else $IDEIL_HARNESS_PORT, else 0 (random). The bound port is written to
// --port-file (default tests/harness/.port). See README.md for the API. Other environment:
// IDEIL_HARNESS_SHOTS (screenshot directory, default tests/harness/shots),
// IDEIL_HARNESS_NO_BROWSER=1.
// Exit status: 0 after /stop or a SIGTERM / SIGINT.
// Node, not Lean: it drives the TUI from outside the process through node-pty (a pseudo-terminal),
// xterm-headless (the screen oracle) and Playwright (screenshots), all npm packages; the app under
// test is a black box to it.

import http from "node:http";
import fs from "node:fs";
import path from "node:path";
import os from "node:os";
import { execFileSync } from "node:child_process";
import { createRequire } from "node:module";
import { fileURLToPath } from "node:url";
import { keyBytes, normSignal } from "./keys.mjs";

const require = createRequire(import.meta.url);
const pty = require("node-pty");
const { Terminal } = require("@xterm/headless");
const { WebSocketServer } = require("ws");

const HERE = path.dirname(fileURLToPath(import.meta.url));
const ROOT = path.resolve(HERE, "..", "..");
const SHOTS = process.env.IDEIL_HARNESS_SHOTS || path.join(HERE, "shots");

// argVal(flag, dflt): the value after `flag` on the daemon's command line, or dflt.
function argVal(flag, dflt) {
  const i = process.argv.indexOf(flag);
  return i >= 0 && i + 1 < process.argv.length ? process.argv[i + 1] : dflt;
}
const PORT = Number(argVal("--port", process.env.IDEIL_HARNESS_PORT || 0));
const PORT_FILE = argVal("--port-file", path.join(HERE, ".port"));
const NO_BROWSER = process.argv.includes("--no-browser") || process.env.IDEIL_HARNESS_NO_BROWSER === "1";
const HISTORY_CAP = 8 * 1024 * 1024; // chars of output kept for page reconnects

// log(...a): print a line with an ISO timestamp to stdout (the daemon's log).
const log = (...a) => console.log(new Date().toISOString(), ...a);
// sleep(ms): a promise that resolves after ms milliseconds.
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));

// ---------------------------------------------------------------------------
// App state
// ---------------------------------------------------------------------------
const S = {
  proc: null,      // node-pty IPty
  pid: null,
  cmd: null,
  args: [],
  cols: 120,
  rows: 40,
  term: null,      // headless Terminal
  epoch: 0,
  seq: 0,          // chars of output sent to the page in this epoch
  history: [],
  historyLen: 0,
  exited: null,    // {code, signal, at}
  startedAt: null,
  bytesOut: 0,
  lastCpu: null,   // {t, ticks}
};

const sockets = new Set();
// broadcast(msg): send msg as JSON to every connected page (WebSocket) that is open.
function broadcast(msg) {
  const s = JSON.stringify(msg);
  for (const ws of sockets) if (ws.readyState === 1) ws.send(s);
}

// newTerm(cols, rows): a new headless xterm terminal of that size (cells) with no scrollback, the
// oracle behind /text and /attrs.
function newTerm(cols, rows) {
  return new Terminal({ cols, rows, allowProposedApi: true, scrollback: 0 });
}

/** Resolves once the headless terminal has parsed every write issued so far. */
function flush() {
  return new Promise((res) => (S.term ? S.term.write("", res) : res()));
}

// killApp(): stop the app: SIGTERM, then SIGKILL after 1.5 s, and stop waiting after 3 s. Returns a
// promise, already resolved when no app is running.
function killApp() {
  const p = S.proc;
  if (!p || S.exited) return Promise.resolve();
  return new Promise((res) => {
    const done = () => res();
    const t1 = setTimeout(() => { try { process.kill(S.pid, "SIGKILL"); } catch {} }, 1500);
    const t2 = setTimeout(done, 3000);
    p.onExit(() => { clearTimeout(t1); clearTimeout(t2); done(); });
    try { process.kill(S.pid, "SIGTERM"); } catch { done(); }
  });
}

// startApp(opts): kill any running app, then spawn opts.cmd with opts.args under node-pty
// (opts.cols x opts.rows cells, working directory opts.cwd, default the repository root). The
// environment is the daemon's plus TERM and a quiet set that turns user state off, overridden by
// opts.env (null removes a variable). Resets the terminal and the output history and tells the
// pages. Returns {pid, cols, rows}; throws a 400 error without opts.cmd.
async function startApp({ cmd, args = [], cols = 120, rows = 40, env = {}, cwd = ROOT }) {
  if (!cmd) throw new HttpError(400, "start: cmd is required");
  await killApp();
  S.cols = cols; S.rows = rows;
  S.term = newTerm(cols, rows);
  S.epoch += 1; S.seq = 0; S.history = []; S.historyLen = 0;
  S.exited = null; S.bytesOut = 0; S.lastCpu = null;
  S.cmd = cmd; S.args = args;
  broadcast({ type: "reset", epoch: S.epoch, cols, rows });
  // Same defaults as tests/pty/harness_py.py: no user state leaks into or out of a test app
  // (the app persists widths/panes to ~/.config/ideil-cad/config; the recent list, theme, git marks,
  // chrome and the error lens change rows). A caller's --env overrides any of them.
  const quiet = { IDEIL_RECOVERY: "off", IDEIL_RECENT: "off", IDEIL_CONFIG: "off", IDEIL_SESSION: "off", IDEIL_THEME: "off",
    IDEIL_GIT: "off", IDEIL_CHROME: "off", IDEIL_ERROR_LENS: "off", IDEIL_INFOVIEW_AUTO: "off" };
  const fullEnv = { ...process.env, TERM: "xterm-256color", LANG: "C.UTF-8", LC_ALL: "C.UTF-8", ...quiet, ...env };
  for (const k of Object.keys(fullEnv)) if (fullEnv[k] === null) delete fullEnv[k];
  const resolved = cmd.includes("/") ? path.resolve(cwd, cmd) : cmd;
  const p = pty.spawn(resolved, args, { name: "xterm-256color", cols, rows, cwd, env: fullEnv });
  S.proc = p; S.pid = p.pid; S.startedAt = Date.now();
  const epoch = S.epoch;
  p.onData((d) => {
    if (epoch !== S.epoch) return;
    S.bytesOut += d.length;
    S.term.write(d);
    S.history.push(d); S.historyLen += d.length;
    while (S.historyLen > HISTORY_CAP && S.history.length > 1) S.historyLen -= S.history.shift().length;
    S.seq += d.length;
    broadcast({ type: "data", epoch, data: d });
  });
  p.onExit(({ exitCode, signal }) => {
    if (epoch !== S.epoch) return;
    S.exited = { code: exitCode, signal: signal || null, at: Date.now() };
    log("app exited", JSON.stringify(S.exited));
  });
  log("started", resolved, JSON.stringify(args), `${cols}x${rows}`, "pid", p.pid);
  return { pid: p.pid, cols, rows };
}

// requireApp(): throw a 409 error unless an app has been started.
function requireApp() {
  if (!S.term) throw new HttpError(409, "no app started (POST /start first)");
}
// requireAlive(): throw a 409 error unless an app has been started and is still running.
function requireAlive() {
  requireApp();
  if (S.exited) throw new HttpError(409, `app exited: ${JSON.stringify(S.exited)}`);
}

// writeApp(s): write the string s (raw bytes) to the app's input; throws when it is not running.
function writeApp(s) {
  requireAlive();
  S.proc.write(s);
}

// sendNamed(names): send the named keys (Enter, C-s, ...; see keys.mjs) to the app in order; throws
// a 400 error for an unknown name. A lone Esc is written alone and followed by a 300 ms pause so
// the app does not read it as the start of an escape sequence.
async function sendNamed(names) {
  const bad = names.filter((n) => keyBytes(n) === undefined);
  if (bad.length) throw new HttpError(400, `unknown key(s): ${bad.join(", ")}`);
  let buf = "";
  for (let i = 0; i < names.length; i++) {
    const b = keyBytes(names[i]);
    if (b === "\x1b") {
      // A lone Esc must not merge with what follows, or the app reads an escape sequence.
      if (buf) { writeApp(buf); buf = ""; }
      writeApp(b);
      await sleep(300);
    } else buf += b;
  }
  if (buf) writeApp(buf);
}

/** Text with <Name> tokens, like harness_py.App.send_keys. */
async function sendTokens(s) {
  const re = /<([A-Za-z0-9-]+)>/g;
  let pos = 0, m, buf = "";
  while ((m = re.exec(s))) {
    const b = keyBytes(m[1]);
    if (b === undefined || m[1].length === 1) continue;
    buf += s.slice(pos, m.index); pos = re.lastIndex;
    if (b === "\x1b") { if (buf) writeApp(buf); buf = ""; writeApp(b); await sleep(300); }
    else buf += b;
  }
  buf += s.slice(pos);
  if (buf) writeApp(buf);
}

// ---------------------------------------------------------------------------
// Oracle views
// ---------------------------------------------------------------------------
// textView(): the screen as the headless terminal shows it once it has parsed all output so far:
// rows (text clipped to the width, trailing blanks trimmed), cursor {x, y} (cells from 0), cols,
// nrows, the buffer type, the exit status, alive and pid.
async function textView() {
  requireApp();
  await flush();
  const b = S.term.buffer.active;
  const rows = [];
  for (let i = 0; i < S.term.rows; i++) {
    const line = b.getLine(b.viewportY + i);
    // Clip to cols: after a shrink xterm keeps the cells past the right edge in the line.
    rows.push(line ? line.translateToString(true, 0, S.term.cols) : "");
  }
  return {
    rows,
    cursor: { x: b.cursorX, y: b.cursorY },
    cols: S.term.cols,
    nrows: S.term.rows,
    buffer: b.type,
    exited: S.exited,
    alive: !S.exited,
    pid: S.pid,
  };
}

// color(cell, which): the foreground (which = "fg") or background colour of an xterm cell:
// "default", "#rrggbb" for true colour, otherwise the palette index.
function color(cell, which) {
  if (which === "fg") {
    if (cell.isFgDefault()) return "default";
    if (cell.isFgRGB()) return "#" + cell.getFgColor().toString(16).padStart(6, "0");
    return cell.getFgColor();
  }
  if (cell.isBgDefault()) return "default";
  if (cell.isBgRGB()) return "#" + cell.getBgColor().toString(16).padStart(6, "0");
  return cell.getBgColor();
}

// attrsView(from, to): the cells of screen rows from..to (0-based, clipped to the screen) as
// {rows: [{row, cells: [{ch, fg, bg, bold, underline, inverse, italic, dim}]}]}.
async function attrsView(from, to) {
  requireApp();
  await flush();
  const b = S.term.buffer.active;
  from = Math.max(0, from); to = Math.min(S.term.rows - 1, to);
  const out = [];
  for (let r = from; r <= to; r++) {
    const line = b.getLine(b.viewportY + r);
    const cells = [];
    for (let c = 0; line && c < S.term.cols; c++) {
      const cell = line.getCell(c);
      if (!cell) break;
      cells.push({
        ch: cell.getChars() || " ",
        fg: color(cell, "fg"),
        bg: color(cell, "bg"),
        bold: !!cell.isBold(),
        underline: !!cell.isUnderline(),
        inverse: !!cell.isInverse(),
        italic: !!cell.isItalic(),
        dim: !!cell.isDim(),
      });
    }
    out.push({ row: r, cells });
  }
  return { rows: out };
}

// ---------------------------------------------------------------------------
// /proc
// ---------------------------------------------------------------------------
// psField(pid, field): the value of `ps -o <field>=` for the process, trimmed; null when ps fails.
function psField(pid, field) {
  try { return execFileSync("ps", ["-o", `${field}=`, "-p", String(pid)], { encoding: "utf8" }).trim(); }
  catch { return null; }
}
// readStatus(pid): memory, CPU and thread figures of a process: rssKb (resident kB), hwmKb, vmKb,
// threads, cpuSeconds, state, name, and _ticks (CPU time in hundredths of a second, for the caller
// to difference). From /proc on Linux; from ps elsewhere, where hwmKb and threads are null.
function readStatus(pid) {
  if (process.platform !== "linux") {
    // macOS/BSD: no /proc; ps gives rss (kB), cpu time, comm, state.
    const rss = parseInt(psField(pid, "rss") || "0", 10);
    const t = (psField(pid, "time") || "0:00.00").split(":").map(Number);
    const cpuSeconds = t.length === 3 ? t[0] * 3600 + t[1] * 60 + t[2] : t[0] * 60 + t[1];
    return { pid, name: psField(pid, "comm"), state: psField(pid, "stat"), rssKb: rss, hwmKb: null,
      vmKb: parseInt(psField(pid, "vsz") || "0", 10), threads: null, cpuSeconds, _ticks: Math.round(cpuSeconds * 100) };
  }
  const txt = fs.readFileSync(`/proc/${pid}/status`, "utf8");
  const get = (k) => { const m = txt.match(new RegExp(`^${k}:\\s*(.*)$`, "m")); return m ? m[1].trim() : null; };
  const kb = (k) => { const v = get(k); return v ? parseInt(v, 10) : null; };
  const stat = fs.readFileSync(`/proc/${pid}/stat`, "utf8");
  const f = stat.slice(stat.lastIndexOf(")") + 2).split(" ");
  const ticks = parseInt(f[11], 10) + parseInt(f[12], 10); // utime + stime
  return {
    pid, name: get("Name"), state: get("State"),
    rssKb: kb("VmRSS"), hwmKb: kb("VmHWM"), vmKb: kb("VmSize"), threads: kb("Threads"),
    cpuSeconds: ticks / 100,
    _ticks: ticks,
  };
}

// childrenOf(pid): the direct child pids of pid (pgrep -P); [] when there are none.
function childrenOf(pid) {
  try {
    return execFileSync("pgrep", ["-P", String(pid)], { encoding: "utf8" })
      .split("\n").filter(Boolean).map(Number);
  } catch { return []; }
}
// descendants(pid): all descendant pids of pid, breadth first.
function descendants(pid) {
  const out = [];
  const q = [pid];
  while (q.length) {
    const p = q.shift();
    for (const c of childrenOf(p)) { out.push(c); q.push(c); }
  }
  return out;
}
// commOf(pid): the command name of the process (from /proc, else the basename from ps); null when
// unknown.
function commOf(pid) {
  try { return fs.readFileSync(`/proc/${pid}/comm`, "utf8").trim(); }
  catch { const c = psField(pid, "comm"); return c ? c.split("/").pop() : null; }
}

// procView(): the health of the app and its descendants for GET /proc: {alive, the readStatus
// fields, cpuPercentSinceLast (percent since the previous call, null on the first), uptimeMs,
// bytesOut, children}; {alive: false, exited} once it has exited.
function procView() {
  requireApp();
  if (S.exited) return { exited: S.exited, alive: false };
  let st;
  try { st = readStatus(S.pid); } catch (e) { return { alive: false, error: String(e) }; }
  const now = Date.now();
  let cpuPercent = null;
  if (S.lastCpu) {
    const dt = (now - S.lastCpu.t) / 1000;
    if (dt > 0) cpuPercent = Math.round(((st._ticks - S.lastCpu.ticks) / 100 / dt) * 1000) / 10;
  }
  S.lastCpu = { t: now, ticks: st._ticks };
  delete st._ticks;
  const children = descendants(S.pid).map((p) => {
    try { const c = readStatus(p); delete c._ticks; return c; } catch { return { pid: p }; }
  });
  return { alive: true, ...st, cpuPercentSinceLast: cpuPercent, uptimeMs: now - S.startedAt,
           bytesOut: S.bytesOut, children };
}

// signalTarget(name, target): send a signal (SIGINT, or int, ...) to the app (target "app"), to its
// descendants named X ("child:X"; "child:*" for all) or to a pid; returns {signal, pids}. Throws a
// 400 error for a bad signal or target and a 404 when no descendant matches.
function signalTarget(name, target = "app") {
  requireAlive();
  const sig = normSignal(name);
  if (!(sig in os.constants.signals)) {
    throw new HttpError(400, `bad signal ${name}`);
  }
  let pids;
  if (target === "app") pids = [S.pid];
  else if (target.startsWith("child:")) {
    const want = target.slice(6);
    pids = descendants(S.pid).filter((p) => {
      const c = commOf(p);
      return c && (c === want || c === want.slice(0, 15) || (want === "*"));
    });
    if (!pids.length) throw new HttpError(404, `no descendant of pid ${S.pid} named ${want}`);
  } else if (/^\d+$/.test(target)) pids = [Number(target)];
  else throw new HttpError(400, `bad target ${target} (app | child:<name> | <pid>)`);
  for (const p of pids) process.kill(p, sig);
  return { signal: sig, pids };
}

// ---------------------------------------------------------------------------
// Browser (screenshots)
// ---------------------------------------------------------------------------
let browserP = null;
let browserState = { ready: false, error: null };
let selfUrl = null;

// loadPlaywright(): require the playwright module from the normal search path or from the usual
// global node_modules directories (and $NODE_PATH); throws when it is not found.
function loadPlaywright() {
  try { return require("playwright"); } catch {}
  for (const p of [process.env.NODE_PATH, "/opt/node-tools/node_modules", "/opt/homebrew/lib/node_modules", "/usr/local/lib/node_modules_global",
                   "/usr/local/lib/node_modules", "/usr/lib/node_modules"].filter(Boolean)) {
    for (const d of p.split(":")) {
      try { return require(path.join(d, "playwright")); } catch {}
    }
  }
  throw new Error("playwright not found");
}

// ensureBrowser(): the headless Chromium and page used for screenshots, started once (a promise of
// {browser, page}); rejects with a 503 error under --no-browser and with the launch error
// otherwise, after which a later call tries again.
function ensureBrowser() {
  if (NO_BROWSER) return Promise.reject(new HttpError(503, "browser disabled (--no-browser)"));
  if (browserP) return browserP;
  browserP = (async () => {
    if (!process.env.PLAYWRIGHT_BROWSERS_PATH && fs.existsSync("/opt/pw-browsers")) process.env.PLAYWRIGHT_BROWSERS_PATH = "/opt/pw-browsers";
    const { chromium } = loadPlaywright();
    const browser = await chromium.launch({ headless: true });
    const ctx = await browser.newContext({ deviceScaleFactor: 2, viewport: { width: 1280, height: 900 } });
    const page = await ctx.newPage();
    page.on("console", (m) => log("page:", m.text()));
    await page.goto(selfUrl);
    await page.waitForFunction(() => window.__ready === true, null, { timeout: 15000 });
    browserState = { ready: true, error: null };
    log("browser ready");
    return { browser, page };
  })().catch((e) => {
    browserState = { ready: false, error: String(e) };
    log("browser failed:", e);
    browserP = null;
    throw e;
  });
  return browserP;
}

// screenshot(name): wait until the page has drawn all output so far, then save a PNG of the
// terminal rendering (device scale 2) in the shots directory as <name>.png (the name is sanitised).
// Returns {path, width, height} with the size in pixels.
async function screenshot(name) {
  requireApp();
  const { page } = await ensureBrowser();
  const safe = String(name || `shot-${Date.now()}`).replace(/[^A-Za-z0-9._-]/g, "_");
  const epoch = S.epoch, seq = S.seq;
  await page.waitForFunction(([e, n]) => window.__epoch === e && window.__seq >= n,
    [epoch, seq], { timeout: 10000 });
  const box = await page.evaluate(() => window.__box());
  const vp = page.viewportSize();
  if (vp.width < box.width || vp.height < box.height || vp.width > box.width + 200 || vp.height > box.height + 200) {
    await page.setViewportSize({ width: box.width, height: box.height });
  }
  await page.evaluate(() => window.__painted());
  fs.mkdirSync(SHOTS, { recursive: true });
  const file = path.join(SHOTS, safe.endsWith(".png") ? safe : safe + ".png");
  await page.locator("#wrap").screenshot({ path: file });
  return { path: file, width: box.width * 2, height: box.height * 2 };
}

// ---------------------------------------------------------------------------
// HTTP
// ---------------------------------------------------------------------------
class HttpError extends Error {
  constructor(status, msg) { super(msg); this.status = status; }
}

// readBody(req): the request's JSON body as an object ({} when empty); rejects with a 400 error on
// bad JSON.
function readBody(req) {
  return new Promise((res, rej) => {
    let s = "";
    req.setEncoding("utf8");
    req.on("data", (c) => (s += c));
    req.on("end", () => {
      if (!s) return res({});
      try { res(JSON.parse(s)); } catch (e) { rej(new HttpError(400, "bad JSON body: " + e.message)); }
    });
    req.on("error", rej);
  });
}

const STATIC = {
  "/": [path.join(HERE, "page", "index.html"), "text/html; charset=utf-8"],
  "/index.html": [path.join(HERE, "page", "index.html"), "text/html; charset=utf-8"],
  "/vendor/xterm.js": [path.join(HERE, "node_modules", "@xterm", "xterm", "lib", "xterm.js"), "text/javascript"],
  "/vendor/xterm.css": [path.join(HERE, "node_modules", "@xterm", "xterm", "css", "xterm.css"), "text/css"],
};

// waitRegex(regex, timeout, flags): poll the screen every 50 ms until its rows, joined by newlines,
// match the regular expression or timeout ms have passed; returns {ok, ...textView()}.
async function waitRegex(regex, timeout = 10000, flags = "") {
  const re = new RegExp(regex, flags);
  const deadline = Date.now() + timeout;
  for (;;) {
    const t = await textView();
    if (re.test(t.rows.join("\n"))) return { ok: true, ...t };
    if (Date.now() > deadline) return { ok: false, ...t };
    await sleep(50);
  }
}

let shuttingDown = false;
// shutdown(): stop the app and the browser, remove the port file when it is still ours, and exit
// the daemon with status 0; runs once.
async function shutdown() {
  if (shuttingDown) return;
  shuttingDown = true;
  await killApp();
  try {
    if (browserP) { const { browser } = await browserP; await browser.close(); }
  } catch {}
  try { if (fs.readFileSync(PORT_FILE, "utf8").trim() === String(server.address().port)) fs.unlinkSync(PORT_FILE); } catch {}
  log("daemon stopped");
  process.exit(0);
}

// route(req, url): handle one HTTP request: the static page files, GET /health /text /attrs /shot
// /proc and POST /start /keys /type /expect /resize /signal /stop. Returns the reply object
// ({static: [file, type]} for a file); throws HttpError for a bad request.
async function route(req, url) {
  const p = url.pathname;
  const q = url.searchParams;
  const m = req.method;
  if (m === "GET" && STATIC[p]) return { static: STATIC[p] };
  if (m === "GET" && p === "/health") {
    return { ok: true, pid: process.pid, app: S.pid, exited: S.exited, cols: S.cols, rows: S.rows,
             browser: NO_BROWSER ? "disabled" : browserState };
  }
  if (m === "POST" && p === "/start") {
    const b = await readBody(req);
    const r = await startApp(b);
    if (!NO_BROWSER) ensureBrowser().catch(() => {});
    return { ok: true, ...r };
  }
  if (m === "POST" && p === "/keys") {
    const b = await readBody(req);
    if (typeof b.text === "string") writeApp(b.text);
    if (Array.isArray(b.named)) await sendNamed(b.named);
    if (typeof b.tokens === "string") await sendTokens(b.tokens);
    return { ok: true };
  }
  if (m === "POST" && p === "/type") {
    const b = await readBody(req);
    const delay = Number(b.delayMs ?? 20);
    for (const ch of [...String(b.text ?? "")]) {
      writeApp(ch === "\n" ? "\r" : ch);
      if (delay > 0) await sleep(delay);
    }
    return { ok: true, chars: [...String(b.text ?? "")].length };
  }
  if (m === "GET" && p === "/text") return { ok: true, ...(await textView()) };
  if (m === "GET" && p === "/attrs") {
    const row = q.get("row");
    const from = Number(q.get("from") ?? row ?? 0);
    const to = Number(q.get("to") ?? row ?? (S.rows - 1));
    return { ok: true, ...(await attrsView(from, to)) };
  }
  if (m === "POST" && p === "/expect") {
    const b = await readBody(req);
    return await waitRegex(b.regex, Number(b.timeout ?? 10000), b.flags || "");
  }
  if (m === "GET" && p === "/shot") return { ok: true, ...(await screenshot(q.get("name"))) };
  if (m === "POST" && p === "/resize") {
    const b = await readBody(req);
    const cols = Number(b.cols), rows = Number(b.rows);
    if (!(cols > 0 && rows > 0)) throw new HttpError(400, "resize: cols and rows required");
    requireApp();
    S.cols = cols; S.rows = rows;
    S.term.resize(cols, rows);
    broadcast({ type: "resize", cols, rows });
    if (!S.exited) S.proc.resize(cols, rows);
    return { ok: true, cols, rows };
  }
  if (m === "POST" && p === "/signal") {
    const b = await readBody(req);
    return { ok: true, ...signalTarget(b.name || "SIGTERM", b.target || "app") };
  }
  if (m === "GET" && p === "/proc") return { ok: true, ...procView() };
  if (m === "POST" && p === "/stop") {
    const b = await readBody(req);
    if (b.keepDaemon) { await killApp(); return { ok: true, exited: S.exited }; }
    setTimeout(shutdown, 50);
    return { ok: true, exited: S.exited, stopping: true };
  }
  throw new HttpError(404, `no route ${m} ${p}`);
}

const server = http.createServer(async (req, res) => {
  const url = new URL(req.url, "http://127.0.0.1");
  try {
    const r = await route(req, url);
    if (r.static) {
      const [file, type] = r.static;
      res.writeHead(200, { "content-type": type, "cache-control": "no-store" });
      res.end(fs.readFileSync(file));
      return;
    }
    res.writeHead(200, { "content-type": "application/json" });
    res.end(JSON.stringify(r));
  } catch (e) {
    const status = e.status || 500;
    if (status === 500) log("error", req.method, url.pathname, e);
    res.writeHead(status, { "content-type": "application/json" });
    res.end(JSON.stringify({ ok: false, error: e.message || String(e) }));
  }
});

const wss = new WebSocketServer({ server, path: "/ws" });
wss.on("connection", (ws) => {
  sockets.add(ws);
  ws.on("close", () => sockets.delete(ws));
  ws.on("message", (raw) => {
    try {
      const m = JSON.parse(String(raw));
      if (m.type === "input" && S.proc && !S.exited) S.proc.write(m.data);
    } catch {}
  });
  // Replay the current session so a (re)connecting page matches the headless terminal.
  ws.send(JSON.stringify({ type: "reset", epoch: S.epoch, cols: S.cols, rows: S.rows, seq: S.seq - S.historyLen }));
  if (S.history.length) {
    const data = S.history.join("");
    ws.send(JSON.stringify({ type: "data", epoch: S.epoch, data }));
  }
});

server.listen(PORT, "127.0.0.1", () => {
  const port = server.address().port;
  selfUrl = `http://127.0.0.1:${port}/`;
  fs.writeFileSync(PORT_FILE, String(port) + "\n");
  log(`daemon listening on ${selfUrl} (port file ${PORT_FILE})`);
});

process.on("SIGTERM", shutdown);
process.on("SIGINT", shutdown);
process.on("uncaughtException", (e) => log("uncaught", e));
process.on("unhandledRejection", (e) => log("unhandled", e));
