// Vanilla Register: entries live in IndexedDB, amounts are stored in cents.
const DB_NAME = "vanilla-register";
const STORE = "entries";
const SETTINGS = "settings";
const CHECKPOINTS = "checkpoints";
const ACCOUNTS = "accounts";
const HISTORY = "history"; // the transaction history, history.js
const HISTORY_DAYS = 30; // how far back the transaction history keeps and shows
const LEGACY_KEY = "vanilla-register.entries"; // localStorage, before IndexedDB
const APP_NAME = "Vanilla Register";
const APP_VERSION = "0.13.1";
const DEFAULT_ACCOUNT = "Checking";

// Every entry is Follow Up (F) until it is Reconciled (R); blank is not allowed.
const STATUSES = [
  ["R", "Reconciled"],
  ["F", "Follow Up"],
];
const DEFAULT_STATUS = "F";

// The payee was called "description" before; records saved then are renamed as they load or import.
function withPayee(rec) {
  if (!rec || !("description" in rec)) return rec;
  const { description, ...rest } = rec;
  return { ...rest, payee: rec.payee ?? description };
}

function snapshotWithPayees(cp) {
  const recs = Object.values(cp.snapshot ?? {});
  if (!recs.some((r) => r && "description" in r)) return cp;
  return { ...cp, snapshot: Object.fromEntries(Object.entries(cp.snapshot).map(([id, r]) => [id, withPayee(r)])) };
}

function normalStatus(s) {
  if (s === "R" || s === "C") return "R"; // C (cleared) came from the first version
  return "F";
}

const $ = (id) => document.getElementById(id);

let db = null;
let entries = []; // in-memory copy, kept in register order
let editingId = null;
let selectedId = null; // highlighted row; arrows move it, double-click or Enter edits it

function newId() {
  return Date.now().toString(36) + Math.random().toString(36).slice(2, 8);
}

// Same-date entries keep the order they were added.
let lastSeq = 0;
function nextSeq() {
  lastSeq = Math.max(lastSeq + 1, Date.now());
  return lastSeq;
}

function sortEntries() {
  entries.sort((a, b) => a.date.localeCompare(b.date) || a.seq - b.seq);
}

function request(req) {
  return new Promise((resolve, reject) => {
    req.onsuccess = () => resolve(req.result);
    req.onerror = () => reject(req.error);
  });
}

async function openDb() {
  const req = indexedDB.open(DB_NAME, 5);
  req.onupgradeneeded = (ev) => {
    const d = req.result;
    const tx = req.transaction;
    // An existing register becomes one account in v4; its id is set now so the v3 step can tag its checkpoints.
    const firstAccount = newId();
    const addingAccounts = !d.objectStoreNames.contains(ACCOUNTS) && ev.oldVersion > 0;
    if (!d.objectStoreNames.contains(STORE)) d.createObjectStore(STORE, { keyPath: "id" });
    if (!d.objectStoreNames.contains(SETTINGS)) d.createObjectStore(SETTINGS); // v2: page title
    if (!d.objectStoreNames.contains(HISTORY)) d.createObjectStore(HISTORY, { keyPath: "id" }); // v5: transaction history
    if (!d.objectStoreNames.contains(CHECKPOINTS)) {
      // v3: one record per checkpoint, so a save writes only the checkpoint that changed.
      const cps = d.createObjectStore(CHECKPOINTS, { keyPath: "id" });
      const settings = tx.objectStore(SETTINGS);
      const old = settings.get("checkpoints");
      old.onsuccess = () => {
        if (Array.isArray(old.result)) old.result.forEach((cp) => cps.put({ ...cp, account: firstAccount }));
        settings.delete("checkpoints");
      };
    }
    if (!d.objectStoreNames.contains(ACCOUNTS)) {
      // v4: several accounts. Entries and checkpoints carry their account's id.
      const accountStore = d.createObjectStore(ACCOUNTS, { keyPath: "id" });
      tx.objectStore(STORE).createIndex("account", "account");
      tx.objectStore(CHECKPOINTS).createIndex("account", "account");
      if (addingAccounts) {
        const settings = tx.objectStore(SETTINGS);
        const title = settings.get("title");
        title.onsuccess = () => {
          const name = typeof title.result === "string" && title.result.trim() ? title.result.trim() : DEFAULT_ACCOUNT;
          accountStore.put({ id: firstAccount, name, created: Date.now() });
          settings.delete("title");
          settings.put(firstAccount, "currentAccount");
        };
        for (const name of [STORE, CHECKPOINTS]) {
          tx.objectStore(name).openCursor().onsuccess = (e) => {
            const cursor = e.target.result;
            if (!cursor) return;
            cursor.update({ ...cursor.value, account: firstAccount });
            cursor.continue();
          };
        }
      }
    }
  };
  // A tab still open on an older version holds the database until it lets go; ask for it to be closed.
  req.onblocked = () => alert("Vanilla Register was updated. Close its other tabs or windows to finish.");
  const opened = await request(req);
  // A newer version opening elsewhere: let go, and reload to run it here too.
  opened.onversionchange = () => {
    opened.close();
    location.reload();
  };
  return opened;
}

// Every saved change tells the register's other tabs and windows in this browser, which reload to show it.
// quiet: a change only this tab cares about (which account it shows).
const channel = "BroadcastChannel" in window ? new BroadcastChannel(DB_NAME) : null;

// Called after every change saved here (sync.js sets it to start a sync).
let localChanged = () => {};

function finished(tx, quiet = false) {
  return new Promise((resolve, reject) => {
    tx.oncomplete = () => {
      if (!quiet) {
        if (typeof historyChanged === "function") historyChanged();
        channel?.postMessage("changed");
        localChanged();
      }
      resolve();
    };
    tx.onerror = tx.onabort = () => reject(tx.error);
  });
}

// What the transaction history says about the next saved change: a text in place of the details (an import), or
// false for none (tidying old records). It applies to the next change saved, then clears.
let historyLabel;
function logNextChange(label) {
  historyLabel = label;
}

function write(fn, storeName = STORE, quiet = false) {
  const tx = db.transaction(storeName, "readwrite");
  fn(tx.objectStore(storeName));
  return finished(tx, quiet);
}

// ── Every entry, in memory ──────────────────────────────────────────────────
// Opening an account and the account menu need every entry; reading 10,000 back from storage each time took most
// of the wait. One copy is kept here instead, read once and kept in step with every write made in this tab (all of
// them go through put, delete or clear, applied when the transaction completes; an aborted one changes nothing).
// A change from another tab drops the copy, and the next read takes it fresh.

let entryCache = null; // Map id -> entry, or null until read
let entryLoad = null; // the read in flight
let entryWrites = 0; // counts applied writes, so a read that started before one is not kept
const entryOps = new WeakMap(); // IDBTransaction -> its writes to the entries, in order

function allEntries() {
  if (entryCache) return Promise.resolve(entryCache);
  if (!entryLoad) {
    const at = entryWrites;
    entryLoad = request(db.transaction(STORE).objectStore(STORE).getAll()).then((list) => {
      entryLoad = null;
      if (at !== entryWrites) return allEntries(); // a write landed while reading: read again
      entryCache = new Map(list.map((e) => [e.id, e]));
      return entryCache;
    });
  }
  return entryLoad;
}

function dropEntryCache() {
  entryCache = null;
  entryWrites++;
}

{
  const proto = IDBObjectStore.prototype;
  const { put, delete: del, clear } = proto;
  const note = (store, op) => {
    if (store.name !== STORE) return;
    let ops = entryOps.get(store.transaction);
    if (!ops) {
      ops = [];
      entryOps.set(store.transaction, ops);
      store.transaction.addEventListener("complete", () => {
        entryWrites++;
        if (!entryCache) return;
        for (const [kind, x] of ops) {
          if (kind === "put") entryCache.set(x.id, x);
          else if (kind === "delete") entryCache.delete(x);
          else if (kind === "clear") entryCache.clear();
          else entryCache = null; // a write the copy cannot follow: read fresh next time
          if (!entryCache) break;
        }
      });
    }
    ops.push(op);
  };
  proto.put = function (value) {
    note(this, value && typeof value.id === "string" ? ["put", structuredClone(value)] : ["unknown"]);
    return put.apply(this, arguments);
  };
  proto.delete = function (key) {
    note(this, typeof key === "string" ? ["delete", key] : ["unknown"]);
    return del.apply(this, arguments);
  };
  proto.clear = function () {
    note(this, ["clear"]);
    return clear.apply(this, arguments);
  };
}

// Another tab saved something: reload the accounts, settings and this tab's account, keeping its place.
// A row or account name being edited here is left alone; the reload waits until that edit ends.
let reloadPending = false;
channel?.addEventListener("message", () => {
  dropEntryCache(); // that tab wrote to storage, not to this copy
  reloadPending = true;
  reloadIfIdle();
});

function reloadIfIdle() {
  if (!reloadPending || !db || editingId || $("title-input")) return;
  reloadPending = false;
  reload().catch(fail);
}

async function reload() {
  const list = await request(db.transaction(ACCOUNTS).objectStore(ACCOUNTS).getAll());
  accounts = list;
  sortAccounts();
  const scroll = document.querySelector(".scroll").scrollTop;
  await openAccount(account?.id, { keepPlace: true });
  document.querySelector(".scroll").scrollTop = scroll;
}

// One-time move of entries saved by the localStorage version, into the first account.
async function migrateLegacy() {
  let legacy;
  try {
    legacy = JSON.parse(localStorage.getItem(LEGACY_KEY));
  } catch {
    legacy = null;
  }
  if (!Array.isArray(legacy) || legacy.length === 0) return;
  const target = accounts[0] ?? (await createAccount(DEFAULT_ACCOUNT));
  const base = nextSeq();
  await write((store) =>
    legacy.forEach((e, i) => store.put({ ...withPayee(e), id: e.id || newId(), seq: base + i, account: target.id }))
  );
  lastSeq = base + legacy.length;
  localStorage.removeItem(LEGACY_KEY);
}

// ── Accounts ────────────────────────────────────────────────────────────────

let accounts = []; // sorted by name: [{ id, name, created, archived? }]
let account = null; // the account on screen; null when there are no accounts (a first visit, or all deleted)
let otherEntries = []; // every other account's entries, in register order: suggestions and autofill draw on them too

function sortAccounts() {
  accounts.sort((a, b) => a.name.localeCompare(b.name, undefined, { sensitivity: "base" }) || a.created - b.created);
}

// Accounts not archived: the ones listed first in the account menu and offered for transfers and moves.
function activeAccounts() {
  return accounts.filter((a) => !a.archived);
}

async function createAccount(name) {
  const a = { id: newId(), name, created: Date.now() };
  await write((store) => store.put(a), ACCOUNTS);
  accounts.push(a);
  sortAccounts();
  return a;
}

function byAccount(storeName, id) {
  return request(db.transaction(storeName).objectStore(storeName).index("account").getAll(IDBKeyRange.only(id)));
}

// Show one account: load its entries and checkpoints, and remember it for the next visit.
// keepPlace: a reload of the same account, which keeps the highlighted rows and scroll position.
async function openAccount(id, { keepPlace = false } = {}) {
  const same = keepPlace && account && accounts.some((a) => a.id === account.id) && id === account.id;
  const before = account;
  account = accounts.find((a) => a.id === id) ?? activeAccounts()[0] ?? accounts[0] ?? null;
  // Switching accounts: the old rows go at once, with the new name and a loading mark, before the new ones load.
  if (before && account && before.id !== account.id) await showLoading();
  editingId = null;
  if (!same) {
    selectedId = null;
    selectedIds = new Set();
  }
  entries = [];
  checkpoints = [];
  otherEntries = [];
  if (account) {
    const [cache, cps] = await Promise.all([allEntries(), byAccount(CHECKPOINTS, account.id)]);
    const all = [...cache.values()];
    const loaded = all.filter((e) => e.account === account.id);
    otherEntries = all
      .filter((e) => e.account !== account.id)
      .sort((a, b) => a.date.localeCompare(b.date) || a.seq - b.seq);
    entries = loaded.map((e) => {
      const fixed = withPayee(e);
      return fixed.status === normalStatus(fixed.status) ? fixed : { ...fixed, status: normalStatus(fixed.status) };
    });
    const fixed = entries.filter((e, i) => e !== loaded[i]);
    if (fixed.length) {
      logNextChange(false); // tidying old records, not a change anyone made
      await write((store) => fixed.forEach((e) => store.put(e)));
    }
    for (const e of entries) lastSeq = Math.max(lastSeq, e.seq || 0);
    sortEntries();
    checkpoints = cps.map(snapshotWithPayees);
    const renamed = checkpoints.filter((cp, i) => cp !== cps[i]);
    if (renamed.length) {
      logNextChange(false);
      await write((store) => renamed.forEach((cp) => store.put(cp)), CHECKPOINTS);
    }
    sortCheckpoints();
    await trimToSpans();
  }
  // The tab remembers its own account across a refresh; a new tab starts on the account used last anywhere.
  sessionStorage.setItem(TAB_ACCOUNT_KEY, account?.id ?? "");
  await write((store) => store.put(account?.id ?? null, "currentAccount"), SETTINGS, true);
  showTitle();
  render();
  // Open with the highlighted entry as near the middle of the register as it can go, or, with none, at today: the
  // Today bar in the middle, or the end of the register when nothing is dated after today.
  if (!same) {
    const shown = selectedIds.has(selectedId) && (!isMobile() || selecting);
    const mark = shown ? rowItems.findIndex((it) => it.key === selectedId) : rowItems.findIndex((it) => it.kind === "today");
    if (mark !== -1) revealItem(mark, "center");
    else {
      scroller().scrollTop = scroller().scrollHeight;
      paintRows();
      scroller().scrollTop = scroller().scrollHeight;
    }
  }
}

const TAB_ACCOUNT_KEY = "vanilla-register.account";

async function start() {
  db = await openDb();
  const store = db.transaction(SETTINGS).objectStore(SETTINGS);
  const [list, current] = await Promise.all([
    request(db.transaction(ACCOUNTS).objectStore(ACCOUNTS).getAll()),
    request(store.get("currentAccount")),
  ]);
  accounts = list;
  sortAccounts();
  await migrateLegacy();
  await repairNegatives();
  await openAccount(sessionStorage.getItem(TAB_ACCOUNT_KEY) || current);
  if (typeof startHistory === "function") await startHistory();
  if (typeof startSync === "function") await startSync(); // sync.js may still be loading; it starts itself then
  checkForUpdate();
}

// A new account starts empty, with its name ready to type over.
async function newAccount() {
  const a = await createAccount("New account");
  await openAccount(a.id);
  startTitleEdit();
}

async function deleteAccount() {
  if (!account) return;
  const n = entries.length;
  const ok = confirm(
    `Delete the account "${account.name}" and its ${n} transaction${n === 1 ? "" : "s"}?\n\n` +
      "This cannot be undone. Export first if you want to keep a copy."
  );
  if (!ok) return;
  const gone = account;
  const tx = db.transaction([ACCOUNTS, STORE, CHECKPOINTS], "readwrite");
  tx.objectStore(ACCOUNTS).delete(gone.id);
  entries.forEach((e) => tx.objectStore(STORE).delete(e.id));
  checkpoints.forEach((cp) => tx.objectStore(CHECKPOINTS).delete(cp.id));
  // Transfers to it from other accounts stay as they are, no longer linked to a twin.
  otherEntries
    .filter((e) => e.transferAccount === gone.id)
    .forEach(({ transfer, transferAccount, ...rest }) => tx.objectStore(STORE).put(rest));
  await finished(tx);
  accounts = accounts.filter((a) => a !== gone);
  await openAccount((activeAccounts()[0] ?? accounts[0])?.id);
  flashStatus(`Deleted ${gone.name}`);
}

// An archived account leaves the account list for the Archive flyout, and is no longer offered for transfers or
// moves. Its entries stay as they are, transfers into it included. The register moves to the next active account.
async function setArchived(a, archived) {
  const next = { ...a };
  if (archived) next.archived = true;
  else delete next.archived;
  await write((store) => store.put(next), ACCOUNTS);
  accounts = accounts.map((x) => (x === a ? next : x));
  sortAccounts();
  if (archived) await openAccount((activeAccounts()[0] ?? next).id);
  else await openAccount(next.id);
  flashStatus(`${archived ? "Archived" : "Unarchived"} ${next.name}`);
}

// Each account's current balance (entries dated today or earlier), for the account menu.
// Each account's balance today, and how many of its entries dated today or earlier are still Follow Up (the
// status bar's unreconciled past transactions).
async function accountBalances() {
  const all = (await allEntries()).values();
  const today = todayString();
  const sums = new Map();
  const due = new Map();
  for (const e of all) {
    if (e.date > today) continue;
    sums.set(e.account, (sums.get(e.account) ?? 0) + e.credit - e.debit);
    if (e.status === "F") due.set(e.account, (due.get(e.account) ?? 0) + 1);
  }
  return { sums, due };
}

async function openAccountMenu() {
  const menu = $("account-menu");
  const { sums, due } = await accountBalances();
  const item = (label, action, extra = "") => {
    const li = document.createElement("li");
    li.className = "item " + extra;
    li.setAttribute("role", "menuitem");
    if (typeof label === "string") li.textContent = label;
    else li.append(...label);
    if (extra.includes("disabled")) li.setAttribute("aria-disabled", "true");
    li.addEventListener("click", (ev) => {
      ev.stopPropagation();
      if (extra.includes("disabled")) return;
      closeRowMenu();
      action();
    });
    return li;
  };
  const divider = () => {
    const li = document.createElement("li");
    li.className = "divider";
    li.setAttribute("role", "separator");
    return li;
  };
  const accountRow = (a) => {
    const name = document.createElement("span");
    name.textContent = a.name;
    const count = due.get(a.id) ?? 0;
    if (count) {
      const warn = document.createElement("span");
      warn.className = "menu-due";
      warn.title = `${count} unreconciled past transaction${count === 1 ? "" : "s"}`;
      warn.setAttribute("aria-label", warn.title);
      warn.innerHTML = '<svg viewBox="0 0 24 24" aria-hidden="true"><path d="M12 3L22.5 21H1.5z"/><path class="mark" d="M12 10v5M12 17.6v.1"/></svg>';
      name.append(warn);
    }
    const amount = document.createElement("span");
    const cents = sums.get(a.id) ?? 0;
    amount.className = "menu-amount " + signClass(cents);
    amount.textContent = dollars(cents);
    return item([name, amount], () => openAccount(a.id).catch(fail), a === account ? "current" : "");
  };
  const rows = activeAccounts().map(accountRow);
  // Archived accounts sit in a flyout under Archive; on a phone, tapping Archive shows them in the sheet.
  const archived = accounts.filter((a) => a.archived);
  const archive = [];
  if (archived.length) {
    const li = document.createElement("li");
    li.className = "item has-sub archive";
    li.setAttribute("role", "menuitem");
    li.setAttribute("aria-haspopup", "true");
    li.textContent = "Archive";
    const sub = document.createElement("ul");
    sub.className = "submenu";
    sub.setAttribute("role", "menu");
    sub.append(...archived.map(accountRow));
    li.append(sub);
    li.addEventListener("click", (ev) => {
      ev.stopPropagation();
      if (!isMobile() || ev.target.closest(".submenu")) return;
      bar.querySelector("h2").textContent = "Archive";
      bar.querySelector("button").onclick = (e) => {
        e.stopPropagation();
        openAccountMenu().catch(fail);
      };
      menu.replaceChildren(bar, ...archived.map(accountRow));
    });
    archive.push(li);
  }
  // On a phone the menu fills the screen under a bar with a back arrow; picking an account is the choice.
  const bar = document.createElement("li");
  bar.className = "sheet-bar";
  bar.setAttribute("role", "presentation");
  bar.innerHTML =
    '<button type="button" aria-label="Back" title="Back"><svg viewBox="0 0 24 24" aria-hidden="true"><path d="M20 12H5M11 5l-7 7 7 7"/></svg></button><h2>Accounts</h2>';
  bar.querySelector("button").onclick = closeRowMenu;
  menu.replaceChildren(
    bar,
    ...rows,
    ...archive,
    ...(rows.length || archive.length ? [divider()] : []),
    item("New account…", () => newAccount().catch(fail)),
    item("Rename…", startTitleEdit, account ? "" : "disabled"),
    account?.archived
      ? item("Unarchive account", () => setArchived(account, false).catch(fail))
      : item("Archive account", () => setArchived(account, true).catch(fail), account ? "" : "disabled"),
    item("Delete account…", () => deleteAccount().catch(fail), account ? "danger" : "danger disabled")
  );
  menu.hidden = false;
  const r = $("account-button").getBoundingClientRect();
  menu.style.left = Math.min(r.left, innerWidth - menu.offsetWidth - 4) + "px";
  menu.style.top = r.bottom + 4 + "px";
  menu.classList.toggle("flip", menu.getBoundingClientRect().right + menu.offsetWidth > innerWidth);
}

// ── Transfers ───────────────────────────────────────────────────────────────
// An entry with the category Transfer names another account as its payee. Saving it writes a twin into that
// account with the amount on the other side; each records the other in "transfer" (the twin's entry id) and
// "transferAccount". Edits (date, amount, status, notes) and deletes on either side reach the twin.

const TRANSFER = "Transfer";

function isTransferCategory(text) {
  return (text ?? "").trim().toLowerCase() === TRANSFER.toLowerCase();
}

// Another account (never the one on screen) whose name matches, ignoring case and surrounding space.
function otherAccountNamed(name) {
  const key = (name ?? "").trim().toLowerCase();
  return accounts.find((a) => a !== account && a.name.trim().toLowerCase() === key) ?? null;
}

function rememberEntry(e) {
  const list = e.account === account.id ? entries : otherEntries;
  const i = list.findIndex((x) => x.id === e.id);
  if (i === -1) list.push(e);
  else list[i] = e;
}

function forgetEntries(ids) {
  entries = entries.filter((e) => !ids.has(e.id));
  otherEntries = otherEntries.filter((e) => !ids.has(e.id));
}

function sortOtherEntries() {
  otherEntries.sort((a, b) => a.date.localeCompare(b.date) || a.seq - b.seq);
}

// Save an entry of this account, and its transfer twin with it. old: the entry as it was, when editing.
async function saveEntry(entry, old = null) {
  const oldTwin = old?.transfer ? otherEntries.find((e) => e.id === old.transfer) ?? null : null;
  const { transfer, transferAccount, ...plain } = entry;
  const puts = [];
  const deletes = new Set();
  if (isTransferCategory(entry.category)) {
    const to = otherAccountNamed(entry.payee);
    const keep = oldTwin && oldTwin.account === to.id;
    const twinId = keep ? oldTwin.id : newId();
    const linked = { ...plain, category: TRANSFER, payee: to.name, transfer: twinId, transferAccount: to.id };
    puts.push(linked, {
      id: twinId,
      account: to.id,
      seq: keep ? oldTwin.seq : nextSeq(),
      date: linked.date,
      payee: account.name,
      debit: linked.credit,
      credit: linked.debit,
      status: linked.status,
      category: TRANSFER,
      notes: linked.notes,
      transfer: linked.id,
      transferAccount: account.id,
    });
    if (oldTwin && !keep) deletes.add(oldTwin.id);
  } else {
    puts.push(plain);
    if (oldTwin) deletes.add(oldTwin.id);
  }
  await write((store) => {
    puts.forEach((e) => store.put(e));
    deletes.forEach((id) => store.delete(id));
  });
  forgetEntries(deletes);
  puts.forEach(rememberEntry);
  sortEntries();
  sortOtherEntries();
}

// The transfer twins of these entries, for a confirm message: "its transfer in Visa".
function twinNote(list) {
  const names = [...new Set(list.filter((e) => e.transfer).map((e) => accounts.find((a) => a.id === e.transferAccount)?.name))].filter(Boolean);
  return names.length ? `\n\nThe matching transfer${list.filter((e) => e.transfer).length === 1 ? "" : "s"} in ${names.join(", ")} will be deleted too.` : "";
}


// ── Import and export ───────────────────────────────────────────────────────

// A backup is one JSON file holding every account with its entries and checkpoints, and the transaction history.
// Format 3: accounts. Format 2 ("payee") and 1 ("description") held one register and its title; they import as one account.
const BACKUP_FORMAT = 3;

// Everything saved besides the accounts: [entries, checkpoints, history].
function readStores() {
  return Promise.all([STORE, CHECKPOINTS, HISTORY].map((name) => request(db.transaction(name).objectStore(name).getAll())));
}

async function exportRegister() {
  const [all, cps, hist] = await readStores();
  const backup = {
    app: APP_NAME,
    format: BACKUP_FORMAT,
    version: APP_VERSION,
    exported: new Date().toISOString(),
    accounts,
    entries: all,
    checkpoints: cps,
    history: hist.sort((x, y) => x.at - y.at),
  };
  const link = document.createElement("a");
  link.href = URL.createObjectURL(new Blob([JSON.stringify(backup, null, 2)], { type: "application/json" }));
  // Local date and time in the name, so several exports a day sort and never overwrite each other.
  const now = new Date();
  const time = String(now.getHours()).padStart(2, "0") + String(now.getMinutes()).padStart(2, "0") + String(now.getSeconds()).padStart(2, "0");
  link.download = `vanilla-register-${todayString()}-${time}.json`;
  document.body.append(link);
  link.click();
  link.remove();
  setTimeout(() => URL.revokeObjectURL(link.href), 1000);
  flashStatus(`Exported ${accounts.length} account${accounts.length === 1 ? "" : "s"}, ${all.length} transaction${all.length === 1 ? "" : "s"}`);
}

// Check a parsed backup and return it cleaned up, or throw an Error that says what is wrong.
function readBackup(data) {
  const bad = (why) => {
    throw new Error(why);
  };
  if (!data || typeof data !== "object" || data.app !== APP_NAME) bad("This is not a Vanilla Register backup.");
  if (![1, 2, 3].includes(data.format)) bad(`This backup is format ${data.format}; this version reads formats 1 to ${BACKUP_FORMAT}.`);
  let list;
  if (data.format === 3) {
    if (!Array.isArray(data.accounts)) bad("The backup has no list of accounts.");
    list = data.accounts.map((a, i) => {
      if (!a || typeof a.id !== "string" || !a.id || typeof a.name !== "string") bad(`Account ${i + 1} is not complete.`);
      return {
        id: a.id,
        name: a.name.trim() || DEFAULT_ACCOUNT,
        created: Number.isFinite(a.created) ? a.created : Date.now(),
        ...(a.archived === true ? { archived: true } : {}),
      };
    });
  } else {
    const name = typeof data.title === "string" && data.title.trim() ? data.title.trim() : DEFAULT_ACCOUNT;
    list = [{ id: newId(), name, created: Date.now() }];
  }
  const accountIds = new Set(list.map((a) => a.id));
  const accountOf = (rec, where) => {
    if (data.format !== 3) return list[0].id;
    if (!accountIds.has(rec.account)) bad(`${where} belongs to no account in the backup.`);
    return rec.account;
  };
  if (!Array.isArray(data.entries)) bad("The backup has no list of transactions.");
  const isDate = (s) => typeof s === "string" && /^\d{4}-\d{2}-\d{2}$/.test(s);
  const isCents = (n) => Number.isInteger(n) && n >= 0;
  const ids = new Set();
  const entryList = data.entries.map((e, i) => {
    const where = `Transaction ${i + 1}`;
    if (!e || typeof e.id !== "string" || !e.id) bad(`${where} has no id.`);
    if (ids.has(e.id)) bad(`${where} repeats the id ${e.id}.`);
    ids.add(e.id);
    if (!isDate(e.date)) bad(`${where} has no valid date.`);
    if (!Number.isFinite(e.seq)) bad(`${where} has no order number (seq).`);
    const amount = unsigned(e); // a negative saved before 0.12.2 moves to the other column, not refused
    if (!isCents(amount.debit) || !isCents(amount.credit)) bad(`${where} has an amount that is not whole cents.`);
    return {
      id: e.id,
      account: accountOf(e, where),
      seq: e.seq,
      date: e.date,
      payee: String(e.payee ?? e.description ?? ""),
      debit: amount.debit,
      credit: amount.credit,
      status: normalStatus(e.status),
      category: String(e.category ?? ""),
      notes: String(e.notes ?? ""),
      ...(typeof e.transfer === "string" && accountIds.has(e.transferAccount)
        ? { transfer: e.transfer, transferAccount: e.transferAccount }
        : {}),
    };
  });
  const cps = data.checkpoints ?? [];
  if (!Array.isArray(cps)) bad("The backup's checkpoints are not a list.");
  const checkpointList = cps.map((cp, i) => {
    if (!cp || typeof cp.id !== "string" || !isDate(cp.date) || !Number.isFinite(cp.seq) || typeof cp.snapshot !== "object" || !cp.snapshot)
      bad(`Checkpoint ${i + 1} is not complete.`);
    return { ...snapshotWithPayees(cp), account: accountOf(cp, `Checkpoint ${i + 1}`) };
  });
  const hist = data.history ?? [];
  if (!Array.isArray(hist)) bad("The backup's transaction history is not a list.");
  const historyList = hist.map((rec, i) => {
    if (!rec || typeof rec.id !== "string" || !rec.id || !Number.isFinite(rec.at) || typeof rec.text !== "string") bad(`History record ${i + 1} is not complete.`);
    return {
      id: rec.id,
      at: rec.at,
      type: HISTORY_TYPES.some(([t]) => t === rec.type) ? rec.type : "other",
      account: typeof rec.account === "string" ? rec.account : null,
      accountName: String(rec.accountName ?? ""),
      text: rec.text,
      lines: Array.isArray(rec.lines) ? rec.lines.map(String) : [],
      ...(typeof rec.entry === "string" ? { entry: rec.entry } : {}),
    };
  });
  return { accounts: list, entries: entryList, checkpoints: checkpointList, history: historyList, exported: data.exported };
}

// The same backup can be added twice: added accounts, entries and checkpoints get new ids.
function withNewIds(backup) {
  const accountId = new Map(backup.accounts.map((a) => [a.id, newId()]));
  const entryId = new Map(backup.entries.map((e) => [e.id, newId()]));
  return {
    accounts: backup.accounts.map((a) => ({ ...a, id: accountId.get(a.id) })),
    entries: backup.entries.map((e) => ({
      ...e,
      id: entryId.get(e.id),
      account: accountId.get(e.account),
      ...(e.transfer ? { transfer: entryId.get(e.transfer), transferAccount: accountId.get(e.transferAccount) } : {}),
    })),
    checkpoints: backup.checkpoints.map((cp) => ({
      ...cp,
      id: newId(),
      account: accountId.get(cp.account),
      snapshot: Object.fromEntries(Object.entries(cp.snapshot).map(([id, rec]) => [entryId.get(id) ?? id, rec])),
    })),
    history: backup.history.map((rec) => {
      const { entry, ...rest } = rec;
      return {
        ...rest,
        id: newId(),
        account: rec.account ? accountId.get(rec.account) ?? rec.account : null,
        ...(entry && entryId.has(entry) ? { entry: entryId.get(entry) } : {}),
      };
    }),
  };
}

// Ask whether a backup replaces everything here or is added beside it: "replace", "add" or "" (cancel).
function askImport(backup, fileName) {
  const dialog = $("import-dialog");
  const plural = (n, word) => `${n} ${word}${n === 1 ? "" : "s"}`;
  const when = backup.exported ? ` from ${String(backup.exported).slice(0, 10)}` : "";
  $("import-what").textContent =
    `${fileName}${when} holds ${plural(backup.accounts.length, "account")} (${backup.accounts.map((a) => a.name).join(", ")}), ` +
    `${plural(backup.entries.length, "transaction")} and ${plural(backup.checkpoints.length, "checkpoint")}.`;
  $("import-here").textContent = accounts.length
    ? `Replace removes the ${plural(accounts.length, "account")} here now. Add keeps them and adds the backup's beside them.`
    : "There are no accounts here now.";
  dialog.returnValue = "";
  dialog.showModal();
  return new Promise((resolve) => dialog.addEventListener("close", () => resolve(dialog.returnValue), { once: true }));
}

async function importRegister(file) {
  let backup;
  try {
    backup = readBackup(JSON.parse(await file.text()));
  } catch (err) {
    alert(`Could not import ${file.name}: ${err instanceof SyntaxError ? "it is not valid JSON." : err.message}`);
    return;
  }
  const how = await askImport(backup, file.name);
  if (how !== "replace" && how !== "add") return;
  const data = how === "add" ? withNewIds(backup) : backup;
  // Everything lands in one transaction, or none of it does.
  const n = (x, word) => `${x.length} ${word}${x.length === 1 ? "" : "s"}`;
  logNextChange(`Imported ${n(data.accounts, "account")}, ${n(data.entries, "transaction")} from ${file.name}${how === "replace" ? ", replacing everything" : ""}`);
  const tx = db.transaction([STORE, CHECKPOINTS, ACCOUNTS, HISTORY, SETTINGS], "readwrite");
  if (how === "replace") for (const name of [STORE, CHECKPOINTS, ACCOUNTS, HISTORY]) tx.objectStore(name).clear();
  data.history.forEach((rec) => tx.objectStore(HISTORY).put(rec));
  data.accounts.forEach((a) => tx.objectStore(ACCOUNTS).put(a));
  data.entries.forEach((e) => tx.objectStore(STORE).put(e));
  data.checkpoints.forEach((cp) => tx.objectStore(CHECKPOINTS).put(cp));
  await finished(tx);
  accounts = how === "replace" ? [...data.accounts] : [...accounts, ...data.accounts];
  sortAccounts();
  lastSeq = Math.max(lastSeq, ...data.entries.map((e) => e.seq));
  await openAccount(data.accounts[0]?.id);
  flashStatus(`Imported ${data.accounts.length} account${data.accounts.length === 1 ? "" : "s"}, ${data.entries.length} transaction${data.entries.length === 1 ? "" : "s"}`);
}

// ── Account name (the page title) ───────────────────────────────────────────

function showTitle() {
  $("title-text").textContent = account ? account.name : "No accounts";
  $("account-button").classList.toggle("archived", !!account?.archived);
  $("account-button").title = account?.archived ? "Switch account (this one is archived)" : "Switch account";
  document.title = account ? `${APP_NAME} - ${account.name}` : APP_NAME;
}

function startTitleEdit() {
  if (!account || $("title-input")) return;
  const input = document.createElement("input");
  input.type = "text";
  input.id = "title-input";
  input.value = account.name;
  input.setAttribute("aria-label", "Account name");
  $("account-button").hidden = true;
  $("account-button").after(input);
  input.focus();
  input.select();

  const editing = account;
  let done = false;
  const finish = async (save) => {
    if (done) return;
    done = true;
    const value = input.value.trim();
    input.remove();
    $("account-button").hidden = false;
    if (save && value && value !== editing.name) {
      editing.name = value;
      // Transfers in other accounts name this one as their payee.
      const twins = otherEntries.filter((e) => e.transferAccount === editing.id).map((e) => ({ ...e, payee: value }));
      const tx = db.transaction([ACCOUNTS, STORE], "readwrite");
      tx.objectStore(ACCOUNTS).put(editing);
      twins.forEach((e) => tx.objectStore(STORE).put(e));
      await finished(tx);
      twins.forEach(rememberEntry);
      sortAccounts();
      render();
    }
    showTitle();
    reloadIfIdle();
  };
  input.addEventListener("keydown", (ev) => {
    if (ev.key === "Enter") finish(true).catch(fail);
    if (ev.key === "Escape") finish(false).catch(fail);
  });
  input.addEventListener("blur", () => finish(true).catch(fail));
}

// An entry's amounts with any negative moved to the other column: a credit of -X is a debit of X, and the
// reverse, so the balance is unchanged. Versions before 0.12.2 let a negative be saved; backups, Drive copies
// and stored entries from them are put right as they are read.
function unsigned({ debit, credit }) {
  if (!(debit < 0 || credit < 0)) return { debit, credit };
  return { debit: Math.max(debit, 0) + Math.max(-credit, 0), credit: Math.max(credit, 0) + Math.max(-debit, 0) };
}

// Put right any stored entry with a negative amount (see unsigned). A change like any other, so sync carries it.
async function repairNegatives() {
  const all = await request(db.transaction(STORE).objectStore(STORE).getAll());
  const fixed = all.filter((e) => e.debit < 0 || e.credit < 0).map((e) => ({ ...e, ...unsigned(e) }));
  if (fixed.length) await write((store) => fixed.forEach((e) => store.put(e)));
}

function toCents(value) {
  const n = parseFloat(value);
  return Number.isFinite(n) ? Math.round(n * 100) : 0;
}

function centsToInput(cents) {
  return cents ? (cents / 100).toFixed(2) : "";
}

function formatCents(cents) {
  const sign = cents < 0 ? "-" : "";
  return sign + (Math.abs(cents) / 100).toFixed(2).replace(/\B(?=(\d{3})+(?!\d))/g, ",");
}

function todayString() {
  // Local date, not UTC: toISOString would give tomorrow in the evening west of UTC.
  const now = new Date();
  return [
    now.getFullYear(),
    String(now.getMonth() + 1).padStart(2, "0"),
    String(now.getDate()).padStart(2, "0"),
  ].join("-");
}

function cell(text, className) {
  const td = document.createElement("td");
  td.textContent = text;
  if (className) td.className = className;
  return td;
}

function inputCell(type, value, attrs = {}) {
  const td = document.createElement("td");
  const input = document.createElement("input");
  input.type = type;
  input.value = value;
  Object.assign(input, attrs);
  td.append(input);
  return td;
}

function statusCell(value) {
  const td = document.createElement("td");
  const select = document.createElement("select");
  for (const [v, name] of STATUSES) {
    const opt = new Option(v, v, false, v === value);
    opt.title = name;
    select.add(opt);
  }
  td.append(select);
  return td;
}

// Line icons, drawn in the button's text colour.
const ICONS = {
  save: '<path d="M5 12.5l4.5 4.5L19 7.5"/>',
  cancel: '<path d="M6 6l12 12M18 6L6 18"/>',
  delete: '<path d="M4 7h16M10 11v6M14 11v6M6 7l1 12a1 1 0 0 0 1 1h8a1 1 0 0 0 1-1l1-12M9 7V4h6v3"/>',
  // A solid gear: eight blunt, rounded teeth round a ring with a hole.
  settings:
    '<g class="solid">' +
    [0, 45, 90, 135, 180, 225, 270, 315]
      .map((a) => `<rect x="9.6" y="1" width="4.8" height="5" rx="1.2" transform="rotate(${a} 12 12)"/>`)
      .join("") +
    '<path fill-rule="evenodd" d="M12 4a8 8 0 1 0 0 16a8 8 0 1 0 0-16zM12 8.6a3.4 3.4 0 1 1 0 6.8a3.4 3.4 0 1 1 0-6.8z"/></g>',
};

function setIcon(b, icon, label) {
  b.innerHTML = `<svg viewBox="0 0 24 24" aria-hidden="true">${ICONS[icon]}</svg>`;
  b.className = `icon-btn ${icon}`;
  b.title = label;
  b.setAttribute("aria-label", label);
}

function button(icon, label, onClick) {
  const b = document.createElement("button");
  b.type = "button";
  setIcon(b, icon, label);
  b.addEventListener("click", (ev) => {
    ev.stopPropagation();
    onClick();
  });
  return b;
}

// ── Quick entry ─────────────────────────────────────────────────────────────

// Fill a datalist with the values of one field used two or more times: most used first, then most recent,
// spelled as last entered. Matching ignores case and surrounding space.
// Every account counts toward the suggestions; the current account's entries come last, so its spelling wins.
function fillSuggestions(listId, field, minCount = 2) {
  const seen = new Map(); // key -> { text, count, last }
  [...otherEntries, ...entries].forEach((e, i) => {
    const text = (e[field] || "").trim();
    if (!text) return;
    const key = text.toLowerCase();
    const s = seen.get(key) ?? { text, count: 0, last: 0 };
    s.count += 1;
    if (i >= s.last) Object.assign(s, { text, last: i });
    seen.set(key, s);
  });
  const top = [...seen.values()]
    .filter((s) => s.count >= minCount)
    .sort((a, b) => b.count - a.count || b.last - a.last)
    .slice(0, 50);
  $(listId).replaceChildren(...top.map((s) => new Option(s.text)));
}

function refreshSuggestions() {
  fillSuggestions("payee-list", "payee");
  // The other accounts come first among payees, marked as transfers: picking one makes the entry a transfer,
  // so the category never has to be set before the payee.
  const others = activeAccounts().filter((a) => a !== account);
  const names = new Set(others.map((a) => a.name.trim().toLowerCase()));
  const plain = [...$("payee-list").options].filter((o) => !names.has(o.value.trim().toLowerCase()));
  $("payee-list").replaceChildren(...others.map((a) => new Option("⇄ Transfer", a.name)), ...plain);
  fillSuggestions("notes-list", "notes");
  fillSuggestions("category-list", "category", 1);
  $("account-list").replaceChildren(...others.map((a) => new Option(a.name)));
  if (others.length && ![...$("category-list").options].some((o) => isTransferCategory(o.value)))
    $("category-list").append(new Option(TRANSFER));
}

// While the category is Transfer, the payee field suggests the other accounts. Setting Transfer after a payee
// was typed fits that payee to an account: the one account it starts, or the accounts it starts left to pick
// from, or, if it starts none, the text moves to Notes and the payee waits for an account.
function wireTransferPayee(category, payee, notes) {
  const sync = () => payee.setAttribute("list", isTransferCategory(category.value) ? "account-list" : "payee-list");
  const settled = () => {
    sync();
    if (isTransferCategory(category.value)) fitPayeeToAccount(payee, notes);
  };
  category.addEventListener("input", (ev) => {
    if (ev.inputType === "insertReplacementText" || ev.inputType === undefined) settled(); // picked from the list
    else sync();
  });
  category.addEventListener("change", settled);
  sync();
}

function fitPayeeToAccount(payee, notes) {
  const text = payee.value.trim();
  if (!text || otherAccountNamed(text)) return;
  const key = text.toLowerCase();
  const starts = activeAccounts().filter((a) => a !== account && a.name.trim().toLowerCase().startsWith(key));
  if (starts.length === 1) {
    payee.value = starts[0].name;
    return;
  }
  if (!starts.length) {
    notes.value = notes.value.trim() ? `${notes.value.trim()}; ${text}` : text;
    payee.value = "";
    flashStatus(`Moved "${text}" to Notes: pick the account for this transfer`);
  }
  payee.focus(); // the account list, narrowed to what was typed when several accounts start with it
}

// Picking a known payee fills the amount, notes and category from the latest entry with it, only where still empty:
// the latest in this account, or, if it has none, the latest in any other account.
function autofillFrom(payee, debit, credit, notes, category, excludeId = null) {
  const key = payee.value.trim().toLowerCase();
  if (!key) return;
  // An account picked as the payee makes it a transfer, replacing any category already there (#60).
  if (otherAccountNamed(key) && !isTransferCategory(category.value)) {
    category.value = TRANSFER;
    category.dispatchEvent(new Event("input")); // the payee field now suggests accounts
  }
  const skip = typeof excludeId === "function" ? excludeId() : excludeId;
  const match = (e) => e.id !== skip && (e.payee ?? "").trim().toLowerCase() === key;
  const last = entries.findLast(match) ?? otherEntries.findLast(match);
  if (!last) return;
  if (!debit.value && !credit.value) {
    if (last.debit) debit.value = centsToInput(last.debit);
    else if (last.credit) credit.value = centsToInput(last.credit);
  }
  if (!notes.value && last.notes) notes.value = last.notes;
  if (!category.value && last.category) category.value = last.category;
}

// Autofill on a pick from the suggestion list, or on leaving the field with a full known payee typed.
function wireAutofill(payee, debit, credit, notes, category, excludeId = null) {
  const run = () => autofillFrom(payee, debit, credit, notes, category, excludeId);
  payee.addEventListener("input", (ev) => {
    if (ev.inputType === "insertReplacementText" || ev.inputType === undefined) run();
  });
  payee.addEventListener("change", run);
}

// An entry is a debit or a credit, never both: typing an amount in one clears the other.
function pairAmounts(debit, credit) {
  debit.addEventListener("input", () => {
    if (debit.value) credit.value = "";
  });
  credit.addEventListener("input", () => {
    if (credit.value) debit.value = "";
  });
}

function signClass(cents) {
  return cents < 0 ? "negative" : cents > 0 ? "positive" : "";
}

function setAmount(el, cents) {
  // Totals only: "$1,234.56", "-$349.45". Register cells stay bare numbers.
  el.textContent = (cents < 0 ? "-$" : "$") + formatCents(Math.abs(cents));
  el.classList.toggle("negative", cents < 0);
  el.classList.toggle("positive", cents > 0);
}

function render() {
  document.body.classList.toggle("no-account", !account); // with no account, only the empty-state panel shows
  const items = []; // what the register shows, in order; paintRows puts the ones near the view on the page
  const today = todayString();
  let balance = 0;
  let current = 0;

  const reports = checkpoints.map((cp) => checkpointReport(cp));
  const changedIds = new Set(reports.flatMap((r) => r.changedIds));
  // A checkpoint's divider goes after the last row it covers; one that covers none goes first.
  const dividersAfter = new Map(); // entry index (-1 = before the first row) -> reports
  for (const r of reports) {
    const at = r.lastIndex;
    dividersAfter.set(at, [...(dividersAfter.get(at) ?? []), r]);
  }
  for (const r of dividersAfter.get(-1) ?? []) items.push({ kind: "cp", key: "cp:" + r.cp.id, r });

  const mobile = isMobile();
  let month = "";
  let todayShown = false;
  entries.forEach((e, index) => {
    // A Today bar sits between the last entry dated today or earlier and the first future one.
    if (!todayShown && e.date > today) {
      todayShown = true;
      items.push({ kind: "today", key: "today" });
    }
    // On a phone the cards are grouped under month headings, so each card shows a short date.
    if (mobile && e.date.slice(0, 7) !== month) {
      month = e.date.slice(0, 7);
      items.push({ kind: "month", key: "month:" + month, date: e.date });
    }
    balance += e.credit - e.debit;
    if (e.date <= today) current = balance;
    items.push({ kind: "entry", key: e.id, e, index, balance });
    for (const r of dividersAfter.get(index) ?? []) items.push({ kind: "cp", key: "cp:" + r.cp.id, r });
  });
  rowItems = items;
  rowContext = { today, changedIds, mobile };
  paintRows(true);

  setAmount($("current-balance"), current);
  setAmount($("future-balance"), balance);
  refreshSuggestions();

  const due = entries.filter((e) => e.date <= today && e.status === "F").length;
  const bar = $("status-text");
  bar.textContent = due
    ? `${due} unreconciled past transaction${due === 1 ? "" : "s"}`
    : "All past transactions reconciled";
  bar.classList.toggle("has-due", due > 0);
  const drifted = reports.filter((r) => r.changes.length);
  const cpBar = $("status-checkpoint");
  cpBar.textContent = drifted.length
    ? `Checkpoint ${drifted[0].cp.date} has ${drifted[0].changes.length} change${drifted[0].changes.length === 1 ? "" : "s"}` +
      (drifted[0].off ? `, off by ${signedDollars(drifted[0].off)}` : "") +
      (drifted.length > 1 ? ` (+${drifted.length - 1} more)` : "")
    : "";
  cpBar.hidden = !drifted.length;

  for (const id of selectedIds) if (!entries.some((e) => e.id === id)) selectedIds.delete(id);
  if (!entries.some((e) => e.id === selectedId)) selectedId = null;
  if (!selectedId || !selectedIds.size) selectOnly(selectedId ?? defaultSelection(today));
  showSelection(false);
  showSelectBar();

  queueMicrotask(reloadIfIdle); // a change from another tab that waited for an edit to end
  const editing = $("entries").querySelector("tr.editing");
  if (editing) {
    const field = editing.cells[editFocusCol]?.querySelector("input, select") ?? editing.querySelector("input");
    field.focus();
    if (field.type === "text" || field.type === "number") field.select();
  }
}

// ── Copy to clipboard ───────────────────────────────────────────────────────

function copyColumns() {
  return ["Date", "Payee", "Category", "Debit", "Credit", "Balance", "Status", "Notes"];
}

function copyValues(r, amount) {
  return [
    r.date,
    r.payee,
    r.category ?? "",
    r.debit ? amount(r.debit) : "",
    r.credit ? amount(r.credit) : "",
    amount(r.balance),
    r.status,
    r.notes ?? "",
  ];
}

// The rows, in register order, with the running balance each one shows.
function copyRows(list) {
  const ids = new Set(list.map((e) => e.id));
  const rows = [];
  let balance = 0;
  for (const e of entries) {
    balance += e.credit - e.debit;
    if (ids.has(e.id)) rows.push({ ...e, balance });
  }
  return rows;
}

// Text: aligned columns to read or paste into a note. CSV: a header row and plain numbers, for a spreadsheet.
function formatCopy(rows, format, header) {
  if (format === "csv") {
    const plain = (cents) => (cents / 100).toFixed(2);
    const field = (v) => (/[",\n\r]/.test(v) ? `"${v.replace(/"/g, '""')}"` : v);
    const lines = rows.map((r) => copyValues(r, plain).map((v) => field(String(v))).join(","));
    return [...(header ? [copyColumns().join(",")] : []), ...lines].join("\r\n") + "\r\n";
  }
  const table = [
    ...(header ? [copyColumns()] : []),
    ...rows.map((r) => copyValues(r, formatCents)),
  ];
  const right = new Set([3, 4, 5]); // amounts line up on the right
  const widths = copyColumns().map((_, c) => Math.max(...table.map((row) => row[c].length)));
  return (
    table
      .map((row) =>
        row
          .map((v, c) => (right.has(c) ? v.padStart(widths[c]) : v.padEnd(widths[c])))
          .join("  ")
          .trimEnd()
      )
      .join("\n") + "\n"
  );
}

async function copyEntries(list, format, header = false) {
  const rows = copyRows(list);
  const text = formatCopy(rows, format, header);
  if (navigator.clipboard && window.isSecureContext) {
    await navigator.clipboard.writeText(text);
  } else {
    // Plain http on a LAN address has no Clipboard API; the old copy command still works there.
    const area = document.createElement("textarea");
    area.value = text;
    area.style.position = "fixed";
    area.style.opacity = "0";
    document.body.append(area);
    area.select();
    document.execCommand("copy");
    area.remove();
  }
  flashStatus(`Copied ${rows.length} row${rows.length === 1 ? "" : "s"} as ${format === "csv" ? "CSV" : "text"}${header ? " with header" : ""}`);
}

let flashTimer = null;
function flashStatus(message) {
  const note = $("status-note");
  note.textContent = message;
  note.hidden = false;
  clearTimeout(flashTimer);
  flashTimer = setTimeout(() => (note.hidden = true), 2000);
}

// ── Reorder within a date ───────────────────────────────────────────────────

// The entry next to this one (step -1 above, +1 below) when it shares the date; otherwise null.
function sameDateNeighbor(entry, step) {
  const i = entries.indexOf(entry);
  const n = entries[i + step];
  return n && n.date === entry.date ? n : null;
}

// Swap places with the neighbour on the same date by swapping their seq.
async function moveEntry(entry, step) {
  const other = sameDateNeighbor(entry, step);
  if (!other) return;
  const crossing = checkpoints.filter((cp) => covers(cp, entry) !== covers(cp, other));
  if (crossing.length && !confirmCheckpoint(crossing, "This move")) return;
  const a = { ...entry, seq: other.seq };
  const b = { ...other, seq: entry.seq };
  await write((store) => {
    store.put(a);
    store.put(b);
  });
  entries = entries.map((e) => (e.id === a.id ? a : e.id === b.id ? b : e));
  sortEntries();
  render();
}

// ── Checkpoints ─────────────────────────────────────────────────────────────
// A checkpoint records the register as it stood, up to and including one row: that row's place in register
// order (date, then order added), the balance there, and the date and amounts of every row it covers. Anything
// that later changes those rows is listed under the checkpoint, so a stray back-dated entry is easy to find.

// Each checkpoint snapshots only its own span: the entries after the previous checkpoint, up to and
// including itself. Every entry is stored once, so storage grows with entries, not entries × checkpoints.
// The balance a checkpoint vouches for is the sum of its span and every span before it.
let checkpoints = []; // sorted: [{ id, date, seq, span: true, snapshot: { [entryId]: { date, seq, payee, debit, credit } }, created }]

function covers(cp, e) {
  return e.date < cp.date || (e.date === cp.date && e.seq <= cp.seq);
}

// A snapshot record as it stood; records from before seq was kept count as covered on their date.
function coversRecord(cp, rec) {
  return rec.date < cp.date || (rec.date === cp.date && (rec.seq ?? -Infinity) <= cp.seq);
}

function previousCheckpoint(cp) {
  const before = checkpoints.filter((x) => x !== cp && covers(cp, x) && !(x.date === cp.date && x.seq === cp.seq));
  return before[before.length - 1] ?? null;
}

function inSpan(cp, e, prev = previousCheckpoint(cp)) {
  return covers(cp, e) && !(prev && covers(prev, e));
}

function snapshotOf(list) {
  const snap = {};
  for (const e of list) snap[e.id] = { date: e.date, seq: e.seq, payee: e.payee, debit: e.debit, credit: e.credit };
  return snap;
}

function snapshotSum(snap) {
  return Object.values(snap).reduce((s, x) => s + x.credit - x.debit, 0);
}

// The running balance the register had at this checkpoint when its spans were last accepted.
function acceptedBalance(cp) {
  return checkpoints.filter((x) => covers(cp, x)).reduce((s, x) => s + snapshotSum(x.snapshot), 0);
}

// Checkpoints saved before spans held the whole history: keep only each one's own span.
async function trimToSpans() {
  if (checkpoints.every((cp) => cp.span)) return;
  const trimmed = checkpoints.map((cp, i) => {
    const prev = checkpoints[i - 1];
    const snapshot = {};
    for (const [id, rec] of Object.entries(cp.snapshot)) {
      const now = entries.find((e) => e.id === id);
      const full = { ...rec, seq: rec.seq ?? (now && now.date === rec.date ? now.seq : undefined) };
      const earlier = prev && (full.seq === undefined ? id in prev.snapshot || rec.date < prev.date : coversRecord(prev, full));
      if (!earlier) snapshot[id] = full;
    }
    const { balance, ...rest } = cp;
    return { ...rest, span: true, snapshot };
  });
  logNextChange(false);
  await write((store) => trimmed.forEach((cp) => store.put(cp)), CHECKPOINTS);
  checkpoints = trimmed;
}

function sumOf(list) {
  return list.reduce((s, e) => s + e.credit - e.debit, 0);
}

function dollars(cents) {
  return (cents < 0 ? "-$" : "$") + formatCents(Math.abs(cents));
}

function signedDollars(cents) {
  return (cents < 0 ? "-$" : "+$") + formatCents(Math.abs(cents));
}

function amountText(x) {
  return x.debit ? "-" + formatCents(x.debit) : "+" + formatCents(x.credit);
}

function sortCheckpoints() {
  checkpoints.sort((a, b) => a.date.localeCompare(b.date) || a.seq - b.seq);
}

async function addCheckpoint(entry) {
  const at = { date: entry.date, seq: entry.seq };
  const replaced = checkpoints.filter((cp) => cp.date === at.date && cp.seq === at.seq);
  const others = checkpoints.filter((x) => !replaced.includes(x));
  const prev = others.filter((x) => covers(at, x)).pop() ?? null;
  const next = others.find((x) => !covers(at, x)) ?? null;
  const list = entries.filter((e) => covers(at, e) && !(prev && covers(prev, e)));
  const cp = { id: newId(), account: account.id, date: at.date, seq: at.seq, span: true, snapshot: snapshotOf(list), created: Date.now() };

  // A checkpoint set inside the next one's span takes over the front of that span, accepting it as it stands now.
  let nextUpdated = null;
  if (next) {
    const listIds = new Set(list.map((e) => e.id));
    const taken = {};
    const kept = {};
    for (const [id, rec] of Object.entries(next.snapshot)) {
      const now = entries.find((e) => e.id === id);
      (now ? listIds.has(id) : coversRecord(at, rec)) ? (taken[id] = rec) : (kept[id] = rec);
    }
    const accepted =
      list.filter((e) => !taken[e.id] || taken[e.id].date !== e.date || taken[e.id].debit !== e.debit || taken[e.id].credit !== e.credit).length +
      Object.keys(taken).filter((id) => !listIds.has(id)).length;
    if (accepted && !confirm(
      `A checkpoint here accepts ${accepted} change${accepted === 1 ? "" : "s"} now listed under the checkpoint at ${next.date}. Go ahead?`
    )) return;
    nextUpdated = { ...next, snapshot: kept };
  }

  await write((store) => {
    replaced.forEach((old) => store.delete(old.id));
    store.put(cp);
    if (nextUpdated) store.put(nextUpdated);
  }, CHECKPOINTS);
  checkpoints = others.map((x) => (x === next ? nextUpdated : x));
  checkpoints.push(cp);
  sortCheckpoints();
  render();
}

// Accept the register as it now stands up to this checkpoint.
async function acceptCheckpoint(cp) {
  const prev = previousCheckpoint(cp);
  const list = entries.filter((e) => inSpan(cp, e, prev));
  Object.assign(cp, { snapshot: snapshotOf(list), created: Date.now() });
  await write((store) => store.put(cp), CHECKPOINTS);
  render();
}

async function removeCheckpoint(cp) {
  if (!confirm(`Remove the checkpoint at ${cp.date}?`)) return;
  // Its span joins the next checkpoint's, so nothing that checkpoint vouched for is lost.
  const next = checkpoints[checkpoints.indexOf(cp) + 1];
  const merged = next && { ...next, snapshot: { ...cp.snapshot, ...next.snapshot } };
  await write((store) => {
    store.delete(cp.id);
    if (merged) store.put(merged);
  }, CHECKPOINTS);
  checkpoints = checkpoints.filter((x) => x.id !== cp.id).map((x) => (x === next ? merged : x));
  render();
}

// What changed in a checkpoint's span since it was accepted: rows added, changed (date or amount), moved out,
// or deleted. Changes in earlier spans show there, and here only as the total being off.
function checkpointReport(cp) {
  const prev = previousCheckpoint(cp);
  const inside = entries.filter((e) => inSpan(cp, e, prev));
  const changes = [];
  const changedIds = [];
  for (const e of inside) {
    const was = cp.snapshot[e.id];
    if (!was) {
      changes.push(`Added: ${e.date} ${e.payee} ${amountText(e)}`);
      changedIds.push(e.id);
    } else if (was.date !== e.date || was.debit !== e.debit || was.credit !== e.credit) {
      const parts = [];
      if (was.date !== e.date) parts.push(`date ${was.date} → ${e.date}`);
      if (was.debit !== e.debit || was.credit !== e.credit) parts.push(`amount ${amountText(was)} → ${amountText(e)}`);
      changes.push(`Changed: ${e.payee}, ${parts.join(", ")}`);
      changedIds.push(e.id);
    }
  }
  const insideIds = new Set(inside.map((e) => e.id));
  for (const [id, was] of Object.entries(cp.snapshot)) {
    if (insideIds.has(id)) continue;
    const now = entries.find((e) => e.id === id);
    changes.push(
      now
        ? `Moved out: ${was.payee} ${amountText(was)}, date ${was.date} → ${now.date}`
        : `Deleted: ${was.date} ${was.payee} ${amountText(was)}`
    );
  }
  const covered = entries.filter((e) => covers(cp, e));
  const lastIndex = covered.length ? entries.indexOf(covered[covered.length - 1]) : -1;
  const balance = acceptedBalance(cp);
  return { cp, changes, changedIds, balance, off: sumOf(covered) - balance, lastIndex };
}

function checkpointRow(r) {
  const tr = document.createElement("tr");
  tr.className = "checkpoint" + (r.changes.length || r.off ? " drift" : "");
  const td = document.createElement("td");
  // Span only the columns showing: a span past them adds a phantom column that takes room from Payee.
  td.colSpan = 8;
  const line = document.createElement("div");
  line.className = "cp-line";
  const label = document.createElement("span");
  label.className = "cp-label";
  label.textContent = r.changes.length
    ? `⚠ Checkpoint ${r.cp.date}: was ${dollars(r.balance)}` +
      (r.off ? `, now off by ${signedDollars(r.off)}` : ", same total") +
      ` · ${r.changes.length} change${r.changes.length === 1 ? "" : "s"}`
    : r.off
    ? `⚠ Checkpoint ${r.cp.date}: was ${dollars(r.balance)}, now off by ${signedDollars(r.off)} from an earlier checkpoint's changes`
    : `✓ Checkpoint ${r.cp.date} · ${dollars(r.balance)}`;
  const actions = document.createElement("span");
  actions.className = "cp-actions";
  if (r.changes.length) {
    const accept = button("save", "Accept these changes", () => acceptCheckpoint(r.cp).catch(fail));
    actions.append(accept);
  }
  actions.append(button("cancel", "Remove checkpoint", () => removeCheckpoint(r.cp).catch(fail)));
  line.append(label, actions);
  td.append(line);
  if (r.changes.length) {
    const list = document.createElement("ul");
    list.className = "cp-changes";
    for (const c of r.changes) {
      const li = document.createElement("li");
      li.textContent = c;
      list.append(li);
    }
    td.append(list);
  }
  tr.append(td);
  return tr;
}

// The checkpoints an edit would reach into: any that cover the entry as it was or as it would be.
function checkpointsTouched(...versions) {
  return checkpoints.filter((cp) => versions.some((v) => v && covers(cp, v)));
}

function confirmCheckpoint(touched, what) {
  if (!touched.length) return true;
  const cp = touched[0];
  return confirm(
    `${what} is on or before the checkpoint at ${cp.date} (${dollars(acceptedBalance(cp))}). ` +
      "The checkpoint will list it as a change. Go ahead?"
  );
}

// The last entry dated today or earlier; with none, the first entry.
function defaultSelection(today) {
  let pick = null;
  for (const e of entries) if (e.date <= today) pick = e.id;
  return pick ?? entries[0]?.id ?? null;
}

// Highlighted rows. selectedId is the cursor (arrows move it, Enter edits it); anchorId is where a Shift range starts.
let selectedIds = new Set();
let anchorId = null;

function selectOnly(id) {
  selectedId = id;
  anchorId = id;
  selectedIds = new Set(id ? [id] : []);
}

function selectRange(toId) {
  const a = entries.findIndex((e) => e.id === anchorId);
  const b = entries.findIndex((e) => e.id === toId);
  if (a === -1 || b === -1) return selectOnly(toId);
  const [lo, hi] = a < b ? [a, b] : [b, a];
  selectedIds = new Set(entries.slice(lo, hi + 1).map((e) => e.id));
  selectedId = toId;
}

function showSelection(scroll) {
  applySelection();
  if (scroll && selectedId) revealEntry(selectedId);
}

function applySelection() {
  const show = !isMobile() || selecting; // a phone highlights rows only while picking several
  for (const tr of $("entries").rows) if (tr.dataset.id) tr.classList.toggle("selected", show && selectedIds.has(tr.dataset.id));
}

// Click: just this row. Ctrl/Cmd-click: add or remove it. Shift-click: every row from the anchor to it.
function selectRow(id, ev = {}) {
  if (ev.shiftKey && anchorId) {
    selectRange(id);
  } else if (ev.ctrlKey || ev.metaKey) {
    if (selectedIds.has(id) && selectedIds.size > 1) selectedIds.delete(id);
    else selectedIds.add(id);
    selectedId = id;
    anchorId = id;
  } else {
    selectOnly(id);
  }
  showSelection(false);
}

// Arrows move the highlight; Shift+arrows extend it from the anchor.
function moveSelection(step, extend = false) {
  const i = entries.findIndex((e) => e.id === selectedId);
  const next = entries[Math.min(entries.length - 1, Math.max(0, i + step))];
  if (!next) return;
  if (extend) selectRange(next.id);
  else selectOnly(next.id);
  showSelection(true);
}

// Click-and-drag highlighting; Ctrl/Cmd-drag adds the dragged rows to what was already highlighted.
let drag = null;

function dragTo(id) {
  const a = entries.findIndex((e) => e.id === drag.anchor);
  const b = entries.findIndex((e) => e.id === id);
  if (a === -1 || b === -1) return;
  const [lo, hi] = a < b ? [a, b] : [b, a];
  const range = entries.slice(lo, hi + 1).map((e) => e.id);
  selectedIds = new Set([...(drag.base ?? []), ...range]);
  selectedId = id;
  anchorId = drag.anchor;
  showSelection(false);
}

document.addEventListener("mouseup", () => {
  drag = null;
});

function selectedEntries() {
  return entries.filter((e) => selectedIds.has(e.id));
}

function readRow(inputs) {
  return {
    date: inputs.date.value,
    payee: inputs.payee.value.trim(),
    debit: toCents(inputs.debit.value),
    credit: toCents(inputs.credit.value),
    status: normalStatus(inputs.status.value),
    category: inputs.category.value.trim(),
    notes: inputs.notes.value.trim(),
  };
}

function validate(entry, inputs) {
  if (!entry.date) {
    inputs.date.focus();
    return false;
  }
  if (!entry.payee) {
    inputs.payee.focus();
    return false;
  }
  // The boxes' min="0" only marks a negative as invalid; it still saves, and a backup or sync then refuses it.
  for (const side of ["debit", "credit"]) {
    if (entry[side] < 0) {
      flashStatus("An amount can't be negative: use the other column");
      inputs[side].focus();
      return false;
    }
  }
  if (entry.debit && entry.credit) {
    inputs.credit.focus();
    return false;
  }
  if (isTransferCategory(entry.category) && !otherAccountNamed(entry.payee)) {
    flashStatus(accounts.length > 1 ? "A transfer's payee must be another account" : "A transfer needs another account to go to");
    inputs.payee.focus();
    return false;
  }
  return true;
}

// Save a new entry from a set of fields (the new-entry row, or the phone's sheet). True once saved.
async function addFrom(inputs) {
  const entry = readRow(inputs);
  if (!validate(entry, inputs)) return false;
  // A new entry goes after every entry on its date, so it lands under a checkpoint only if dated before it.
  if (!confirmCheckpoint(checkpointsTouched({ date: entry.date, seq: Infinity }), "This new entry")) return false;

  const id = newId();
  await saveEntry({ id, seq: nextSeq(), account: account.id, ...entry });
  selectOnly(id);
  return true;
}

async function addEntry() {
  const inputs = {
    date: $("in-date"),
    payee: $("in-payee"),
    category: $("in-category"),
    debit: $("in-debit"),
    credit: $("in-credit"),
    status: $("in-status"),
    notes: $("in-notes"),
  };
  if (!(await addFrom(inputs))) return false;
  resetNewEntry(); // back to today's date for the next entry
  inputs.payee.focus();
  render();
  showSelection(true); // the saved entry is selected; scroll to it if it landed off screen
  return true;
}

// Empty the new-entry row; the date goes back to today only when asked (Add keeps it for the next entry).
function resetNewEntry(resetDate = true) {
  if (resetDate) $("in-date").value = todayString();
  for (const id of ["in-payee", "in-category", "in-debit", "in-credit", "in-notes"]) $(id).value = "";
  $("in-status").value = DEFAULT_STATUS;
}

// col: the column double-clicked, so its field gets the cursor (Balance has no field: falls back to Date).
let editFocusCol = 0;
function startEdit(id, col = 0) {
  editingId = id;
  selectOnly(id);
  editFocusCol = col;
  render();
}

function cancelEdit() {
  editingId = null;
  render();
}

async function saveEdit(tr) {
  const [date, payee, category, debit, credit, , status, notes] = [...tr.cells].map((td) =>
    td.querySelector("input, select")
  );
  if (!(await updateFrom(tr.dataset.id, { date, payee, category, debit, credit, status, notes }))) return;
  editingId = null;
  render();
}

// Save changes to an entry from a set of fields (the row being edited, or the phone's sheet). True once saved.
async function updateFrom(id, inputs) {
  const updated = readRow(inputs);
  if (!validate(updated, inputs)) return false;

  const old = entries.find((e) => e.id === id);
  if (!old) return false;
  const moneyChanged = old.date !== updated.date || old.debit !== updated.debit || old.credit !== updated.credit;
  if (moneyChanged && !confirmCheckpoint(checkpointsTouched(old, { date: updated.date, seq: old.seq }), "This change"))
    return false;
  if (old.transfer && !isTransferCategory(updated.category) && !confirm(`This is no longer a transfer.${twinNote([old])}`))
    return false;
  await saveEntry({ id: old.id, seq: old.seq, account: old.account, ...updated }, old);
  return true;
}

async function deleteEntries(list) {
  if (!list.length) return;
  const touched = checkpointsTouched(...list);
  const question =
    (list.length === 1
      ? `Delete "${list[0].payee}" on ${list[0].date}?`
      : `Delete these ${list.length} transactions?`) +
    (touched.length
      ? `\n\n${list.length === 1 ? "It is" : "Some are"} on or before the checkpoint at ` +
        `${touched[0].date}, which will list ${list.length === 1 ? "it" : "them"} as deleted.`
      : "") +
    twinNote(list);
  if (!confirm(question)) return;
  const ids = new Set(list.flatMap((e) => (e.transfer ? [e.id, e.transfer] : [e.id])));
  await write((store) => ids.forEach((id) => store.delete(id)));
  forgetEntries(ids);
  editingId = null;
  render();
}

// Move entries to another account, keeping their date and order. A checkpoint here that covered one lists it as a change.
async function moveEntries(list, to) {
  if (!list.length || list.some((e) => e.transfer)) return;
  if (!confirmCheckpoint(checkpointsTouched(...list), list.length === 1 ? "This transaction" : "Some of these transactions")) return;
  const moved = list.map((e) => ({ ...e, account: to.id }));
  await write((store) => moved.forEach((e) => store.put(e)));
  const ids = new Set(moved.map((e) => e.id));
  entries = entries.filter((e) => !ids.has(e.id));
  otherEntries.push(...moved);
  sortOtherEntries();
  editingId = null;
  render();
  flashStatus(`Moved ${moved.length} transaction${moved.length === 1 ? "" : "s"} to ${to.name}`);
}

function deleteEntry(entry) {
  return deleteEntries([entry]);
}

// A transfer's twin takes the same status.
async function setStatus(list, status) {
  const changed = list.filter((e) => e.status !== status).map((e) => ({ ...e, status }));
  const twinIds = new Set(changed.filter((e) => e.transfer).map((e) => e.transfer));
  const twins = otherEntries.filter((e) => twinIds.has(e.id) && e.status !== status).map((e) => ({ ...e, status }));
  await write((store) => [...changed, ...twins].forEach((e) => store.put(e)));
  [...changed, ...twins].forEach(rememberEntry);
  render();
}

// Copy an entry into the new-entry row: today's date and status F, not saved until Add.
// The same day of the next month; a day the next month lacks becomes its last day (Jan 31 -> Feb 28).
function nextMonth(date) {
  const [y, m, d] = date.split("-").map(Number);
  const last = new Date(y, m + 1, 0).getDate(); // day 0 of the month after next = last day of next month
  const next = new Date(y, m, Math.min(d, last));
  return [next.getFullYear(), String(next.getMonth() + 1).padStart(2, "0"), String(next.getDate()).padStart(2, "0")].join("-");
}

// A number of days after a date.
function addDays(date, days) {
  const [y, m, d] = date.split("-").map(Number);
  const next = new Date(y, m - 1, d + days);
  return [next.getFullYear(), String(next.getMonth() + 1).padStart(2, "0"), String(next.getDate()).padStart(2, "0")].join("-");
}

// The new-entry row holds something typed or duplicated that has not been added yet.
function newEntryPending() {
  return ["in-payee", "in-category", "in-debit", "in-credit", "in-notes"].some((id) => $(id).value.trim());
}

// The row being edited in place differs from the saved entry.
function inlineEditDirty() {
  const tr = $("entries").querySelector("tr.editing");
  const saved = tr && entries.find((e) => e.id === tr.dataset.id);
  if (!saved) return false;
  const [date, payee, category, debit, credit, , status, notes] = [...tr.cells].map((td) =>
    td.querySelector("input, select")
  );
  const now = readRow({ date, payee, category, debit, credit, status, notes });
  const was = { ...saved, category: saved.category ?? "", notes: saved.notes ?? "" };
  return Object.keys(now).some((k) => now[k] !== was[k]);
}

// Leaving the page (reload, close, navigate away) with typing that is not saved: the browser asks first.
// Typing on screen that is not saved: the sheet's fields, or the new-entry row or a row edited in place.
function unsavedTyping() {
  const sheet = $("sheet");
  return sheet.open ? sheetDirty() : !isMobile() && (newEntryPending() || inlineEditDirty());
}

window.addEventListener("beforeunload", (ev) => {
  if (!unsavedTyping()) return;
  ev.preventDefault();
  ev.returnValue = "";
});

// Before a duplicate takes the place of an unsaved new-entry row: "save" it first, "discard" it, or "" to
// cancel and keep it.
function askPendingEntry() {
  const dialog = $("dup-dialog");
  const payee = $("in-payee").value.trim() || "An entry";
  const amount = $("in-debit").value || $("in-credit").value;
  $("dup-what").textContent =
    payee + (amount ? " (" + amount + ")" : "") +
    " is in the new-entry row and has not been added. Save it before the duplicate takes its place?";
  dialog.returnValue = "";
  dialog.showModal();
  return new Promise((resolve) => dialog.addEventListener("close", () => resolve(dialog.returnValue), { once: true }));
}

// Copy an entry into the new-entry row, not saved until Add: dated today with the same status, or a week,
// two weeks or a month after the original (ahead: "week", "2weeks", "month") and Follow Up, a payment that has
// not happened yet.
async function duplicateEntry(entry, ahead = null) {
  if (!isMobile() && newEntryPending()) {
    const choice = await askPendingEntry();
    if (!choice) return; // Cancel: the unsaved entry stays
    if (choice === "save" && !(await addEntry())) return; // it failed the checks: leave it to fix
  }
  const date =
    ahead === "week" ? addDays(entry.date, 7)
    : ahead === "2weeks" ? addDays(entry.date, 14)
    : ahead === "month" ? nextMonth(entry.date)
    : todayString();
  const copy = { ...entry, date, status: ahead ? DEFAULT_STATUS : entry.status };
  if (isMobile()) return openSheet(null, copy, "sh-date");
  $("in-date").value = copy.date;
  $("in-payee").value = copy.payee;
  $("in-debit").value = centsToInput(copy.debit);
  $("in-credit").value = centsToInput(copy.credit);
  $("in-status").value = copy.status;
  $("in-notes").value = copy.notes;
  $("in-category").value = copy.category ?? "";
  $("in-date").focus(); // the date is what usually changes on a copy
}

// ── Phones ──────────────────────────────────────────────────────────────────
// Under 700px wide the register is a list of cards (style.css). A tap opens a card in a sheet to edit,
// + adds an entry, and a long press starts picking several cards.

const mobileQuery = matchMedia("(max-width: 700px)");
function isMobile() {
  return mobileQuery.matches;
}

function shortDate(date) {
  const [y, m, d] = date.split("-").map(Number);
  return new Date(y, m - 1, d).toLocaleDateString(undefined, { month: "short", day: "numeric" });
}

// One entry's row: the row as shown, or its fields while it is being edited in place.
function entryRow({ e, index, balance }) {
  const { today, changedIds, mobile } = rowContext;
  const tr = document.createElement("tr");
  tr.dataset.id = e.id;
  if (index % 2) tr.classList.add("alt"); // stripes by entry, so a checkpoint divider does not shift them
  if (changedIds.has(e.id)) tr.classList.add("cp-changed");
  if (e.date > today) tr.classList.add("future");
  else if (e.status === "F") tr.classList.add("due"); // dated today or earlier, not yet reconciled

  if (e.id === editingId) {
    tr.classList.add("editing");
    const actions = document.createElement("td");
    actions.className = "actions";
    actions.append(
      button("save", "Save", () => saveEdit(tr).catch(fail)),
      button("cancel", "Cancel", cancelEdit),
      button("delete", "Delete", () => deleteEntry(e).catch(fail))
    );
    const debitCell = inputCell("number", centsToInput(e.debit), { min: "0", step: "0.01", placeholder: "0.00" });
    const creditCell = inputCell("number", centsToInput(e.credit), { min: "0", step: "0.01", placeholder: "0.00" });
    pairAmounts(debitCell.firstChild, creditCell.firstChild);
    const payeeCell = inputCell("text", e.payee);
    const notesCell = inputCell("text", e.notes);
    notesCell.className = "notes";
    const categoryCell = inputCell("text", e.category ?? "", { placeholder: "Category" });
    categoryCell.className = "category";
    categoryCell.firstChild.setAttribute("list", "category-list");
    categoryCell.firstChild.autocomplete = "off";
    payeeCell.firstChild.setAttribute("list", "payee-list");
    notesCell.firstChild.setAttribute("list", "notes-list");
    payeeCell.firstChild.autocomplete = "off";
    wireTransferPayee(categoryCell.firstChild, payeeCell.firstChild, notesCell.firstChild);
    notesCell.firstChild.autocomplete = "off";
    wireAutofill(payeeCell.firstChild, debitCell.firstChild, creditCell.firstChild, notesCell.firstChild, categoryCell.firstChild, e.id);
    tr.append(
      inputCell("date", e.date),
      payeeCell,
      categoryCell,
      debitCell,
      creditCell,
      actions,
      statusCell(e.status),
      notesCell
    );
    tr.addEventListener("keydown", (ev) => {
      // Enter on a button presses that button (Save, Cancel, Delete), so the row leaves it alone.
      if (ev.key === "Enter" && !ev.target.closest("button")) saveEdit(tr).catch(fail);
      if (ev.key === "Escape") cancelEdit();
    });
  } else {
    tr.title = "Double-click to edit";
    tr.append(
      cell(mobile ? shortDate(e.date) : e.date, "date"),
      cell(e.payee, "payee" + (e.transfer ? " transfer" : "")),
      cell(e.category ?? "", "category"),
      cell(e.debit ? formatCents(e.debit) : "", "num debit"),
      cell(e.credit ? formatCents(e.credit) : "", "num credit"),
      cell(formatCents(balance), "num balance " + signClass(balance)),
      cell(e.status, "status"),
      cell(e.notes, "notes")
    );
    wireTouch(tr, e);
    tr.addEventListener("mousedown", (ev) => {
      if (ev.button !== 0 || isMobile()) return;
      selectRow(e.id, ev);
      // Dragging from here highlights every row between this one and the row under the pointer.
      drag = { anchor: e.id, base: ev.ctrlKey || ev.metaKey ? new Set(selectedIds) : null };
    });
    tr.addEventListener("mouseover", () => {
      if (drag) dragTo(e.id);
    });
    tr.addEventListener("contextmenu", (ev) => {
      ev.preventDefault();
      if (isMobile()) return startSelecting(e.id); // a long press on a phone
      // Right-click inside the highlight keeps it; anywhere else highlights just this row.
      if (!selectedIds.has(e.id)) selectRow(e.id);
      openRowMenu(selectedEntries(), ev.clientX, ev.clientY);
    });
    tr.addEventListener("dblclick", (ev) => {
      if (!isMobile()) startEdit(e.id, ev.target.closest("td")?.cellIndex);
    });
  }
  return tr;
}

// ── Rows on the page ────────────────────────────────────────────────────────
// A register of thousands of entries would put tens of thousands of elements on the page, and every change would
// lay them all out again (most of a second with 4,000 entries). Only the rows near the view are on the page, about
// a screen above and below; a spacer row above and below stands in for the rest, sized from row heights measured
// as rows are shown. The row being edited stays on the page wherever the view goes.

let rowItems = []; // every row the register shows, in order (render builds it)
let rowContext = {};
let painted = null; // { from, to }: the window of rowItems on the page
const rowHeights = new Map(); // item key -> measured height, for this layout (desktop or phone)
const kindHeights = new Map(); // kind -> average measured height, for rows not measured yet

function scroller() {
  return document.querySelector(".scroll");
}

function itemHeight(it) {
  return rowHeights.get(it.key) ?? kindHeights.get(it.kind) ?? (it.kind === "entry" ? (rowContext.mobile ? 58 : 31) : 26);
}

// The top of each item within the register's body, and the body's full height at the end.
function rowOffsets() {
  const o = new Array(rowItems.length + 1);
  o[0] = 0;
  for (let i = 0; i < rowItems.length; i++) o[i + 1] = o[i] + itemHeight(rowItems[i]);
  return o;
}

// Where the register's body starts inside the scrolling area.
function bodyTop() {
  const sc = scroller();
  return $("entries").getBoundingClientRect().top - sc.getBoundingClientRect().top + sc.scrollTop;
}

function spacerRow(height) {
  const tr = document.createElement("tr");
  tr.className = "spacer";
  tr.setAttribute("aria-hidden", "true");
  const td = document.createElement("td");
  td.colSpan = 8;
  td.style.height = height + "px";
  tr.append(td);
  return tr;
}

function itemRow(it) {
  if (it.kind === "entry") return entryRow(it);
  if (it.kind === "cp") return checkpointRow(it.r);
  if (it.kind === "today") return todayRow();
  return monthRow(it.date);
}

let paintedMobile = null;
let loadingShown = false; // showLoading's spinner is up

// Put the rows near the view on the page. force: rowItems changed (a render), so redraw even if the window holds.
function paintRows(force = false) {
  if (loadingShown && !force) return;
  loadingShown = false;
  const tbody = $("entries");
  const sc = scroller();
  if (paintedMobile !== rowContext.mobile) {
    rowHeights.clear();
    kindHeights.clear();
    paintedMobile = rowContext.mobile;
  }
  let offsets = rowOffsets();
  const top = sc.scrollTop - bodyTop();
  const view = sc.clientHeight || innerHeight;
  const firstAt = (y) => {
    let lo = 0, hi = rowItems.length; // first item whose bottom is below y
    while (lo < hi) {
      const mid = (lo + hi) >> 1;
      if (offsets[mid + 1] <= y) lo = mid + 1;
      else hi = mid;
    }
    return lo;
  };
  const seeFrom = firstAt(top);
  const seeTo = Math.min(rowItems.length, firstAt(top + view) + 1);
  if (!force && painted && painted.from <= seeFrom && seeTo <= painted.to) return;
  const from = firstAt(top - view);
  const to = Math.min(rowItems.length, firstAt(top + 2 * view) + 1);

  // Keep what is in view still: note where a row in view sits now, and put it back there after redrawing.
  const anchor = [...tbody.rows].find((tr) => tr.dataset.id && tr.getBoundingClientRect().bottom > sc.getBoundingClientRect().top + 1);
  const anchorId = anchor?.dataset.id;
  const anchorTop = anchor?.getBoundingClientRect().top;

  const editIndex = editingId ? rowItems.findIndex((it) => it.key === editingId) : -1;
  const ranges = [[from, to]];
  if (editIndex !== -1 && (editIndex < from || editIndex >= to)) ranges.push([editIndex, editIndex + 1]);
  ranges.sort((a, b) => a[0] - b[0]);
  // The row being edited is the same element from paint to paint, so what is typed in it stays (a render, which
  // rebuilds it from the entry, is the exception).
  const keep = force ? null : tbody.querySelector("tr.editing");
  const rows = [];
  let at = 0;
  for (const [a, b] of ranges) {
    if (a > at) rows.push(spacerRow(offsets[a] - offsets[at]));
    for (let i = a; i < b; i++) {
      const tr = keep && rowItems[i].key === keep.dataset.id ? keep : itemRow(rowItems[i]);
      tr.dataset.item = i;
      rows.push(tr);
    }
    at = b;
  }
  if (at < rowItems.length) rows.push(spacerRow(offsets[rowItems.length] - offsets[at]));
  tbody.replaceChildren(...rows);
  painted = { from, to };
  applySelection();

  // Measure what was drawn, so the spacers and the next window line up with the real rows.
  const sums = new Map();
  for (const tr of tbody.rows) {
    if (!tr.dataset.item) continue;
    const it = rowItems[tr.dataset.item];
    const h = tr.getBoundingClientRect().height;
    rowHeights.set(it.key, h);
    const s = sums.get(it.kind) ?? [0, 0];
    sums.set(it.kind, [s[0] + h, s[1] + 1]);
  }
  for (const [k, [sum, n]] of sums) kindHeights.set(k, sum / n);
  offsets = rowOffsets();
  const spacers = [...tbody.querySelectorAll(":scope > tr.spacer")];
  // Resize the spacers to the measured heights.
  let i = 0;
  at = 0;
  for (const [a, b] of ranges) {
    if (a > at) spacers[i++].firstChild.style.height = offsets[a] - offsets[at] + "px";
    at = b;
  }
  if (at < rowItems.length) spacers[i].firstChild.style.height = offsets[rowItems.length] - offsets[at] + "px";

  if (anchorId && !force) {
    const again = tbody.querySelector(`tr[data-id="${anchorId}"]`);
    if (again) sc.scrollTop += again.getBoundingClientRect().top - anchorTop;
  }
}

let paintQueued = false;
function queuePaint() {
  if (paintQueued) return;
  paintQueued = true;
  requestAnimationFrame(() => {
    paintQueued = false;
    if (account) paintRows();
  });
}

// Scroll so an entry's row (or any row of the register, by index) is in view, putting it on the page first.
// block: as scrollIntoView's (center, nearest, end).
function revealItem(index, block = "nearest") {
  if (index < 0 || index >= rowItems.length) return;
  const sc = scroller();
  const offsets = rowOffsets();
  const y = bodyTop() + offsets[index];
  const h = offsets[index + 1] - offsets[index];
  if (block === "center") sc.scrollTop = y - (sc.clientHeight - h) / 2;
  else if (block === "end") sc.scrollTop = y + h - sc.clientHeight;
  else if (y < sc.scrollTop || y + h > sc.scrollTop + sc.clientHeight) sc.scrollTop = y < sc.scrollTop ? y : y + h - sc.clientHeight;
  paintRows();
  // The real row may differ from the estimate it was scrolled to; settle on the row itself.
  $("entries").querySelector(`tr[data-item="${index}"]`)?.scrollIntoView({ block });
  paintRows();
}

function revealEntry(id, block = "nearest") {
  revealItem(rowItems.findIndex((it) => it.key === id), block);
}

// The register while another account loads: its name, and a small spinner in place of the rows. The spinner
// fades in after a moment, so a quick switch shows only the old rows going.
function showLoading() {
  showTitle();
  // The old account's figures go with its rows.
  // A no-break space holds each line's height, so the header and status bar do not jump.
  for (const el of [$("current-balance"), $("future-balance"), $("status-text")]) el.textContent = "\u00a0";
  $("status-text").classList.remove("has-due");
  $("status-checkpoint").hidden = true;
  const tr = document.createElement("tr");
  tr.className = "loading";
  const td = document.createElement("td");
  td.colSpan = 8;
  td.innerHTML = '<span class="spinner" role="status" aria-label="Loading"></span>';
  tr.append(td);
  rowItems = []; // the old account's rows are gone; render puts the new ones in
  loadingShown = true; // and scrolling paints nothing until it does
  $("entries").replaceChildren(tr);
  painted = null;
  // Let the browser draw this before the work of loading starts.
  return new Promise((resolve) => requestAnimationFrame(() => setTimeout(resolve)));
}

function todayRow() {
  const tr = document.createElement("tr");
  tr.className = "today-line";
  const td = document.createElement("td");
  td.colSpan = 8;
  const day = new Date().toLocaleDateString(undefined, { weekday: "short", month: "short", day: "numeric" });
  td.textContent = `Today · ${day} · upcoming below`;
  tr.append(td);
  return tr;
}

function monthRow(date) {
  const [y, m] = date.split("-").map(Number);
  const tr = document.createElement("tr");
  tr.className = "month";
  const td = document.createElement("td");
  td.colSpan = 8;
  td.textContent = new Date(y, m - 1, 1).toLocaleDateString(undefined, { month: "long", year: "numeric" });
  tr.append(td);
  return tr;
}

// Picking several cards: a long press starts it, taps add or remove cards, Done or an action ends it.
let selecting = false;
let longPressAt = 0;
let pressTimer = null;

function startSelecting(id) {
  longPressAt = Date.now();
  if (!selecting) {
    selecting = true;
    selectOnly(id);
  } else {
    selectedIds.add(id);
    selectedId = id;
  }
  showSelection(false);
  showSelectBar();
}

function stopSelecting() {
  selecting = false;
  selectOnly(selectedId);
  showSelection(false);
  showSelectBar();
}

function toggleSelected(id) {
  if (selectedIds.has(id)) selectedIds.delete(id);
  else selectedIds.add(id);
  if (!selectedIds.size) return stopSelecting();
  selectedId = selectedIds.has(id) ? id : [...selectedIds].pop();
  showSelection(false);
  showSelectBar();
}

function showSelectBar() {
  document.body.classList.toggle("selecting", selecting);
  $("select-bar").hidden = !selecting;
  $("select-count").textContent = `${selectedIds.size} selected`;
}

// A sideways swipe on a card flips it between F and R, in either direction. As the card slides, a panel under it
// shows in the uncovered space what letting go will do (✓ Reconciled or Follow Up): pale short of the threshold,
// full colour past it (a third of the card, at most 120px), with a short vibration where the phone has one.
// Letting go past it sets the status; either way the card slides back into place.
// Vertical moves stay scrolling (touch-action: pan-y in style.css).
let swipe = null; // { x, y, active, ready } for the touch in progress
const STATUS_LABEL = { R: "✓ Reconciled", F: "Follow Up" };

// One panel serves every card: it sits behind the card being swiped, at that card's place on screen.
function swipePanel() {
  let panel = $("swipe-panel");
  if (!panel) {
    panel = document.createElement("div");
    panel.id = "swipe-panel";
    panel.append(document.createElement("span"));
    document.body.append(panel);
  }
  return panel;
}

function showSwipePanel(tr, next) {
  const panel = swipePanel();
  const box = tr.getBoundingClientRect();
  Object.assign(panel.style, { top: box.top + "px", left: box.left + "px", width: box.width + "px", height: box.height + "px" });
  panel.className = "to-" + next;
  panel.firstChild.textContent = STATUS_LABEL[next];
  panel.hidden = false;
}

function moveSwipe(tr, dx, ready) {
  tr.style.transform = `translateX(${dx}px)`;
  const panel = swipePanel();
  panel.classList.toggle("from-left", dx > 0); // the label sits on the side the card has uncovered
  panel.classList.toggle("ready", ready);
}

// Slide the card home, then put everything back. done runs once it is in place.
function endSwipe(tr, done = () => {}) {
  tr.style.transition = "transform 0.18s ease-out";
  tr.style.transform = "";
  setTimeout(() => {
    tr.style.transition = "";
    tr.classList.remove("swiping");
    tr.querySelector("td.status").textContent = tr.dataset.status;
    const panel = $("swipe-panel");
    if (panel) panel.hidden = true;
    done();
  }, 190);
}

function wireTouch(tr, e) {
  tr.dataset.status = e.status;
  const next = e.status === "R" ? "F" : "R";
  tr.addEventListener(
    "touchstart",
    (ev) => {
      clearTimeout(pressTimer);
      pressTimer = setTimeout(() => startSelecting(e.id), 500);
      const t = ev.touches[0];
      swipe = ev.touches.length === 1 && !selecting ? { x: t.clientX, y: t.clientY, active: false, ready: false } : null;
    },
    { passive: true }
  );
  tr.addEventListener(
    "touchmove",
    (ev) => {
      clearTimeout(pressTimer);
      if (!swipe) return;
      const t = ev.touches[0];
      const dx = t.clientX - swipe.x;
      const dy = t.clientY - swipe.y;
      if (!swipe.active) {
        if (Math.abs(dy) > 10 && Math.abs(dy) >= Math.abs(dx)) return void (swipe = null); // scrolling
        if (Math.abs(dx) < 12) return;
        swipe.active = true;
        tr.classList.add("swiping");
        showSwipePanel(tr, next);
      }
      const ready = Math.abs(dx) > Math.min(120, tr.offsetWidth / 3);
      if (ready && !swipe.ready) navigator.vibrate?.(15);
      swipe.ready = ready;
      moveSwipe(tr, dx, ready);
      tr.querySelector("td.status").textContent = ready ? next : e.status;
    },
    { passive: true }
  );
  tr.addEventListener(
    "touchend",
    () => {
      clearTimeout(pressTimer);
      if (!swipe?.active) return void (swipe = null);
      const set = swipe.ready;
      swipe = null;
      longPressAt = Date.now(); // the tap check below ignores the click a swipe can leave behind
      if (set) tr.dataset.status = next; // the chip keeps the new letter as the card slides home
      endSwipe(tr, () => {
        if (set) setStatus([e], next).then(() => flashStatus(`${e.payee}: ${STATUS_LABEL[next].replace("✓ ", "")}`)).catch(fail);
      });
    },
    { passive: true }
  );
  tr.addEventListener(
    "touchcancel",
    () => {
      clearTimeout(pressTimer);
      swipe = null;
      endSwipe(tr);
    },
    { passive: true }
  );
  tr.addEventListener("click", () => {
    if (!isMobile() || Date.now() - longPressAt < 800) return; // the tap that ended a long press
    if (selecting) return toggleSelected(e.id);
    openSheet(e);
  });
}

// The sheet: one form for adding and editing on a phone. One Amount with a Debit/Credit switch stands in for
// the two columns; sheetDebit and sheetCredit let it share readRow, validate and autofill with the table.
let sheetEntry = null; // the entry being edited; null when adding
let sheetStart = ""; // the fields as the sheet opened, to tell whether anything changed
let sheetCopy = false; // a duplicate: not saved anywhere yet, so leaving loses it even unchanged
let sheetType = "debit";
let sheetStatus = DEFAULT_STATUS;

function setSegment(id, value) {
  for (const b of $(id).children) b.classList.toggle("on", b.value === value);
}

function setSheetType(type) {
  sheetType = type;
  setSegment("sh-type", type);
}

function setSheetStatus(status) {
  sheetStatus = status;
  setSegment("sh-status", status);
}

const sheetAmount = (type) => ({
  get value() {
    return sheetType === type ? $("sh-amount").value : "";
  },
  set value(v) {
    if (!v) return;
    $("sh-amount").value = v;
    setSheetType(type);
  },
  focus() {
    $("sh-amount").focus();
  },
});
const sheetDebit = sheetAmount("debit");
const sheetCredit = sheetAmount("credit");

function sheetInputs() {
  return {
    date: $("sh-date"),
    payee: $("sh-payee"),
    category: $("sh-category"),
    debit: sheetDebit,
    credit: sheetCredit,
    status: { value: sheetStatus },
    notes: $("sh-notes"),
  };
}

// entry: the one being edited, or null to add. values: what the fields start with. focusId: the field to type in.
function openSheet(entry, values = entry, focusId = null) {
  const sheet = $("sheet");
  if (sheet.open) sheet.close();
  closeRowMenu();
  sheetEntry = entry;
  $("sheet-title").textContent = entry ? "Edit transaction" : "New transaction";
  $("sh-date").value = values?.date ?? todayString();
  $("sh-payee").value = values?.payee ?? "";
  $("sh-category").value = values?.category ?? "";
  $("sh-notes").value = values?.notes ?? "";
  $("sh-amount").value = values?.credit ? centsToInput(values.credit) : values?.debit ? centsToInput(values.debit) : "";
  setSheetType(values?.credit ? "credit" : "debit");
  setSheetStatus(values?.status ?? DEFAULT_STATUS);
  $("sh-category").dispatchEvent(new Event("input")); // a transfer's payee suggests accounts
  $("sh-actions").hidden = !entry;
  $("sh-move-list").hidden = true;
  const others = accounts.filter((a) => a !== account);
  $("sh-move").disabled = !entry || entry.transfer || !others.length; // transfers stay tied to their twin
  sheet.showModal();
  sheetStart = sheetSnapshot();
  sheetCopy = !entry && !!values;
  if (focusId) $(focusId).focus();
}

function sheetSnapshot() {
  const ids = ["sh-date", "sh-payee", "sh-category", "sh-notes", "sh-amount"];
  return JSON.stringify([...ids.map((id) => $(id).value), sheetDebit.value, sheetCredit.value, sheetStatus]);
}

function sheetDirty() {
  return sheetCopy || sheetSnapshot() !== sheetStart;
}

// Leave the sheet (back arrow, backdrop, Escape or the phone's back), asking first when that would lose a new
// entry, a duplicate or an edit. Resolves true once the sheet is closed, false when the person keeps editing.
async function leaveSheet() {
  const sheet = $("sheet");
  if (!sheet.open) return true;
  if (!sheetDirty()) {
    sheet.close();
    return true;
  }
  const dialog = $("discard-dialog");
  $("discard-what").textContent = sheetEntry
    ? "Your changes to this transaction have not been saved."
    : sheetCopy
      ? "This duplicate has not been saved yet."
      : "This new transaction has not been saved yet.";
  dialog.returnValue = "";
  dialog.showModal();
  const choice = await new Promise((resolve) =>
    dialog.addEventListener("close", () => resolve(dialog.returnValue), { once: true })
  );
  if (choice === "discard") {
    sheet.close();
    return true;
  }
  if (choice === "save") {
    await saveSheet();
    return !sheet.open;
  }
  return false;
}

async function saveSheet() {
  const inputs = sheetInputs();
  const saved = sheetEntry ? await updateFrom(sheetEntry.id, inputs) : await addFrom(inputs);
  if (!saved) return;
  $("sheet").close();
  render();
}

function sheetMoveList() {
  const list = $("sh-move-list");
  list.replaceChildren(
    ...accounts
      .filter((a) => a !== account)
      .map((a) => {
        const b = document.createElement("button");
        b.type = "button";
        b.textContent = a.name;
        b.addEventListener("click", () => {
          const e = sheetEntry;
          $("sheet").close();
          moveEntries([e], a).catch(fail);
        });
        return b;
      })
  );
  list.hidden = !list.hidden;
}

for (const b of $("sh-type").children) b.addEventListener("click", () => setSheetType(b.value));
for (const b of $("sh-status").children) b.addEventListener("click", () => setSheetStatus(b.value));
wireAutofill($("sh-payee"), sheetDebit, sheetCredit, $("sh-notes"), $("sh-category"), () => sheetEntry?.id);
wireTransferPayee($("sh-category"), $("sh-payee"), $("sh-notes"));
$("sheet-form").addEventListener("submit", (ev) => {
  ev.preventDefault();
  saveSheet().catch(fail);
});
$("sh-cancel").addEventListener("click", () => leaveSheet().catch(fail));
$("sheet").addEventListener("click", (ev) => {
  if (ev.target === $("sheet")) leaveSheet().catch(fail); // a tap on the backdrop
});
// Escape, or the phone's back gesture, asks the same way instead of closing at once.
// Chrome lets a page stop that close only after a tap or key since the sheet opened; when it cannot be stopped,
// the sheet opens again with its fields as they were and asks.
$("sheet").addEventListener("cancel", (ev) => {
  if (ev.cancelable) {
    ev.preventDefault();
    return void leaveSheet().catch(fail);
  }
  if (!sheetDirty()) return;
  $("sheet").addEventListener(
    "close",
    () => {
      $("sheet").showModal();
      leaveSheet().catch(fail);
    },
    { once: true }
  );
});
// Duplicating from an edited entry copies the saved one, so unsaved edits are asked about first.
const duplicateFromSheet = async (ahead) => {
  const e = sheetEntry;
  if (await leaveSheet()) await duplicateEntry(e, ahead);
};
$("sh-duplicate").addEventListener("click", () => duplicateFromSheet().catch(fail));
$("sh-next-month").addEventListener("click", () => duplicateFromSheet("month").catch(fail));
$("sh-move").addEventListener("click", sheetMoveList);
$("sh-delete").addEventListener("click", () => {
  const e = sheetEntry;
  $("sheet").close();
  deleteEntry(e).catch(fail);
});
$("fab").addEventListener("click", () => openSheet(null, null, "sh-payee"));
$("select-actions").addEventListener("click", (ev) => {
  ev.stopPropagation();
  openRowMenu(selectedEntries(), 0, innerHeight);
});
$("select-done").addEventListener("click", stopSelecting);
mobileQuery.addEventListener("change", () => {
  editingId = null;
  selecting = false;
  if ($("sheet").open) $("sheet").close();
  closeRowMenu();
  if (account) render();
});

// ── Right-click menu on a row ───────────────────────────────────────────────

function closeRowMenu() {
  $("row-menu").hidden = true;
  $("settings-menu").hidden = true;
  $("account-menu").hidden = true;
}

// list: the highlighted entries the menu acts on. Duplicate works on one row only and is greyed out for several.
function openRowMenu(list, x, y) {
  const menu = $("row-menu");
  const item = (label, action, extra = "") => {
    const li = document.createElement("li");
    li.className = "item " + extra;
    li.textContent = label;
    li.setAttribute("role", "menuitem");
    if (extra.includes("disabled")) li.setAttribute("aria-disabled", "true");
    li.addEventListener("click", (ev) => {
      ev.stopPropagation();
      if (extra.includes("disabled")) return;
      closeRowMenu();
      action();
      if (selecting) stopSelecting();
    });
    return li;
  };
  const all = (status) => list.every((e) => e.status === status);
  const many = list.length > 1;
  const divider = () => {
    const li = document.createElement("li");
    li.className = "divider";
    li.setAttribute("role", "separator");
    return li;
  };

  // A menu item that opens a flyout of further items.
  const flyout = (label, items) => {
    const li = document.createElement("li");
    li.className = "item has-sub";
    li.textContent = label;
    li.setAttribute("role", "menuitem");
    li.setAttribute("aria-haspopup", "true");
    const sub = document.createElement("ul");
    sub.className = "submenu";
    sub.setAttribute("role", "menu");
    sub.append(...items);
    li.append(sub);
    return li;
  };

  const markAs = flyout("Mark as", [
    item("Reconciled", () => setStatus(list, "R").catch(fail), all("R") ? "current" : ""),
    item("Follow Up", () => setStatus(list, "F").catch(fail), all("F") ? "current" : ""),
  ]);

  const copy = flyout(many ? `Copy ${list.length} rows as` : "Copy as", [
    item("Text", () => copyEntries(list, "text").catch(fail)),
    item("Text (w/Header)", () => copyEntries(list, "text", true).catch(fail)),
    item("CSV", () => copyEntries(list, "csv").catch(fail)),
    item("CSV (w/Header)", () => copyEntries(list, "csv", true).catch(fail)),
  ]);

  // A copy in the new-entry row, dated today or after the original (each date reads after "Duplicate").
  const duplicate = many
    ? item("Duplicate", () => {}, "disabled")
    : flyout("Duplicate", [
        item("Today", () => duplicateEntry(list[0]).catch(fail)),
        item("Next Week", () => duplicateEntry(list[0], "week").catch(fail)),
        item("In Two Weeks", () => duplicateEntry(list[0], "2weeks").catch(fail)),
        item("Next Month", () => duplicateEntry(list[0], "month").catch(fail)),
      ]);

  // Transfers stay put: each is tied to its twin in the account it names.
  const others = activeAccounts().filter((a) => a !== account);
  const moveLabel = many ? `Move ${list.length} Transactions` : "Move Transaction";
  const moveTo =
    others.length && !list.some((e) => e.transfer)
      ? flyout(moveLabel, others.map((a) => item(a.name, () => moveEntries(list, a).catch(fail))))
      : item(moveLabel, () => {}, "disabled");

  menu.replaceChildren(
    copy,
    duplicate,
    item("Move up", () => moveEntry(list[0], -1).catch(fail), many || !sameDateNeighbor(list[0], -1) ? "disabled" : ""),
    item("Move down", () => moveEntry(list[0], 1).catch(fail), many || !sameDateNeighbor(list[0], 1) ? "disabled" : ""),
    divider(),
    moveTo,
    item(many ? `Delete ${list.length} transactions` : "Delete", () => deleteEntries(list).catch(fail), "danger"),
    divider(),
    item("Checkpoint here", () => addCheckpoint(list[0]).catch(fail), many ? "disabled" : ""),
    markAs
  );

  // Keep the menu, and its flyout, inside the window.
  menu.hidden = false;
  const w = menu.offsetWidth;
  const h = menu.offsetHeight;
  menu.style.left = Math.min(x, innerWidth - w - 4) + "px";
  menu.style.top = Math.min(y, innerHeight - h - 4) + "px";
  menu.classList.toggle("flip", x + w * 2 > innerWidth);
}

document.addEventListener("click", closeRowMenu);

// A click or tap away from an open menu only closes it: the row under the pointer is not selected, opened or
// edited, and a long press or swipe that starts there does nothing either.
const MENU_PARTS = ".menu, #settings, #account-button";
let dismissing = false;
let dismissUntil = 0; // the second press of a double-click belongs to the same gesture
document.addEventListener(
  "pointerdown",
  (ev) => {
    if (dismissing && Date.now() < dismissUntil) return void ev.stopImmediatePropagation();
    const open = ["row-menu", "settings-menu", "account-menu"].some((id) => !$(id).hidden);
    dismissing = open && !ev.target.closest?.(MENU_PARTS);
    if (!dismissing) return;
    dismissUntil = Date.now() + 500;
    closeRowMenu();
    ev.stopImmediatePropagation();
  },
  true
);
for (const type of ["mousedown", "touchstart", "touchmove", "touchend", "click", "dblclick", "contextmenu"]) {
  document.addEventListener(
    type,
    (ev) => {
      if (!dismissing) return;
      ev.stopImmediatePropagation();
      if (type === "click" || type === "dblclick" || type === "mousedown") ev.preventDefault();
    },
    { capture: true, passive: false }
  );
}
document.addEventListener("contextmenu", (ev) => {
  if (!ev.target.closest("#entries tr:not(.editing)")) closeRowMenu();
});
window.addEventListener("blur", closeRowMenu);
// Only a width change moves the menus out of place; a phone's address bar hiding changes the height alone.
let menuWidth = innerWidth;
window.addEventListener("resize", () => {
  if (innerWidth === menuWidth) return;
  menuWidth = innerWidth;
  closeRowMenu();
});

function fail(err) {
  console.error(err);
  alert("Vanilla Register could not reach browser storage: " + (err && err.message ? err.message : err));
}

// Arrow keys move the highlight and Enter edits it, unless the keys are going to a field.
document.addEventListener("keydown", (ev) => {
  if (ev.key === "Escape" && !($("row-menu").hidden && $("settings-menu").hidden && $("account-menu").hidden)) {
    closeRowMenu();
    return;
  }
  if (editingId || isMobile() || ev.target.closest("input, select, textarea, button, dialog")) return;
  const sel = entries.find((e) => e.id === selectedId);
  if (ev.altKey && (ev.key === "ArrowUp" || ev.key === "ArrowDown")) {
    if (sel && selectedIds.size === 1) moveEntry(sel, ev.key === "ArrowUp" ? -1 : 1).catch(fail);
  } else if (ev.key === "ArrowDown") moveSelection(1, ev.shiftKey);
  else if (ev.key === "ArrowUp") moveSelection(-1, ev.shiftKey);
  else if (ev.key === "Enter" && selectedId) startEdit(selectedId);
  else return;
  ev.preventDefault();
});

setIcon($("add"), "save", "Add");

// ── Settings ────────────────────────────────────────────────────────────────

setIcon($("settings"), "settings", "Settings");
$("settings").addEventListener("click", (ev) => {
  ev.stopPropagation();
  const menu = $("settings-menu");
  const open = menu.hidden;
  closeRowMenu();
  if (!open) return;
  menu.hidden = false;
  const r = $("settings").getBoundingClientRect();
  menu.style.left = Math.min(r.left, innerWidth - menu.offsetWidth - 4) + "px";
  menu.style.top = r.bottom + 4 + "px";
});
$("settings-menu").addEventListener("click", (ev) => ev.stopPropagation());
$("menu-export").addEventListener("click", () => {
  closeRowMenu();
  exportRegister().catch(fail);
});
$("account-button").addEventListener("click", (ev) => {
  ev.stopPropagation();
  const open = $("account-menu").hidden;
  closeRowMenu();
  if (open) openAccountMenu().catch(fail);
});
$("account-menu").addEventListener("click", (ev) => ev.stopPropagation());
$("empty-new").addEventListener("click", () => newAccount().catch(fail));
$("menu-import").addEventListener("click", () => {
  closeRowMenu();
  $("import-file").value = "";
  $("import-file").click();
});
$("import-file").addEventListener("change", () => {
  const file = $("import-file").files[0];
  if (file) importRegister(file).catch(fail);
});
// Dark mode: off until it is turned on in the menu; the choice is kept in this browser.
const THEME_KEY = "vanilla-register.theme";
function chosenTheme() {
  try {
    return localStorage.getItem(THEME_KEY);
  } catch {
    return null;
  }
}
function applyTheme() {
  const dark = chosenTheme() === "dark";
  document.documentElement.dataset.theme = dark ? "dark" : "light";
  $("menu-dark").classList.toggle("current", dark);
  $("menu-dark").setAttribute("aria-checked", String(dark));
  document.querySelector('meta[name="theme-color"]').content = getComputedStyle(document.documentElement).getPropertyValue("--page").trim();
}
applyTheme();
addEventListener("storage", (ev) => ev.key === THEME_KEY && applyTheme()); // another tab switched it
$("menu-dark").addEventListener("click", () => {
  closeRowMenu();
  const dark = document.documentElement.dataset.theme !== "dark";
  try {
    localStorage.setItem(THEME_KEY, dark ? "dark" : "light");
  } catch {}
  applyTheme();
});

// ── Statistics ──────────────────────────────────────────────────────────────

function formatBytes(n) {
  if (n < 1000) return `${n} bytes`;
  const [size, unit] = n < 999500 ? [n / 1000, "KB"] : [n / 1e6, "MB"];
  return `${size.toLocaleString(undefined, { maximumFractionDigits: size < 10 ? 1 : 0 })} ${unit}`;
}

// Totals across every account, archived ones included.
async function showStatistics() {
  const [all, cps, hist] = await readStores();
  const count = (n) => n.toLocaleString();
  const day = (iso) => {
    const [y, m, d] = iso.split("-").map(Number);
    return new Date(y, m - 1, d).toLocaleDateString(undefined, { year: "numeric", month: "short", day: "numeric" });
  };
  const archived = accounts.filter((a) => a.archived).length;
  const dates = all.map((e) => e.date).sort();
  // The browser's own storage figure covers every app on this site, so this measures the register's records instead.
  const size = new Blob([JSON.stringify({ accounts, entries: all, checkpoints: cps, history: hist })]).size;
  const rows = [
    ["Total accounts", count(accounts.length) + (archived ? ` (${count(archived)} archived)` : "")],
    ["Total transactions", count(all.length)],
    ["Not reconciled", count(all.filter((e) => normalStatus(e.status) !== "R").length)],
    ["First transaction", dates.length ? day(dates[0]) : "None"],
    ["Last transaction", dates.length ? day(dates.at(-1)) : "None"],
    ["Checkpoints", count(cps.length)],
    ["Total storage size", formatBytes(size)],
  ];
  $("statistics-list").replaceChildren(
    ...rows.flatMap(([label, value]) => {
      const dt = document.createElement("dt");
      const dd = document.createElement("dd");
      dt.textContent = label;
      dd.textContent = value;
      return [dt, dd];
    })
  );
  $("statistics").showModal();
}

$("menu-statistics").addEventListener("click", () => {
  closeRowMenu();
  showStatistics().catch(fail);
});
$("statistics").addEventListener("click", (ev) => {
  if (ev.target === $("statistics")) $("statistics").close();
});

$("menu-about").addEventListener("click", () => {
  closeRowMenu();
  $("about-version").textContent = APP_VERSION;
  $("about").showModal();
});
// A click on the backdrop, outside the box, closes it.
$("about").addEventListener("click", (ev) => {
  if (ev.target === $("about")) $("about").close();
});
// A click inside the menu that is not on an action (Mark as, a divider) leaves it open.
$("row-menu").addEventListener("click", (ev) => ev.stopPropagation());
setIcon($("reset"), "cancel", "Clear");
$("reset").addEventListener("click", () => resetNewEntry());
pairAmounts($("in-debit"), $("in-credit"));
wireAutofill($("in-payee"), $("in-debit"), $("in-credit"), $("in-notes"), $("in-category"));
wireTransferPayee($("in-category"), $("in-payee"), $("in-notes"));
document.querySelector(".scroll").addEventListener("scroll", () => {
  closeRowMenu();
  queuePaint();
});
window.addEventListener("resize", queuePaint);
$("add").addEventListener("click", () => addEntry().catch(fail));
$("new-entry").addEventListener("keydown", (ev) => {
  // Enter on a button presses that button (Add, Clear), so the row leaves it alone.
  if (ev.key === "Enter" && !ev.target.closest("button")) addEntry().catch(fail);
});
$("in-date").value = todayString();

// The date fields hide their calendar icon to fit the Date column, so a click opens the picker.
document.addEventListener("click", (ev) => {
  const input = ev.target.closest?.('td input[type="date"]');
  if (input && input.showPicker) {
    try {
      input.showPicker();
    } catch {
      // Not allowed here (no user gesture, or cross-origin frame); typing the date still works.
    }
  }
});

// Ask the browser not to clear this data under storage pressure.
if (navigator.storage && navigator.storage.persist) navigator.storage.persist();


start().catch(fail);

// Offline support for the installed app (sw.js). Not on file:// pages, where browsers have no service workers.
// ── Updates ─────────────────────────────────────────────────────────────────
// A fresh page load gets a new release at once (sw.js asks the network first), but an app left open, or a phone app
// brought back from the background, keeps the code it loaded. So on opening and on every return to the page, the
// app asks for app.js again and compares its version. A different one reloads the page when nothing would be lost;
// otherwise a button in the status bar does it when they are ready.

const UPDATE_KEY = "vanilla-register.update"; // the version this tab last reloaded for
const UPDATE_EVERY = 60 * 1000; // at most one check a minute
let updateCheckedAt = 0;
let updateVersion = null; // the newer version found, once one is

async function checkForUpdate() {
  if (location.protocol === "file:" || updateVersion || Date.now() - updateCheckedAt < UPDATE_EVERY) return;
  updateCheckedAt = Date.now();
  let text;
  try {
    const res = await fetch("app.js", { cache: "no-cache" });
    if (!res.ok) return;
    text = await res.text();
  } catch {
    return; // offline: the next return to the page asks again
  }
  const version = text.match(/const APP_VERSION = "([^"]+)"/)?.[1];
  if (!version || version === APP_VERSION) return;
  updateVersion = version;
  applyUpdate();
}

// What holds a reload back: "typing" (something unsaved on screen, a dialog or a name being edited), "sync" (a
// sync in flight or about to start; returning to the page starts one), or "" for nothing.
function reloadHeldBy() {
  if (unsavedTyping() || editingId || $("title-input") || document.querySelector("dialog[open]")) return "typing";
  if (typeof syncRunning !== "undefined" && (syncRunning || syncTimer)) return "sync";
  return "";
}

function applyUpdate() {
  if (!updateVersion) return;
  // A reload that came back on the old code (a slow network served the saved copy) does not reload again.
  const tried = sessionStorage.getItem(UPDATE_KEY) === updateVersion;
  const held = tried ? "tried" : reloadHeldBy();
  if (!held) {
    sessionStorage.setItem(UPDATE_KEY, updateVersion);
    location.reload();
    return;
  }
  if (held === "sync") setTimeout(applyUpdate, 1000); // a sync takes a moment; reload once it is done
  else $("status-update").hidden = false;
}

$("status-update").addEventListener("click", () => {
  if (unsavedTyping() && !confirm("Reload for the new version? What you have typed and not saved will be lost.")) return;
  sessionStorage.setItem(UPDATE_KEY, updateVersion);
  location.reload();
});

document.addEventListener("visibilitychange", () => {
  if (document.hidden) return;
  if (updateVersion) applyUpdate();
  else checkForUpdate();
});
// A page restored from the browser's back/forward cache is a resume too.
window.addEventListener("pageshow", (ev) => {
  if (ev.persisted) checkForUpdate();
});

if ("serviceWorker" in navigator && location.protocol !== "file:") {
  navigator.serviceWorker.register("sw.js").catch((err) => console.warn("Offline support unavailable:", err));
}
