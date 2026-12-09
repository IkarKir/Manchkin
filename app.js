import { initializeApp } from "https://www.gstatic.com/firebasejs/10.12.2/firebase-app.js";
import {
  getFirestore, doc, setDoc, getDoc, updateDoc, onSnapshot,
  runTransaction, deleteField, serverTimestamp
} from "https://www.gstatic.com/firebasejs/10.12.2/firebase-firestore.js";

const APP_VERSION = "5.1.9";
const HISTORY_LIMIT = 200;

const firebaseConfig = {
  apiKey: "AIzaSyCJwVfpD4pk5UXSFg4mw_FExsWZ3Z_2tnA",
  authDomain: "manchkin-live.firebaseapp.com",
  projectId: "manchkin-live",
  storageBucket: "manchkin-live.firebasestorage.app",
  messagingSenderId: "466890864294",
  appId: "1:466890864294:web:0ee9fddd21b62ff2c66667"
};

const app = initializeApp(firebaseConfig);
const db = getFirestore(app);

// --- CONSTANTS ---
const HOST_OFFLINE_TIMEOUT_MS = 90000;
const PRESENCE_INTERVAL_MS = 20000;
const BATTLE_WIN_TIMER_MS = 15000;

const RACES = [
  { id: "Людина", icon: "game-icons:person", color: "text-slate-300" },
  { id: "Ельф", icon: "game-icons:elf-ear", color: "text-emerald-400" },
  { id: "Дварф", icon: "game-icons:dwarf-helmet", color: "text-amber-400" },
  { id: "Дрібнолюдник", icon: "game-icons:footsteps", color: "text-lime-400" },
  { id: "Орк", icon: "game-icons:orc-head", color: "text-green-500", exp: 2 }
];

const CLASSES = [
  { id: "Воїн", icon: "game-icons:crossed-swords", color: "text-rose-400" },
  { id: "Чаклун", icon: "game-icons:wizard-staff", color: "text-sky-400" },
  { id: "Злодій", icon: "game-icons:hooded-figure", color: "text-purple-400" },
  { id: "Клірик", icon: "game-icons:holy-symbol", color: "text-amber-300" }
];

const AVATARS = [
  "game-icons:wolf-head", "game-icons:rat", "game-icons:ghost", "game-icons:spectre",
  "game-icons:vampire-dracula", "game-icons:viking-helmet", "game-icons:pirate-skull",
  "game-icons:spell-book", "game-icons:treasure-map", "game-icons:castle",
  "game-icons:beer-stein", "game-icons:campfire", "game-icons:crowned-skull",
  "game-icons:crown", "game-icons:battle-axe", "game-icons:crystal-ball",
  "game-icons:goblin-head", "game-icons:dragon-head", "game-icons:poison-bottle",
  "game-icons:raven", "game-icons:grim-reaper", "game-icons:shield",
  "game-icons:skull-crossed-bones", "game-icons:dagger-rose", "game-icons:chest",
  "game-icons:dwarf-face", "game-icons:elf-helmet", "game-icons:orc-head",
  "game-icons:wizard-face", "game-icons:knight-banner"
];

const COLORS = [
  "#f59e0b", "#e11d48", "#10b981", "#6366f1", "#a855f7", "#14b8a6", "#f97316",
  "#0ea5e9", "#ec4899", "#84cc16", "#ef4444", "#06b6d4", "#8b5cf6", "#eab308"
];

// --- CLIENT STATE ---
let myClientId = localStorage.getItem("munchkin_client_id");
if (!myClientId) {
  myClientId = "u_" + Math.random().toString(36).slice(2, 10) + Date.now().toString(36);
  localStorage.setItem("munchkin_client_id", myClientId);
}

let pinnedCharId = localStorage.getItem("munchkin_pinned_char") || null;

let currentRoomCode = null;
let roomData = null;
let serverTimeOffsetMs = 0;
let unsubRoom = null;
let presenceTimer = null;
let throneCheckTimer = null;
let battleTickTimer = null;
let lastBoardStateHash = "";
let lastEditorStateHash = "";
let editingCharId = null;
let curseTargetId = null;
let draftInitiativeOrder = [];
let lastSeenDethronedKey = "";
let lastSeenInviteKey = "";
let lastSeenTurnPulseKey = "";
let lastSeenCursePulseKey = "";
let battleWinInProgress = false;

const pendingCharDeltas = new Map();
const pendingFlushTimers = new Map();

let selectedWinLevel = 10;
let nextWinLevel = 10;
let newCharAvatar = AVATARS[0];
let newCharColor = COLORS[0];
let deferredPrompt = null;

// --- HELPERS ---
const $ = (id) => document.getElementById(id);

function vibrateDevice(pattern) {
  try {
    if (typeof navigator !== "undefined" && typeof navigator.vibrate === "function") {
      navigator.vibrate(pattern);
    }
  } catch (_) {}
}

function hasExp2() {
  return !!roomData?.expansions?.exp2;
}

function nowSynced() {
  return Date.now() + serverTimeOffsetMs;
}

function tsToMillis(val, fallback = 0) {
  if (!val) return fallback;
  if (typeof val === "number") return val;
  if (typeof val.toMillis === "function") return val.toMillis();
  if (typeof val.seconds === "number") return val.seconds * 1000 + Math.floor((val.nanoseconds || 0) / 1e6);
  return fallback;
}

function syncServerClockFromDoc(data) {
  const pulseMs = tsToMillis(data?.serverPulseAt, 0);
  if (pulseMs > 0) {
    serverTimeOffsetMs = pulseMs - Date.now();
  }
}

function normalizeRace(r) {
  if (r === "Гном") return "Дварф";
  if (r === "Халфлінг" || r === "Напіврослик") return "Дрібнолюдник";
  return r;
}
function normalizeClass(c) {
  if (c === "Крадій" || c === "Вор") return "Злодій";
  if (c === "Чарівник") return "Чаклун";
  return c;
}

function isCharOrc(c) {
  if (!hasExp2() || !c) return false;
  return (c.races || []).map(normalizeRace).includes("Орк");
}

function isCharElf(c) {
  if (!c) return false;
  return (c.races || []).map(normalizeRace).includes("Ельф");
}

function getActiveCurseLabels(c, axeActive = hasExp2()) {
  if (!c?.curses) return [];
  const list = [];
  if (c.curses.chicken) list.push("Курка");
  if (c.curses.mirror) list.push("Зле дзеркало");
  if (axeActive && c.curses.tinyHands) list.push("Крихітні руцята");
  return list;
}

function getEmptyPartyStats() {
  return {
    playerStats: {},
    biggestBattle: null
  };
}

function ensurePartyStats(rawStats) {
  const cleanPlayerStats = {};
  const rawPlayers = rawStats?.playerStats || {};
  Object.entries(rawPlayers).forEach(([cid, entry]) => {
    cleanPlayerStats[cid] = {
      wins: Number(entry?.wins) || 0,
      losses: Number(entry?.losses) || 0,
      helps: Number(entry?.helps) || 0,
      sabotage: Number(entry?.sabotage) || 0,
      cursesCast: Number(entry?.cursesCast) || 0
    };
  });

  return {
    playerStats: cleanPlayerStats,
    biggestBattle: rawStats?.biggestBattle || null
  };
}

function getPlayerStatEntry(stats, charId) {
  if (!stats.playerStats[charId]) {
    stats.playerStats[charId] = { wins: 0, losses: 0, helps: 0, sabotage: 0, cursesCast: 0 };
  }
  return stats.playerStats[charId];
}

function getActorCharId(data, uid) {
  const owned = (data?.characters || []).find((c) => c.ownerId === uid);
  return owned ? owned.id : null;
}

function getActorName(data, uid) {
  const owned = (data?.characters || []).find((c) => c.ownerId === uid);
  return owned ? owned.name : "Гість";
}

function recordBattleEffectOnCurrent(battleObj, actorName, delta, side) {
  const effects = { ...(battleObj.effectsByActor || {}) };
  const entry = effects[actorName]
    ? { ...effects[actorName], items: [...(effects[actorName].items || [])] }
    : { count: 0, items: [] };
  entry.count += 1;
  const label = side === "munchkin"
    ? `своїм ${delta > 0 ? "+" + delta : delta}`
    : `монстру ${delta > 0 ? "+" + delta : delta}`;
  entry.items.push(label);
  effects[actorName] = entry;
  return effects;
}

function finalizeBattleInStats(statsObj, battleObj, chars, won) {
  const next = ensurePartyStats(statsObj);
  if (!battleObj) return next;

  const main = chars.find((c) => c.id === battleObj.mainCharId);
  const helper = battleObj.helperCharId ? chars.find((c) => c.id === battleObj.helperCharId) : null;
  if (!main) return next;

  const mainEntry = getPlayerStatEntry(next, main.id);
  if (won) mainEntry.wins += 1;
  else mainEntry.losses += 1;

  if (helper) {
    const helperEntry = getPlayerStatEntry(next, helper.id);
    helperEntry.helps += 1;
  }

  const fighters = helper ? [main, helper] : [main];
  const munchkinPower = fighters.reduce((s, f) => s + (f.level + f.gear), 0) + (battleObj.munchkinMod || 0);
  const monsterPower = Math.max(1, battleObj.monsterPower || 1);
  const totalPower = munchkinPower + monsterPower;

  if (!next.biggestBattle || totalPower >= (next.biggestBattle.totalPower || 0)) {
    next.biggestBattle = {
      title: helper ? `${main.name} і ${helper.name} проти Монстра` : `${main.name} проти Монстра`,
      totalPower,
      munchkinPower,
      monsterPower,
      won,
      effectsByActor: battleObj.effectsByActor || {}
    };
  }

  return next;
}

function showToast(msg, type = "info", duration = 3000) {
  const colors = {
    info: "bg-slate-800 border-slate-600 text-white",
    success: "bg-emerald-900/95 border-emerald-500 text-emerald-100",
    warn: "bg-amber-900/95 border-amber-500 text-amber-100",
    danger: "bg-rose-900/95 border-rose-500 text-rose-100"
  };
  const el = document.createElement("div");
  el.className = `toast-item px-4 py-3 rounded-2xl border text-sm font-bold shadow-2xl text-center ${colors[type] || colors.info}`;
  el.textContent = msg;
  $("toast-container").appendChild(el);
  setTimeout(() => el.remove(), duration);
}

function genRoomCode() {
  const chars = "ABCDEFGHJKLMNPQRSTUVWXYZ";
  let out = "";
  for (let i = 0; i < 4; i++) out += chars[Math.floor(Math.random() * chars.length)];
  return out;
}

function isHost() {
  return roomData && roomData.hostId === myClientId;
}

function getOnlineClients() {
  if (!roomData || !roomData.presence) return [];
  const syncedNow = nowSynced();
  return Object.entries(roomData.presence)
    .filter(([, ts]) => {
      const ms = tsToMillis(ts, 0);
      return ms > 0 && (syncedNow - ms) < HOST_OFFLINE_TIMEOUT_MS;
    })
    .map(([uid]) => uid);
}

function getClientDisplayName(uid) {
  return getActorName(roomData, uid);
}

async function pushHistory(text) {
  if (!currentRoomCode) return;
  const ref = doc(db, "rooms", currentRoomCode);
  const time = new Date(nowSynced()).toLocaleTimeString("uk-UA", { hour: "2-digit", minute: "2-digit" });
  try {
    await runTransaction(db, async (tx) => {
      const snap = await tx.get(ref);
      if (!snap.exists()) return;
      const d = snap.data();
      const history = [...(d.history || [])];
      history.unshift({ time, text });
      if (history.length > HISTORY_LIMIT) history.length = HISTORY_LIMIT;
      tx.update(ref, {
        history,
        serverPulseAt: serverTimestamp()
      });
    });
  } catch (_) {}
}

// --- INITIATIVE HELPERS ---
function resolveInitiativeState(data) {
  const chars = data?.characters || [];
  const validIds = new Set(chars.map((c) => c.id));
  const rawOrder = Array.isArray(data?.initiative?.order) ? data.initiative.order : [];
  const order = rawOrder.filter((id) => validIds.has(id));
  chars.forEach((c) => {
    if (!order.includes(c.id)) order.push(c.id);
  });

  if (!order.length) {
    return { order: [], activeCharId: null };
  }

  let activeCharId = data?.initiative?.activeCharId || null;
  if (!activeCharId || !order.includes(activeCharId)) {
    activeCharId = order[0];
  }
  return { order, activeCharId };
}

function renderInitiativeStrip() {
  const track = $("initiative-track");
  if (!track || !roomData) return;

  const { order, activeCharId } = resolveInitiativeState(roomData);
  const charsById = new Map((roomData.characters || []).map((c) => [c.id, c]));

  if (!order.length) {
    track.innerHTML = `<span class="text-xs text-slate-500 px-1">Немає персонажів</span>`;
    return;
  }

  track.innerHTML = order.map((cid) => {
    const c = charsById.get(cid);
    if (!c) return "";
    const isActive = c.id === activeCharId;
    const color = c.color || "#f59e0b";
    return `
      <div class="init-token ${isActive ? "active" : ""}" style="border-color: ${color}; box-shadow: ${isActive ? `0 0 14px ${color}66` : "none"};">
        <iconify-icon icon="${c.avatar || AVATARS[0]}" class="${isActive ? "text-2xl" : "text-lg"}" style="color: ${color};"></iconify-icon>
      </div>
    `;
  }).join("");
}

$("btn-edit-initiative").addEventListener("click", () => {
  if (!roomData) return;
  const { order } = resolveInitiativeState(roomData);
  draftInitiativeOrder = [...order];
  renderInitiativeModalList();
  $("modal-initiative").classList.remove("hidden");
});

function renderInitiativeModalList() {
  const charsById = new Map((roomData?.characters || []).map((c) => [c.id, c]));
  $("initiative-order-list").innerHTML = draftInitiativeOrder.map((cid, idx) => {
    const c = charsById.get(cid);
    if (!c) return "";
    return `
      <div class="p-2.5 rounded-xl bg-[#0b0f19] border border-slate-800 flex items-center justify-between gap-2">
        <div class="flex items-center gap-2.5 min-w-0">
          <span class="w-5 text-xs font-black text-slate-500 text-center shrink-0">${idx + 1}</span>
          <iconify-icon icon="${c.avatar || AVATARS[0]}" class="text-xl shrink-0" style="color: ${c.color || "#f59e0b"}"></iconify-icon>
          <span class="text-sm font-bold text-white truncate">${c.name}</span>
        </div>
        <div class="flex items-center gap-1 shrink-0">
          <button type="button" data-idx="${idx}" data-dir="-1" class="init-move-btn w-8 h-8 rounded-lg bg-slate-800 hover:bg-slate-700 disabled:opacity-30 text-slate-200 flex items-center justify-center" ${idx === 0 ? "disabled" : ""}>
            <i data-lucide="chevron-up" class="w-4 h-4"></i>
          </button>
          <button type="button" data-idx="${idx}" data-dir="1" class="init-move-btn w-8 h-8 rounded-lg bg-slate-800 hover:bg-slate-700 disabled:opacity-30 text-slate-200 flex items-center justify-center" ${idx === draftInitiativeOrder.length - 1 ? "disabled" : ""}>
            <i data-lucide="chevron-down" class="w-4 h-4"></i>
          </button>
        </div>
      </div>
    `;
  }).join("");

  if (window.lucide) lucide.createIcons({ root: $("modal-initiative") });

  $("initiative-order-list").querySelectorAll(".init-move-btn").forEach((btn) => {
    btn.addEventListener("click", () => {
      const i = parseInt(btn.dataset.idx, 10);
      const d = parseInt(btn.dataset.dir, 10);
      const j = i + d;
      if (j < 0 || j >= draftInitiativeOrder.length) return;
      const tmp = draftInitiativeOrder[i];
      draftInitiativeOrder[i] = draftInitiativeOrder[j];
      draftInitiativeOrder[j] = tmp;
      renderInitiativeModalList();
    });
  });
}

$("btn-save-initiative").addEventListener("click", async () => {
  if (!currentRoomCode || !roomData) return;
  const currentActive = resolveInitiativeState(roomData).activeCharId;
  const nextActive = draftInitiativeOrder.includes(currentActive)
    ? currentActive
    : (draftInitiativeOrder[0] || null);

  await updateDoc(doc(db, "rooms", currentRoomCode), {
    initiative: {
      order: draftInitiativeOrder,
      activeCharId: nextActive,
      turnPulseId: roomData.initiative?.turnPulseId || null,
      turnPulseOwnerId: roomData.initiative?.turnPulseOwnerId || null
    },
    serverPulseAt: serverTimestamp()
  });

  $("modal-initiative").classList.add("hidden");
  showToast("Порядок ходів збережено", "success");
});

$("btn-end-turn").addEventListener("click", async () => {
  if (!currentRoomCode || !roomData) return;
  const ref = doc(db, "rooms", currentRoomCode);
  try {
    await runTransaction(db, async (tx) => {
      const snap = await tx.get(ref);
      if (!snap.exists()) return;
      const d = snap.data();
      const { order, activeCharId } = resolveInitiativeState(d);
      if (!order.length) return;

      const curIdx = order.indexOf(activeCharId);
      const nextIdx = curIdx >= 0 ? (curIdx + 1) % order.length : 0;
      const nextCharId = order[nextIdx];
      const nextChar = (d.characters || []).find((c) => c.id === nextCharId);

      tx.update(ref, {
        initiative: {
          order,
          activeCharId: nextCharId,
          turnPulseId: `${nextCharId}_${Date.now()}_${Math.random().toString(36).slice(2, 6)}`,
          turnPulseOwnerId: nextChar?.ownerId || null
        },
        serverPulseAt: serverTimestamp()
      });
    });
  } catch (_) {}
});

function checkTurnVibration() {
  const pulse = roomData?.initiative;
  if (!pulse?.turnPulseId || pulse.turnPulseId === lastSeenTurnPulseKey) return;
  lastSeenTurnPulseKey = pulse.turnPulseId;

  const activeChar = (roomData.characters || []).find((c) => c.id === pulse.activeCharId);
  const ownerId = activeChar?.ownerId || pulse.turnPulseOwnerId;
  if (ownerId && ownerId === myClientId) {
    vibrateDevice([140, 60, 140]);
    showToast("Твій хід!", "info", 2200);
  }
}

function checkCurseVibration() {
  const cursePulse = roomData?.cursePulse;
  if (!cursePulse?.key || cursePulse.key === lastSeenCursePulseKey) return;
  lastSeenCursePulseKey = cursePulse.key;

  if (cursePulse.targetOwnerId && cursePulse.targetOwnerId === myClientId) {
    vibrateDevice([220, 80, 220]);
  }
}

// --- PWA ---
if ("serviceWorker" in navigator) {
  navigator.serviceWorker.register("./sw.js").catch(() => {});
}
window.addEventListener("beforeinstallprompt", (e) => {
  e.preventDefault();
  deferredPrompt = e;
  $("btn-install-pwa").classList.remove("hidden");
});
$("btn-install-pwa").addEventListener("click", async () => {
  if (!deferredPrompt) return;
  deferredPrompt.prompt();
  await deferredPrompt.userChoice;
  deferredPrompt = null;
  $("btn-install-pwa").classList.add("hidden");
});

// --- LOBBY LOGIC ---
function initLobby() {
  const lastCode = localStorage.getItem("munchkin_last_room");
  if (lastCode) {
    $("return-room-code").textContent = lastCode;
    $("btn-return-room").classList.remove("hidden");
  }
  const urlCode = new URLSearchParams(location.search).get("room");
  if (urlCode && urlCode.length === 4) {
    joinRoom(urlCode.toUpperCase());
  }
  if (window.lucide) lucide.createIcons();
}

$("win-10-btn").addEventListener("click", () => {
  selectedWinLevel = 10;
  $("win-10-btn").classList.add("active");
  $("win-20-btn").classList.remove("active");
});
$("win-20-btn").addEventListener("click", () => {
  selectedWinLevel = 20;
  $("win-20-btn").classList.add("active");
  $("win-10-btn").classList.remove("active");
});

$("btn-create-room").addEventListener("click", async () => {
  const name = $("host-char-name").value.trim() || "Правитель";
  const code = genRoomCode();
  const exp2 = $("exp-2-check").checked;

  const firstChar = {
    id: "c_" + Date.now(),
    name,
    ownerId: myClientId,
    level: 1,
    gear: 0,
    wins: 0,
    sex: "m",
    races: ["Людина"],
    halfBreed: false,
    classes: [],
    superMunchkin: false,
    curses: { chicken: false, mirror: false, tinyHands: false },
    avatar: AVATARS[0],
    color: COLORS[0]
  };

  await setDoc(doc(db, "rooms", code), {
    code,
    originalHostId: myClientId,
    hostId: myClientId,
    hostLeftVoluntarily: false,
    winLevel: selectedWinLevel,
    expansions: { exp2 },
    characters: [firstChar],
    initiative: {
      order: [firstChar.id],
      activeCharId: firstChar.id,
      turnPulseId: null,
      turnPulseOwnerId: null
    },
    cursePulse: null,
    battle: null,
    winner: null,
    partyStats: getEmptyPartyStats(),
    history: [{ time: new Date().toLocaleTimeString("uk-UA", { hour: "2-digit", minute: "2-digit" }), text: `${name} створив кімнату ${code}` }],
    presence: { [myClientId]: serverTimestamp() },
    serverPulseAt: serverTimestamp()
  });

  enterRoom(code);
});

$("btn-join-room").addEventListener("click", () => {
  const code = $("join-code-input").value.trim().toUpperCase();
  if (code.length !== 4) return showToast("Введи 4-літерний код кімнати", "warn");
  joinRoom(code);
});

$("btn-return-room").addEventListener("click", () => {
  const code = localStorage.getItem("munchkin_last_room");
  if (code) joinRoom(code);
});

async function joinRoom(code) {
  const snap = await getDoc(doc(db, "rooms", code));
  if (!snap.exists()) return showToast(`Кімнату ${code} не знайдено`, "danger");
  enterRoom(code);
}

// --- ENTER / EXIT ROOM ---
function enterRoom(code) {
  currentRoomCode = code;
  localStorage.setItem("munchkin_last_room", code);
  $("lobby-view").classList.add("hidden");
  $("game-view").classList.remove("hidden");
  $("header-room-code").textContent = code;
  lastBoardStateHash = "";
  lastEditorStateHash = "";

  sendPresence();
  presenceTimer = setInterval(sendPresence, PRESENCE_INTERVAL_MS);
  throneCheckTimer = setInterval(checkThroneStatus, 2000);
  battleTickTimer = setInterval(tickBattleTimer, 150);

  unsubRoom = onSnapshot(doc(db, "rooms", code), (snap) => {
    if (!snap.exists()) return;
    const raw = snap.data();
    syncServerClockFromDoc(raw);
    roomData = raw;
    handleRoomUpdate();
  });

  if (window.lucide) lucide.createIcons({ root: $("game-view") });
}

async function sendPresence() {
  if (!currentRoomCode) return;
  try {
    await updateDoc(doc(db, "rooms", currentRoomCode), {
      [`presence.${myClientId}`]: serverTimestamp(),
      serverPulseAt: serverTimestamp()
    });
  } catch (_) {}
}

async function leaveRoomVoluntarily() {
  if (!currentRoomCode) return;
  const code = currentRoomCode;
  const wasHost = isHost();

  clearInterval(presenceTimer);
  clearInterval(throneCheckTimer);
  clearInterval(battleTickTimer);
  if (unsubRoom) unsubRoom();
  unsubRoom = null;

  try {
    const updates = {
      [`presence.${myClientId}`]: deleteField(),
      serverPulseAt: serverTimestamp()
    };
    if (wasHost) {
      updates.hostLeftVoluntarily = true;
      updates.hostId = null;
    }
    await updateDoc(doc(db, "rooms", code), updates);
  } catch (_) {}

  currentRoomCode = null;
  roomData = null;
  lastBoardStateHash = "";
  lastEditorStateHash = "";
  $("game-view").classList.add("hidden");
  $("overlay-throne").classList.add("hidden");
  $("overlay-winner").classList.add("hidden");
  $("modal-exit").classList.add("hidden");
  $("modal-battle").classList.add("hidden");
  $("modal-stats").classList.add("hidden");
  $("modal-initiative").classList.add("hidden");
  $("lobby-view").classList.remove("hidden");
  $("return-room-code").textContent = code;
  $("btn-return-room").classList.remove("hidden");
}

// --- WINNER SCREEN, PARTY STATS & NEXT GAME ---
function checkWinnerOverlay() {
  const w = roomData?.winner;
  if (!w) {
    $("overlay-winner").classList.add("hidden");
    return;
  }
  $("winner-avatar-box").innerHTML = `<iconify-icon icon="${w.avatar || AVATARS[0]}" class="text-5xl" style="color:${w.color || "#f59e0b"}"></iconify-icon>`;
  $("winner-name-text").textContent = w.name;
  $("winner-stats-text").textContent = `Рівень ${w.level} • Сила ${w.power}`;

  if (isHost()) {
    $("winner-host-panel").classList.remove("hidden");
    $("winner-guest-wait").classList.add("hidden");
  } else {
    $("winner-host-panel").classList.add("hidden");
    $("winner-guest-wait").classList.remove("hidden");
  }

  $("overlay-winner").classList.remove("hidden");
  if (window.lucide) lucide.createIcons({ root: $("overlay-winner") });
}

$("btn-open-stats").addEventListener("click", async () => {
  if (currentRoomCode) {
    try {
      const fresh = await getDoc(doc(db, "rooms", currentRoomCode));
      if (fresh.exists()) {
        syncServerClockFromDoc(fresh.data());
        roomData = fresh.data();
      }
    } catch (_) {}
  }
  renderPartyStats();
  $("modal-stats").classList.remove("hidden");
  if (window.lucide) lucide.createIcons({ root: $("modal-stats") });
});

function renderPartyStats() {
  const stats = ensurePartyStats(roomData?.partyStats);
  const chars = roomData?.characters || [];

  const rows = chars.map((c) => {
    const s = stats.playerStats[c.id] || { wins: 0, losses: 0, helps: 0, sabotage: 0, cursesCast: 0 };
    return {
      char: c,
      power: c.level + c.gear,
      wins: s.wins,
      losses: s.losses,
      helps: s.helps,
      sabotage: s.sabotage,
      cursesCast: s.cursesCast
    };
  });

  const topWinVal = Math.max(0, ...rows.map((r) => r.wins));
  const topHelpVal = Math.max(0, ...rows.map((r) => r.helps));
  const topCurseVal = Math.max(0, ...rows.map((r) => r.cursesCast));
  const topSabotageVal = Math.max(0, ...rows.map((r) => r.sabotage));

  const fmtLeaders = (val, getter) => {
    if (val <= 0) return `<span class="text-slate-500">Ще ніхто не відзначився</span>`;
    return rows
      .filter((r) => getter(r) === val)
      .map((r) => `<span class="font-black text-white">${r.char.name} <span class="text-amber-300">(${val})</span></span>`)
      .join(", ");
  };

  const playersHtml = rows.map((r) => `
    <div class="p-3 rounded-2xl bg-[#0b0f19] border border-slate-800 grid grid-cols-[minmax(0,1fr)_auto] items-center gap-3">
      <div class="flex items-center gap-2.5 min-w-0">
        <iconify-icon icon="${r.char.avatar || AVATARS[0]}" class="text-2xl shrink-0" style="color:${r.char.color || "#f59e0b"}"></iconify-icon>
        <div class="min-w-0">
          <div class="font-black text-white truncate">${r.char.name}</div>
          <div class="text-[11px] text-slate-400">Рівень <strong class="text-amber-300">${r.char.level}</strong> • Сила <strong class="text-white">${r.power}</strong></div>
        </div>
      </div>
      <div class="text-right text-[11px] space-y-0.5 pl-1">
        <div class="whitespace-nowrap"><span class="text-emerald-400 font-bold">Перемог: ${r.wins}</span> • <span class="text-rose-400 font-bold">Зливів: ${r.losses}</span></div>
        <div class="text-slate-400 whitespace-nowrap">Підпирав: <strong class="text-sky-300">${r.helps}</strong> • Підкидав: <strong class="text-orange-300">${r.sabotage}</strong></div>
      </div>
    </div>
  `).join("");

  let bigBattleHtml = `<div class="p-3 rounded-2xl bg-[#0b0f19] border border-slate-800 text-slate-500 text-center">Замісів ще не було</div>`;
  if (stats.biggestBattle) {
    const bb = stats.biggestBattle;
    const actors = Object.entries(bb.effectsByActor || {});
    const effectsListHtml = actors.length
      ? actors.map(([actor, info]) => `
          <div class="flex items-start justify-between gap-2 py-1 border-b border-slate-800/70 last:border-0">
            <span class="font-bold text-white shrink-0">${actor} <span class="text-amber-300">(${info.count})</span></span>
            <span class="text-slate-300 text-right">${(info.items || []).join(", ")}</span>
          </div>
        `).join("")
      : `<div class="text-slate-500">Ніхто не ліз із бонусами чи штрафами</div>`;

    bigBattleHtml = `
      <div class="p-3.5 rounded-2xl bg-[#0b0f19] border border-amber-500/30 space-y-2">
        <div class="flex items-center justify-between gap-2">
          <span class="font-black text-white text-sm truncate">${bb.title}</span>
          <span class="px-2 py-0.5 rounded-lg bg-amber-500/15 text-amber-300 font-black shrink-0">Сила: ${bb.totalPower}</span>
        </div>
        <div class="text-[11px] text-slate-400">Наші: <strong class="text-emerald-300">${bb.munchkinPower}</strong> проти Монстрів: <strong class="text-rose-300">${bb.monsterPower}</strong> • ${bb.won ? "Перемогли" : "Злились"}</div>
        <div class="pt-1 text-[11px]">${effectsListHtml}</div>
      </div>
    `;
  }

  $("stats-body").innerHTML = `
    <div class="p-3.5 rounded-2xl bg-[#0b0f19] border border-slate-800 space-y-2.5">
      <div class="text-[10px] font-bold uppercase tracking-wider text-amber-400">Головні дійові особи</div>
      <div class="flex items-center gap-2">
        <iconify-icon icon="game-icons:laurel-crown" class="text-base text-amber-400 shrink-0"></iconify-icon>
        <span>Найбільше виграних боїв: ${fmtLeaders(topWinVal, (r) => r.wins)}</span>
      </div>
      <div class="flex items-center gap-2">
        <iconify-icon icon="game-icons:shaking-hands" class="text-base text-sky-400 shrink-0"></iconify-icon>
        <span>Найчастіше ходив на допомогу: ${fmtLeaders(topHelpVal, (r) => r.helps)}</span>
      </div>
      <div class="flex items-center gap-2">
        <iconify-icon icon="game-icons:voodoo-doll" class="text-base text-fuchsia-400 shrink-0"></iconify-icon>
        <span>Найбільше наклав проклясть: ${fmtLeaders(topCurseVal, (r) => r.cursesCast)}</span>
      </div>
      <div class="flex items-center gap-2">
        <iconify-icon icon="game-icons:devil-mask" class="text-base text-orange-400 shrink-0"></iconify-icon>
        <span>Найбільше піднасрав / підкрутив у боях: ${fmtLeaders(topSabotageVal, (r) => r.sabotage)}</span>
      </div>
    </div>

    <div class="space-y-2">
      <div class="text-[10px] font-bold uppercase tracking-wider text-slate-400">Фінішний розклад по гравцях</div>
      ${playersHtml}
    </div>

    <div class="space-y-1.5">
      <div class="text-[10px] font-bold uppercase tracking-wider text-rose-400">Наймасштабніший бій партії</div>
      ${bigBattleHtml}
    </div>
  `;
}

$("next-win-10-btn").addEventListener("click", () => {
  nextWinLevel = 10;
  $("next-win-10-btn").classList.add("active");
  $("next-win-20-btn").classList.remove("active");
});
$("next-win-20-btn").addEventListener("click", () => {
  nextWinLevel = 20;
  $("next-win-20-btn").classList.add("active");
  $("next-win-10-btn").classList.remove("active");
});

$("btn-start-next-game").addEventListener("click", async () => {
  if (!isHost() || !roomData) return;
  const winCharId = roomData.winner?.charId || null;

  const resetChars = (roomData.characters || []).map((c) => {
    const nextWins = c.id === winCharId ? (c.wins || 0) + 1 : (c.wins || 0);
    return {
      ...c,
      wins: nextWins,
      level: 1,
      gear: 0,
      races: ["Людина"],
      halfBreed: false,
      classes: [],
      superMunchkin: false,
      curses: { chicken: false, mirror: false, tinyHands: false }
    };
  });

  const order = resetChars.map((c) => c.id);

  await updateDoc(doc(db, "rooms", currentRoomCode), {
    characters: resetChars,
    initiative: {
      order,
      activeCharId: order[0] || null,
      turnPulseId: null,
      turnPulseOwnerId: null
    },
    cursePulse: null,
    winLevel: nextWinLevel,
    battle: null,
    winner: null,
    partyStats: getEmptyPartyStats(),
    serverPulseAt: serverTimestamp()
  });
  pushHistory(`Нова партія (до ${nextWinLevel} рівня)!`);
  showToast(`Нова партія до ${nextWinLevel} рівня!`, "success");
});

// --- RULER AUTO-RETURN, TRANSFER & THRONE TAKEOVER ---
async function checkHostAutoReturn() {
  if (!roomData || !currentRoomCode) return;
  if (roomData.originalHostId === myClientId && (roomData.hostId !== myClientId || roomData.hostLeftVoluntarily)) {
    const usurperId = roomData.hostId && roomData.hostId !== myClientId ? roomData.hostId : null;
    const dethroneKey = `${myClientId}_${nowSynced()}`;
    const updates = {
      hostId: myClientId,
      hostLeftVoluntarily: false,
      [`presence.${myClientId}`]: serverTimestamp(),
      serverPulseAt: serverTimestamp()
    };
    if (usurperId) {
      updates.dethronedClientId = usurperId;
      updates.dethronedKey = dethroneKey;
    }
    await updateDoc(doc(db, "rooms", currentRoomCode), updates);
    showToast("Корону повернуто законному Правителю!", "success");
  }
}

function checkDethronedNotice() {
  if (!roomData) return;
  if (
    roomData.dethronedClientId === myClientId &&
    roomData.dethronedKey &&
    roomData.dethronedKey !== lastSeenDethronedKey
  ) {
    lastSeenDethronedKey = roomData.dethronedKey;
    showToast("Вас повалено законним Правителем!", "danger", 4500);
  }
}

function checkThroneStatus() {
  if (!roomData || !currentRoomCode) return;
  if (roomData.hostId === myClientId || roomData.originalHostId === myClientId) {
    $("overlay-throne").classList.add("hidden");
    return;
  }

  const hostId = roomData.hostId;
  const hostLastSeenMs = hostId && roomData.presence ? tsToMillis(roomData.presence[hostId], 0) : 0;
  const syncedNow = nowSynced();
  const hostOffline = !hostId || roomData.hostLeftVoluntarily || !hostLastSeenMs || ((syncedNow - hostLastSeenMs) > HOST_OFFLINE_TIMEOUT_MS);

  if (hostOffline) {
    $("overlay-throne").classList.remove("hidden");
  } else {
    $("overlay-throne").classList.add("hidden");
  }
}

$("btn-grab-crown").addEventListener("click", async () => {
  if (!currentRoomCode) return;
  const ref = doc(db, "rooms", currentRoomCode);
  try {
    const won = await runTransaction(db, async (tx) => {
      const snap = await tx.get(ref);
      if (!snap.exists()) return false;
      const d = snap.data();
      const pulseMs = tsToMillis(d.serverPulseAt, Date.now());
      const hId = d.hostId;
      const hSeenMs = hId && d.presence ? tsToMillis(d.presence[hId], 0) : 0;
      const canGrab = !hId || d.hostLeftVoluntarily || !hSeenMs || ((pulseMs - hSeenMs) > HOST_OFFLINE_TIMEOUT_MS);
      if (!canGrab) return false;
      tx.update(ref, {
        originalHostId: myClientId,
        hostId: myClientId,
        hostLeftVoluntarily: false,
        dethronedClientId: null,
        dethronedKey: null,
        [`presence.${myClientId}`]: serverTimestamp(),
        serverPulseAt: serverTimestamp()
      });
      return true;
    });
    $("overlay-throne").classList.add("hidden");
    if (won) {
      showToast("Корона твоя! Тепер ти Правитель.", "success");
      pushHistory(`${getClientDisplayName(myClientId)} захопив трон Правителя!`);
    } else {
      showToast("Хтось виявився спритнішим!", "warn");
    }
  } catch (_) {}
});

async function transferHostTo(targetUid) {
  if (!isHost() || !targetUid || targetUid === myClientId || !currentRoomCode) return;
  const targetName = getClientDisplayName(targetUid);
  await updateDoc(doc(db, "rooms", currentRoomCode), {
    originalHostId: targetUid,
    hostId: targetUid,
    hostLeftVoluntarily: false,
    dethronedClientId: null,
    dethronedKey: null,
    serverPulseAt: serverTimestamp()
  });
  pushHistory(`Правитель передав титул гравцю ${targetName}`);
  showToast(`Титул Правителя передано гравцю ${targetName}`, "success");
  renderOnlineModal();
}

// --- BATTLE CALCULATOR LOGIC (SERVER-SYNCED) ---
function isUserInActiveBattle(b) {
  if (!b || !b.active) return false;
  const chars = roomData?.characters || [];
  const main = chars.find((c) => c.id === b.mainCharId);
  const helper = b.helperCharId ? chars.find((c) => c.id === b.helperCharId) : null;
  return b.initiatorId === myClientId || main?.ownerId === myClientId || helper?.ownerId === myClientId;
}

function getBattleStats(battle) {
  if (!battle) return null;
  const chars = roomData?.characters || [];
  const main = chars.find((c) => c.id === battle.mainCharId);
  const helper = battle.helperCharId ? chars.find((c) => c.id === battle.helperCharId) : null;
  if (!main) return null;

  const fighters = helper ? [main, helper] : [main];
  const basePower = fighters.reduce((sum, f) => sum + (f.level + f.gear), 0);
  const munchkinPower = basePower + (battle.munchkinMod || 0);
  const monsterPower = Math.max(1, battle.monsterPower || 1);

  const hasWarrior = fighters.some((f) => (f.classes || []).map(normalizeClass).includes("Воїн"));
  const helperIsElf = helper ? isCharElf(helper) : false;
  const isWinning = hasWarrior ? munchkinPower >= monsterPower : munchkinPower > monsterPower;

  const soloOrcTenPlus = !helper && isCharOrc(main) && ((munchkinPower - monsterPower) >= 10);

  return { main, helper, fighters, munchkinPower, monsterPower, hasWarrior, helperIsElf, isWinning, soloOrcTenPlus };
}

function getBattleRemainingMs(battle) {
  if (!battle) return BATTLE_WIN_TIMER_MS;
  if (battle.paused) {
    return Math.max(0, battle.pausedRemainingMs ?? BATTLE_WIN_TIMER_MS);
  }
  const timerEndMs = tsToMillis(battle.timerEnd, 0);
  if (!timerEndMs) return BATTLE_WIN_TIMER_MS;
  return Math.max(0, timerEndMs - nowSynced());
}

function updateBattleBottomBtn() {
  const b = roomData?.battle;
  const btn = $("btn-open-battle");
  const lbl = $("btn-battle-label");
  if (b && b.active) {
    lbl.textContent = isUserInActiveBattle(b) ? "До бою" : "Втрутитись";
    btn.className = "py-3.5 px-2.5 rounded-2xl bg-gradient-to-r from-rose-500 via-amber-500 to-emerald-500 animate-pulse text-slate-950 font-black text-xs flex items-center justify-center gap-1.5 shadow-xl shadow-amber-900/40 transition min-w-0";
  } else {
    lbl.textContent = "У бій!";
    btn.className = "py-3.5 px-2.5 rounded-2xl bg-gradient-to-r from-amber-500 to-orange-600 hover:brightness-110 active:scale-[0.99] text-slate-950 font-black text-xs flex items-center justify-center gap-1.5 shadow-xl shadow-amber-900/30 transition min-w-0";
  }
}

$("btn-open-battle").addEventListener("click", async () => {
  if (!roomData) return;
  if (roomData.battle && roomData.battle.active) {
    renderBattleModal();
    $("modal-battle").classList.remove("hidden");
    return;
  }

  const myChar = (roomData.characters || []).find((c) => c.ownerId === myClientId);
  if (!myChar) return showToast("Спочатку прив'яжи персонажа кнопкою «Це я»", "warn");

  const initialBattle = {
    active: true,
    initiatorId: myClientId,
    mainCharId: myChar.id,
    helperCharId: null,
    munchkinMod: 0,
    monsterPower: 1,
    reward: 1,
    paused: false,
    pausedRemainingMs: BATTLE_WIN_TIMER_MS,
    timerEnd: new Date(nowSynced() + BATTLE_WIN_TIMER_MS),
    lastAction: "",
    effectsByActor: {},
    helpInvite: null
  };

  await updateDoc(doc(db, "rooms", currentRoomCode), {
    battle: initialBattle,
    serverPulseAt: serverTimestamp()
  });
  pushHistory(`${myChar.name} вступив у бій!`);
  $("modal-battle").classList.remove("hidden");
});

$("btn-close-battle-modal").addEventListener("click", () => {
  $("modal-battle").classList.add("hidden");
});

function renderBattleModal() {
  const b = roomData?.battle;
  if (!b || !b.active) {
    $("modal-battle").classList.add("hidden");
    return;
  }
  const st = getBattleStats(b);
  if (!st) return;

  $("battle-munchkin-names").textContent = st.helper ? `${st.main.name} + ${st.helper.name}` : st.main.name;
  $("battle-munchkin-power").textContent = st.munchkinPower;
  const mod = b.munchkinMod || 0;
  $("battle-munchkin-mod-lbl").textContent = `Бонус: ${mod >= 0 ? "+" + mod : mod}`;
  $("battle-monster-power").textContent = st.monsterPower;
  $("btn-reward-toggle").textContent = `+${b.reward || 1} ${b.reward === 2 ? "рівні" : "рівень"}`;

  if (b.lastAction) {
    $("battle-last-action").textContent = b.lastAction;
    $("battle-last-action").classList.remove("hidden");
  } else {
    $("battle-last-action").classList.add("hidden");
  }

  const tags = [];
  if (st.hasWarrior) tags.push(`<span class="px-1.5 py-0.5 rounded bg-rose-500/15 text-rose-300 text-[10px] font-bold">Воїн: нічия = перемога</span>`);
  if (st.soloOrcTenPlus) tags.push(`<span class="px-1.5 py-0.5 rounded bg-emerald-500/15 text-emerald-300 text-[10px] font-bold">Орк соло +10: +1 доп. рів.</span>`);
  if (st.helperIsElf) tags.push(`<span class="px-1.5 py-0.5 rounded bg-emerald-500/15 text-emerald-300 text-[10px] font-bold">Помічник Ельф (+1 рів.)</span>`);
  st.fighters.forEach((f) => {
    if (f.curses?.mirror) tags.push(`<span class="px-1.5 py-0.5 rounded bg-sky-500/15 text-sky-300 text-[10px] font-bold">Зле дзеркало (${f.name})</span>`);
    if (f.curses?.chicken) tags.push(`<span class="px-1.5 py-0.5 rounded bg-amber-500/15 text-amber-300 text-[10px] font-bold">Курка (${f.name})</span>`);
    if (hasExp2() && f.curses?.tinyHands) tags.push(`<span class="px-1.5 py-0.5 rounded bg-orange-500/15 text-orange-300 text-[10px] font-bold">Руцята (${f.name})</span>`);
  });
  $("battle-munchkin-tags").innerHTML = tags.join("");

  if (st.helper) $("btn-call-helper").classList.add("hidden");
  else $("btn-call-helper").classList.remove("hidden");

  const box = $("battle-status-box");
  const verdict = $("battle-verdict-text");
  const diff = st.munchkinPower - st.monsterPower;

  if (st.isWinning) {
    box.className = "rounded-2xl p-3 border text-center space-y-2 transition bg-emerald-500/10 border-emerald-500/40";
    verdict.className = "text-sm font-black uppercase tracking-wide text-emerald-300";
    verdict.textContent = diff === 0 ? "Перемога (Воїн!)" : `Перемога (+${diff})`;
    $("battle-timer-controls").classList.remove("hidden");
    $("battle-timer-track").classList.remove("hidden");
    $("btn-battle-win").disabled = false;
  } else {
    box.className = "rounded-2xl p-3 border text-center space-y-2 transition bg-rose-500/10 border-rose-500/40";
    verdict.className = "text-sm font-black uppercase tracking-wide text-rose-300";
    verdict.textContent = diff === 0 ? "Нічия (Монстр б'є)" : `Зливаєш (${diff})`;
    $("battle-timer-controls").classList.add("hidden");
    $("battle-timer-track").classList.add("hidden");
    $("btn-battle-win").disabled = true;
  }

  $("btn-pause-label").textContent = b.paused ? "Продовжити" : "Пауза";
  if (window.lucide) lucide.createIcons({ root: $("modal-battle") });
}

function tickBattleTimer() {
  const b = roomData?.battle;
  if (!b || !b.active) return;
  const st = getBattleStats(b);
  if (!st || !st.isWinning) return;

  if (b.paused) {
    $("battle-timer-sec").textContent = "ПАУЗА";
    $("battle-timer-fill").style.width = "100%";
    return;
  }

  const left = getBattleRemainingMs(b);
  const pct = Math.min(100, (left / BATTLE_WIN_TIMER_MS) * 100);
  $("battle-timer-sec").textContent = (left / 1000).toFixed(1) + "с";
  $("battle-timer-fill").style.width = pct + "%";

  const canAutoClaim = b.initiatorId === myClientId || isHost();
  if (left <= 0 && canAutoClaim && !battleWinInProgress) {
    finishBattleVictory(true);
  }
}

document.querySelectorAll(".battle-mod-btn").forEach((btn) => {
  btn.addEventListener("click", async () => {
    const b = roomData?.battle;
    if (!b || !b.active) return;
    const side = btn.dataset.side;
    const delta = parseInt(btn.dataset.delta, 10);
    const actor = getClientDisplayName(myClientId);
    const actorCharId = getActorCharId(roomData, myClientId);

    const updated = { ...b };
    if (side === "munchkin") {
      updated.munchkinMod = (updated.munchkinMod || 0) + delta;
      updated.lastAction = `${actor} ${delta > 0 ? "підсилив" : "послабив"} манчкінів (${delta > 0 ? "+" + delta : delta})`;
    } else {
      updated.monsterPower = Math.max(1, (updated.monsterPower || 1) + delta);
      updated.lastAction = `${actor} ${delta > 0 ? "підкинув монстру" : "зняв з монстра"} ${delta > 0 ? "+" + delta : delta}`;
    }

    updated.effectsByActor = recordBattleEffectOnCurrent(updated, actor, delta, side);
    updated.paused = false;
    updated.pausedRemainingMs = BATTLE_WIN_TIMER_MS;
    updated.timerEnd = new Date(nowSynced() + BATTLE_WIN_TIMER_MS);

    const roomPatch = {
      battle: updated,
      serverPulseAt: serverTimestamp()
    };

    if (actorCharId) {
      const stats = ensurePartyStats(roomData.partyStats);
      const entry = getPlayerStatEntry(stats, actorCharId);
      entry.sabotage += 1;
      roomPatch.partyStats = stats;
    }

    await updateDoc(doc(db, "rooms", currentRoomCode), roomPatch);
  });
});

$("btn-reward-toggle").addEventListener("click", async () => {
  const b = roomData?.battle;
  if (!b || !b.active) return;
  const nextReward = (b.reward || 1) === 1 ? 2 : 1;
  await updateDoc(doc(db, "rooms", currentRoomCode), {
    "battle.reward": nextReward,
    "battle.paused": false,
    "battle.pausedRemainingMs": BATTLE_WIN_TIMER_MS,
    "battle.timerEnd": new Date(nowSynced() + BATTLE_WIN_TIMER_MS),
    serverPulseAt: serverTimestamp()
  });
});

$("btn-battle-pause").addEventListener("click", async () => {
  const b = roomData?.battle;
  if (!b || !b.active) return;
  if (!b.paused) {
    await updateDoc(doc(db, "rooms", currentRoomCode), {
      "battle.paused": true,
      "battle.pausedRemainingMs": BATTLE_WIN_TIMER_MS,
      serverPulseAt: serverTimestamp()
    });
  } else {
    await updateDoc(doc(db, "rooms", currentRoomCode), {
      "battle.paused": false,
      "battle.pausedRemainingMs": BATTLE_WIN_TIMER_MS,
      "battle.timerEnd": new Date(nowSynced() + BATTLE_WIN_TIMER_MS),
      serverPulseAt: serverTimestamp()
    });
  }
});

$("btn-battle-flee").addEventListener("click", async () => {
  const b = roomData?.battle;
  if (!b || !b.active) return;
  const st = getBattleStats(b);
  const nextStats = finalizeBattleInStats(roomData.partyStats, b, roomData.characters || [], false);
  await updateDoc(doc(db, "rooms", currentRoomCode), {
    battle: null,
    partyStats: nextStats,
    serverPulseAt: serverTimestamp()
  });
  if (st) pushHistory(`${st.main.name} змився з бою (Монстр ${st.monsterPower})`);
  $("modal-battle").classList.add("hidden");
  showToast("Бій завершено поразкою/змивкою", "info");
});

$("btn-battle-win").addEventListener("click", () => finishBattleVictory(false));

async function finishBattleVictory(fromTimer = false) {
  if (!currentRoomCode || battleWinInProgress) return;
  battleWinInProgress = true;
  const ref = doc(db, "rooms", currentRoomCode);

  try {
    const res = await runTransaction(db, async (tx) => {
      const snap = await tx.get(ref);
      if (!snap.exists()) return null;
      const d = snap.data();
      if (!d.battle || !d.battle.active) return null;

      if (fromTimer) {
        if (d.battle.paused) return null;
        const endMs = tsToMillis(d.battle.timerEnd, 0);
        if (!endMs || (nowSynced() - endMs) < 0) return null;
      }

      const chars = d.characters || [];
      const main = chars.find((c) => c.id === d.battle.mainCharId);
      const helper = d.battle.helperCharId ? chars.find((c) => c.id === d.battle.helperCharId) : null;
      if (!main) return null;

      const fighters = helper ? [main, helper] : [main];
      const basePower = fighters.reduce((sum, f) => sum + (f.level + f.gear), 0);
      const munchkinPower = basePower + (d.battle.munchkinMod || 0);
      const monsterPower = Math.max(1, d.battle.monsterPower || 1);
      const axeActive = !!d.expansions?.exp2;
      const mainIsOrc = axeActive && (main.races || []).map(normalizeRace).includes("Орк");
      const orcBonus = (!helper && mainIsOrc && ((munchkinPower - monsterPower) >= 10)) ? 1 : 0;

      const winLvl = d.winLevel || 10;
      const reward = (d.battle.reward || 1) + orcBonus;
      let mainName = "";
      let elfName = "";
      let winnerObj = null;

      const updatedChars = chars.map((c) => {
        if (c.id === d.battle.mainCharId) {
          mainName = c.name;
          const newLvl = Math.min(winLvl, c.level + reward);
          if (newLvl >= winLvl) {
            winnerObj = { charId: c.id, name: c.name, avatar: c.avatar, color: c.color, level: newLvl, power: newLvl + c.gear };
          }
          return { ...c, level: newLvl };
        }
        if (d.battle.helperCharId && c.id === d.battle.helperCharId) {
          const isElf = (c.races || []).map(normalizeRace).includes("Ельф");
          if (isElf) {
            elfName = c.name;
            const newLvl = Math.min(winLvl, c.level + 1);
            if (newLvl >= winLvl && !winnerObj) {
              winnerObj = { charId: c.id, name: c.name, avatar: c.avatar, color: c.color, level: newLvl, power: newLvl + c.gear };
            }
            return { ...c, level: newLvl };
          }
        }
        return c;
      });

      const nextStats = finalizeBattleInStats(d.partyStats, d.battle, chars, true);

      const hist = [...(d.history || [])];
      const time = new Date(nowSynced()).toLocaleTimeString("uk-UA", { hour: "2-digit", minute: "2-digit" });
      const msg = elfName
        ? `${mainName} переміг у бою (+${reward} рів.)! Помічник Ельф ${elfName} отримав +1 рів.`
        : `${mainName} переміг у бою (+${reward} рів.)!`;
      hist.unshift({ time, text: msg });
      if (hist.length > HISTORY_LIMIT) hist.length = HISTORY_LIMIT;

      const patch = {
        characters: updatedChars,
        battle: null,
        partyStats: nextStats,
        history: hist,
        serverPulseAt: serverTimestamp()
      };
      if (winnerObj) patch.winner = winnerObj;

      tx.update(ref, patch);
      return msg;
    });

    $("modal-battle").classList.add("hidden");
    if (res) showToast(res, "success", 4000);
  } catch (_) {
  } finally {
    battleWinInProgress = false;
  }
}

// --- CALL FOR HELP & INVITES ---
$("btn-call-helper").addEventListener("click", () => {
  const b = roomData?.battle;
  if (!b) return;
  const candidates = (roomData.characters || []).filter((c) => c.id !== b.mainCharId);
  if (!candidates.length) return showToast("Немає кого покликати", "warn");

  const axeActive = hasExp2();

  $("pick-helper-list").innerHTML = candidates.map((c) => {
    const elfLabel = isCharElf(c)
      ? `<span class="px-1.5 py-0.5 rounded bg-emerald-500/20 text-emerald-300 font-bold">Ельф</span>`
      : `<span class="px-1.5 py-0.5 rounded bg-slate-800 text-slate-300 font-bold">Не ельф</span>`;
    const curses = getActiveCurseLabels(c, axeActive);
    const cursesHtml = curses.length
      ? `<div class="flex flex-wrap gap-1 mt-1">${curses.map((x) => `<span class="px-1.5 py-0.5 rounded bg-rose-500/15 text-rose-300 text-[10px] font-bold">Прокляття: ${x}</span>`).join("")}</div>`
      : "";

    return `
      <button data-char="${c.id}" data-owner="${c.ownerId || ""}" class="w-full p-3 rounded-2xl bg-[#0b0f19] border border-slate-800 hover:border-emerald-500 flex items-center justify-between gap-2 transition">
        <div class="flex items-center gap-2.5 min-w-0">
          <iconify-icon icon="${c.avatar || AVATARS[0]}" class="text-2xl shrink-0" style="color:${c.color}"></iconify-icon>
          <div class="text-left min-w-0">
            <div class="flex items-center gap-1.5 flex-wrap">
              <span class="font-bold text-white text-sm truncate">${c.name}</span>
              ${elfLabel}
            </div>
            <div class="text-[11px] text-slate-400">Рівень: ${c.level} • Сила: ${c.level + c.gear}</div>
            ${cursesHtml}
          </div>
        </div>
        <span class="text-xs font-bold text-emerald-400 shrink-0">Покликати</span>
      </button>
    `;
  }).join("");

  $("pick-helper-list").querySelectorAll("button").forEach((btn) => {
    btn.addEventListener("click", async () => {
      const targetCharId = btn.dataset.char;
      const targetOwnerId = btn.dataset.owner;
      const main = roomData.characters.find((x) => x.id === b.mainCharId);

      if (!targetOwnerId) {
        await updateDoc(doc(db, "rooms", currentRoomCode), {
          "battle.helperCharId": targetCharId,
          "battle.paused": false,
          "battle.pausedRemainingMs": BATTLE_WIN_TIMER_MS,
          "battle.timerEnd": new Date(nowSynced() + BATTLE_WIN_TIMER_MS),
          serverPulseAt: serverTimestamp()
        });
        showToast("Помічника додано в бій!", "success");
      } else {
        await updateDoc(doc(db, "rooms", currentRoomCode), {
          "battle.helpInvite": {
            toCharId: targetCharId,
            toOwnerId: targetOwnerId,
            fromName: main?.name || "Гравець",
            key: `${targetCharId}_${Date.now()}`
          },
          serverPulseAt: serverTimestamp()
        });
        showToast("Запрошення надіслано!", "info");
      }
      $("modal-pick-helper").classList.add("hidden");
    });
  });

  $("modal-pick-helper").classList.remove("hidden");
});

function checkHelpInvite() {
  const inv = roomData?.battle?.helpInvite;
  if (!inv || inv.toOwnerId !== myClientId || !inv.key || inv.key === lastSeenInviteKey) return;

  lastSeenInviteKey = inv.key;
  $("help-invite-text").textContent = `${inv.fromName} кличе тебе на допомогу в бій!`;
  $("modal-help-invite").classList.remove("hidden");
}

$("btn-invite-accept").addEventListener("click", async () => {
  const inv = roomData?.battle?.helpInvite;
  if (!inv) return $("modal-help-invite").classList.add("hidden");
  await updateDoc(doc(db, "rooms", currentRoomCode), {
    "battle.helperCharId": inv.toCharId,
    "battle.helpInvite": null,
    "battle.paused": false,
    "battle.pausedRemainingMs": BATTLE_WIN_TIMER_MS,
    "battle.timerEnd": new Date(nowSynced() + BATTLE_WIN_TIMER_MS),
    serverPulseAt: serverTimestamp()
  });
  $("modal-help-invite").classList.add("hidden");
  renderBattleModal();
  $("modal-battle").classList.remove("hidden");
});

$("btn-invite-decline").addEventListener("click", async () => {
  await updateDoc(doc(db, "rooms", currentRoomCode), {
    "battle.helpInvite": null,
    serverPulseAt: serverTimestamp()
  });
  $("modal-help-invite").classList.add("hidden");
});

// --- ROOM UPDATE & RENDER (ZERO FLICKER) ---
function handleRoomUpdate() {
  checkHostAutoReturn();
  checkDethronedNotice();
  checkThroneStatus();
  checkWinnerOverlay();
  updateBattleBottomBtn();
  checkHelpInvite();
  checkTurnVibration();
  checkCurseVibration();
  renderInitiativeStrip();

  if (!$("modal-online").classList.contains("hidden")) {
    renderOnlineModal();
  }

  if (!$("modal-stats").classList.contains("hidden")) {
    renderPartyStats();
  }

  if (roomData.battle && roomData.battle.active) {
    if (!$("modal-battle").classList.contains("hidden")) {
      renderBattleModal();
    }
  } else {
    $("modal-battle").classList.add("hidden");
  }

  const online = getOnlineClients();
  $("online-count").textContent = online.length;
  $("win-target-badge").textContent = `До ${roomData.winLevel || 10} рівня`;

  if (isHost()) {
    $("host-badge").classList.remove("hidden");
    $("btn-reset-game").classList.remove("hidden");
  } else {
    $("host-badge").classList.add("hidden");
    $("btn-reset-game").classList.add("hidden");
  }

  const boardHash = JSON.stringify({
    chars: roomData.characters,
    winLevel: roomData.winLevel,
    hostId: roomData.hostId,
    exp2: hasExp2(),
    pinnedCharId
  });

  if (boardHash !== lastBoardStateHash) {
    lastBoardStateHash = boardHash;
    renderBoard();
  }

  if (editingCharId && !$("modal-editor").classList.contains("hidden")) {
    const editedChar = (roomData.characters || []).find((x) => x.id === editingCharId);
    if (!editedChar) {
      $("modal-editor").classList.add("hidden");
      editingCharId = null;
      lastEditorStateHash = "";
    } else {
      syncEditorNumbersOnly(editedChar);
      const editorStructureHash = JSON.stringify({
        id: editedChar.id,
        name: editedChar.name,
        ownerId: editedChar.ownerId,
        level: editedChar.level,
        sex: editedChar.sex,
        races: editedChar.races,
        halfBreed: editedChar.halfBreed,
        classes: editedChar.classes,
        superMunchkin: editedChar.superMunchkin,
        curses: editedChar.curses,
        avatar: editedChar.avatar,
        color: editedChar.color,
        winLevel: roomData.winLevel,
        exp2: hasExp2(),
        hostId: roomData.hostId,
        pinnedCharId,
        online: getOnlineClients()
      });
      if (editorStructureHash !== lastEditorStateHash) {
        lastEditorStateHash = editorStructureHash;
        renderEditor();
      }
    }
  }
}

function getSortedCharacters() {
  const chars = [...(roomData.characters || [])];
  chars.sort((a, b) => (b.level - a.level) || ((b.level + b.gear) - (a.level + a.gear)));
  if (pinnedCharId) {
    const idx = chars.findIndex((c) => c.id === pinnedCharId);
    if (idx > 0) {
      const [pinned] = chars.splice(idx, 1);
      chars.unshift(pinned);
    }
  }
  return chars;
}

function renderBoard() {
  const container = $("board-list");
  const chars = getSortedCharacters();
  const winLvl = roomData.winLevel || 10;
  const axeActive = hasExp2();

  container.innerHTML = chars.map((c, idx) => {
    const power = c.level + c.gear;
    const isMine = c.ownerId === myClientId;
    const canEdit = isMine || isHost();
    const isPinned = pinnedCharId === c.id;
    const winsCount = Math.max(0, c.wins || 0);
    const races = (c.races || ["Людина"])
      .map(normalizeRace)
      .filter((r) => r !== "Орк" || axeActive)
      .join(" / ") || "Людина";
    const classes = (c.classes || []).length ? c.classes.map(normalizeClass).join(" / ") : "Без класу";
    const sexIcon = c.sex === "f" ? "♀" : "♂";
    const sexColor = c.sex === "f" ? "text-pink-400" : "text-sky-400";

    const crownsHtml = winsCount > 0
      ? `<span class="inline-flex items-center gap-0.5 text-amber-400">${Array.from({ length: winsCount }, () => `<iconify-icon icon="game-icons:crown" class="text-sm"></iconify-icon>`).join("")}</span>`
      : "";

    const curseBadges = [];
    if (c.curses?.chicken) curseBadges.push(`<span class="px-1.5 py-0.5 rounded bg-amber-500/15 text-amber-300 text-[10px] font-bold flex items-center gap-1"><iconify-icon icon="game-icons:rooster"></iconify-icon>Курка</span>`);
    if (c.curses?.mirror) curseBadges.push(`<span class="px-1.5 py-0.5 rounded bg-sky-500/15 text-sky-300 text-[10px] font-bold flex items-center gap-1"><iconify-icon icon="game-icons:shattered-glass"></iconify-icon>Дзеркало</span>`);
    if (axeActive && c.curses?.tinyHands) curseBadges.push(`<span class="px-1.5 py-0.5 rounded bg-orange-500/15 text-orange-300 text-[10px] font-bold flex items-center gap-1"><iconify-icon icon="game-icons:hand"></iconify-icon>Руцята</span>`);

    return `
      <div data-char-id="${c.id}" class="char-card relative overflow-hidden rounded-2xl bg-[#111827] border border-slate-800/90 p-3.5 transition ${canEdit ? "cursor-pointer hover:border-slate-600 active:scale-[0.99]" : ""}" style="border-left: 4px solid ${c.color || "#f59e0b"}">
        <div class="flex items-center justify-between gap-3">
          <div class="flex items-center gap-3 min-w-0">
            <div class="relative w-12 h-12 rounded-2xl bg-[#0b0f19] border border-slate-800 flex items-center justify-center shrink-0">
              <iconify-icon icon="${c.avatar || AVATARS[0]}" class="text-2xl" style="color: ${c.color || "#f59e0b"}"></iconify-icon>
              <span class="absolute -top-1.5 -left-1.5 px-1.5 py-0.5 rounded-md bg-slate-900 border border-slate-700 text-[10px] font-black text-slate-300">#${idx + 1}</span>
            </div>
            <div class="min-w-0">
              <div class="flex items-center gap-1.5 flex-wrap">
                <span class="font-black text-white text-base truncate">${c.name}</span>
                ${crownsHtml}
                <span class="${sexColor} font-bold text-sm">${sexIcon}</span>
                ${isPinned ? `<span class="px-1.5 py-0.5 rounded-full bg-sky-500/20 border border-sky-500/40 text-sky-300 text-[9px] font-black uppercase flex items-center gap-0.5"><i data-lucide="pin" class="w-2.5 h-2.5"></i>Закріплено</span>` : ""}
                ${isMine ? `<span class="px-1.5 py-0.5 rounded-full bg-emerald-500/20 text-emerald-300 text-[10px] font-black">ТИ</span>` : ""}
              </div>
              <div class="text-xs text-slate-400 truncate mt-0.5">${races} • ${classes}</div>
              ${curseBadges.length ? `<div class="flex flex-wrap gap-1.5 mt-1.5">${curseBadges.join("")}</div>` : ""}
            </div>
          </div>

          <div class="shrink-0 bg-[#0b0f19] border border-slate-800 rounded-2xl px-3.5 py-2 text-center min-w-[68px]">
            <div class="text-[9px] font-bold uppercase tracking-wider text-slate-500">Сила</div>
            <div class="text-2xl font-black text-amber-400 leading-tight">${power}</div>
          </div>
        </div>

        <div class="mt-3 pt-2.5 border-t border-slate-800/80 flex items-center justify-between text-xs">
          <div class="flex items-center gap-3 text-slate-400">
            <span>Рівень: <strong class="text-white">${c.level}/${winLvl}</strong></span>
            <span>Шмотки: <strong class="text-white">${c.gear}</strong></span>
          </div>
          ${!c.ownerId ? `
            <button data-claim-id="${c.id}" class="btn-claim px-3 py-1 rounded-lg bg-emerald-500/20 hover:bg-emerald-500/30 border border-emerald-500/40 text-emerald-300 font-bold text-xs">Це я</button>
          ` : canEdit ? `
            <span class="text-amber-400 font-bold flex items-center gap-1"><i data-lucide="sliders-horizontal" class="w-3.5 h-3.5"></i> Редагувати</span>
          ` : `<span class="text-slate-600 flex items-center gap-1"><i data-lucide="lock" class="w-3.5 h-3.5"></i></span>`}
        </div>
      </div>
    `;
  }).join("");

  if (window.lucide) lucide.createIcons({ root: container });

  container.querySelectorAll(".btn-claim").forEach((btn) => {
    btn.addEventListener("click", async (e) => {
      e.stopPropagation();
      const cid = btn.dataset.claimId;
      const chars = roomData.characters.map((c) => c.id === cid ? { ...c, ownerId: myClientId } : c);
      await updateDoc(doc(db, "rooms", currentRoomCode), { characters: chars, serverPulseAt: serverTimestamp() });
      showToast("Персонажа прив'язано до тебе!", "success");
    });
  });

  container.querySelectorAll(".char-card").forEach((card) => {
    card.addEventListener("click", () => {
      const cid = card.dataset.charId;
      const c = roomData.characters.find((x) => x.id === cid);
      if (!c) return;
      if (c.ownerId !== myClientId && !isHost()) return;
      editingCharId = cid;
      lastEditorStateHash = "";
      $("ed-win-confirm-box").classList.add("hidden");
      renderEditor();
      $("modal-editor").classList.remove("hidden");
    });
  });
}

// --- CHARACTER EDITOR ---
function syncEditorNumbersOnly(c) {
  if (!c || editingCharId !== c.id) return;
  $("ed-lvl-val").textContent = c.level;
  $("ed-gear-val").textContent = c.gear;
  $("ed-total-power").textContent = c.level + c.gear;
}

function queueQuickStatDelta(cid, field, delta) {
  if (!currentRoomCode || !roomData) return;
  const maxLvl = roomData.winLevel || 10;
  const capLvl = maxLvl - 1;

  roomData.characters = (roomData.characters || []).map((c) => {
    if (c.id !== cid) return c;
    if (field === "gear") {
      const nextGear = c.gear + delta;
      syncEditorNumbersOnly({ ...c, gear: nextGear });
      return { ...c, gear: nextGear };
    }
    if (field === "level") {
      const nextLvl = Math.max(1, Math.min(capLvl, c.level + delta));
      syncEditorNumbersOnly({ ...c, level: nextLvl });
      return { ...c, level: nextLvl };
    }
    return c;
  });

  lastBoardStateHash = "";
  renderBoard();

  const cur = pendingCharDeltas.get(cid) || { level: 0, gear: 0 };
  cur[field] = (cur[field] || 0) + delta;
  pendingCharDeltas.set(cid, cur);

  if (pendingFlushTimers.has(cid)) {
    clearTimeout(pendingFlushTimers.get(cid));
  }

  const timer = setTimeout(async () => {
    pendingFlushTimers.delete(cid);
    const batch = pendingCharDeltas.get(cid);
    pendingCharDeltas.delete(cid);
    if (!batch || !currentRoomCode) return;

    const ref = doc(db, "rooms", currentRoomCode);
    const time = new Date(nowSynced()).toLocaleTimeString("uk-UA", { hour: "2-digit", minute: "2-digit" });

    try {
      await runTransaction(db, async (tx) => {
        const snap = await tx.get(ref);
        if (!snap.exists()) return;
        const d = snap.data();
        const winLimit = (d.winLevel || 10) - 1;
        let charName = "";
        let finalLvl = null;
        let prevLvl = null;

        const chars = (d.characters || []).map((c) => {
          if (c.id !== cid) return c;
          charName = c.name;
          prevLvl = c.level;
          const nextGear = c.gear + (batch.gear || 0);
          const nextLvl = Math.max(1, Math.min(winLimit, c.level + (batch.level || 0)));
          finalLvl = nextLvl;
          return { ...c, gear: nextGear, level: nextLvl };
        });

        const patch = {
          characters: chars,
          serverPulseAt: serverTimestamp()
        };

        if (batch.level && charName && finalLvl !== null && prevLvl !== null && finalLvl !== prevLvl) {
          const history = [...(d.history || [])];
          const msg = finalLvl > prevLvl
            ? `${charName} підняв рівень до ${finalLvl}`
            : `${charName} втратив рівень (${finalLvl})`;
          history.unshift({ time, text: msg });
          if (history.length > HISTORY_LIMIT) history.length = HISTORY_LIMIT;
          patch.history = history;
        }

        tx.update(ref, patch);
      });
    } catch (_) {}
  }, 180);

  pendingFlushTimers.set(cid, timer);
}

function renderEditor() {
  const c = (roomData.characters || []).find((x) => x.id === editingCharId);
  if (!c) return $("modal-editor").classList.add("hidden");

  const maxLvl = roomData.winLevel || 10;
  const isPinned = pinnedCharId === c.id;
  const axeActive = hasExp2();

  $("ed-title").textContent = c.name;
  $("ed-total-power").textContent = c.level + c.gear;
  $("ed-lvl-val").textContent = c.level;
  $("ed-gear-val").textContent = c.gear;
  if (document.activeElement !== $("ed-name-input")) {
    $("ed-name-input").value = c.name;
  }
  $("ed-avatar-preview").innerHTML = `<iconify-icon icon="${c.avatar || AVATARS[0]}" class="text-2xl" style="color: ${c.color || "#f59e0b"}"></iconify-icon>`;

  $("ed-pin-label").textContent = isPinned ? "Відкріпити від верху" : "Закріпити персонажа зверху";
  $("ed-pin-btn").className = `w-full py-2.5 px-3 rounded-xl border text-xs font-bold flex items-center justify-center gap-2 transition ${
    isPinned ? "bg-sky-500/20 border-sky-500 text-sky-300" : "bg-[#0b0f19] border-slate-700 text-slate-300 hover:border-sky-500/50"
  }`;

  if (c.level === maxLvl - 1) {
    $("ed-win-guard-box").classList.remove("hidden");
    $("ed-win-lvl-label").textContent = `Взяти переможний ${maxLvl} рівень!`;
    $("ed-win-confirm-text").textContent = `Взяти переможний ${maxLvl} рівень для ${c.name} і завершити партію?`;
  } else {
    $("ed-win-guard-box").classList.add("hidden");
    $("ed-win-confirm-box").classList.add("hidden");
  }

  $("ed-sex-m").className = `px-3.5 py-1.5 rounded-xl text-xs font-bold border transition ${c.sex !== "f" ? "bg-sky-500/20 border-sky-500 text-sky-300" : "bg-slate-900 border-slate-700 text-slate-400"}`;
  $("ed-sex-f").className = `px-3.5 py-1.5 rounded-xl text-xs font-bold border transition ${c.sex === "f" ? "bg-pink-500/20 border-pink-500 text-pink-300" : "bg-slate-900 border-slate-700 text-slate-400"}`;

  $("ed-halfbreed").checked = !!c.halfBreed;
  const activeRaces = (c.races || ["Людина"]).map(normalizeRace);
  const availRaces = RACES.filter((r) => !r.exp || axeActive);
  $("ed-races-grid").innerHTML = availRaces.map((r) => `
    <button data-race="${r.id}" class="chip-btn ${activeRaces.includes(r.id) ? "active" : ""}">
      <iconify-icon icon="${r.icon}" class="text-base ${r.color}"></iconify-icon> ${r.id}
    </button>
  `).join("");
  $("ed-races-grid").querySelectorAll(".chip-btn").forEach((b) => {
    b.addEventListener("click", () => toggleRace(b.dataset.race));
  });

  $("ed-supermunchkin").checked = !!c.superMunchkin;
  const activeClasses = (c.classes || []).map(normalizeClass);
  $("ed-classes-grid").innerHTML = CLASSES.map((cl) => `
    <button data-class="${cl.id}" class="chip-btn ${activeClasses.includes(cl.id) ? "active" : ""}">
      <iconify-icon icon="${cl.icon}" class="text-base ${cl.color}"></iconify-icon> ${cl.id}
    </button>
  `).join("");
  $("ed-classes-grid").querySelectorAll(".chip-btn").forEach((b) => {
    b.addEventListener("click", () => toggleClass(b.dataset.class));
  });

  $("ed-curse-chicken").className = `py-2 px-3 rounded-xl border text-xs font-bold flex items-center justify-center gap-1.5 transition ${c.curses?.chicken ? "bg-amber-500/20 border-amber-500 text-amber-300" : "bg-slate-900 border-slate-800 text-slate-400"}`;
  $("ed-curse-mirror").className = `py-2 px-3 rounded-xl border text-xs font-bold flex items-center justify-center gap-1.5 transition ${c.curses?.mirror ? "bg-sky-500/20 border-sky-500 text-sky-300" : "bg-slate-900 border-slate-800 text-slate-400"}`;

  if (axeActive) {
    $("ed-curse-hands").classList.remove("hidden");
    $("ed-curse-hands").className = `col-span-2 py-2 px-3 rounded-xl border text-xs font-bold flex items-center justify-center gap-1.5 transition ${c.curses?.tinyHands ? "bg-orange-500/20 border-orange-500 text-orange-300" : "bg-slate-900 border-slate-800 text-slate-400"}`;
  } else {
    $("ed-curse-hands").classList.add("hidden");
  }

  $("ed-avatars-grid").innerHTML = AVATARS.map((av) => `
    <button data-av="${av}" class="avatar-btn ${c.avatar === av ? "selected" : ""}">
      <iconify-icon icon="${av}" class="text-xl"></iconify-icon>
    </button>
  `).join("");
  $("ed-avatars-grid").querySelectorAll(".avatar-btn").forEach((b) => {
    b.addEventListener("click", () => updateChar(editingCharId, { avatar: b.dataset.av }));
  });

  $("ed-colors-grid").innerHTML = COLORS.map((col) => `
    <button data-col="${col}" class="color-dot ${c.color === col ? "selected" : ""}" style="background:${col}"></button>
  `).join("");
  $("ed-colors-grid").querySelectorAll(".color-dot").forEach((b) => {
    b.addEventListener("click", () => updateChar(editingCharId, { color: b.dataset.col }));
  });

  if (isHost()) {
    $("ed-host-controls").classList.remove("hidden");
    const online = getOnlineClients();
    $("ed-reassign-select").innerHTML = online.map((uid) => `
      <option value="${uid}" ${c.ownerId === uid ? "selected" : ""}>${getClientDisplayName(uid)}${uid === myClientId ? " (Ти)" : ""}</option>
    `).join("");
  } else {
    $("ed-host-controls").classList.add("hidden");
  }

  if (window.lucide) lucide.createIcons({ root: $("modal-editor") });
}

async function updateChar(cid, patch, historyMsg = null, extraRoomPatch = {}) {
  if (!currentRoomCode) return;
  const ref = doc(db, "rooms", currentRoomCode);
  const time = new Date(nowSynced()).toLocaleTimeString("uk-UA", { hour: "2-digit", minute: "2-digit" });

  await runTransaction(db, async (tx) => {
    const snap = await tx.get(ref);
    if (!snap.exists()) return;
    const d = snap.data();
    const chars = (d.characters || []).map((c) => c.id === cid ? { ...c, ...patch } : c);
    const nextPatch = {
      characters: chars,
      serverPulseAt: serverTimestamp(),
      ...extraRoomPatch
    };
    if (historyMsg) {
      const history = [...(d.history || [])];
      history.unshift({ time, text: historyMsg });
      if (history.length > HISTORY_LIMIT) history.length = HISTORY_LIMIT;
      nextPatch.history = history;
    }
    tx.update(ref, nextPatch);
  });
}

$("ed-pin-btn").addEventListener("click", () => {
  if (!editingCharId) return;
  if (pinnedCharId === editingCharId) {
    pinnedCharId = null;
    localStorage.removeItem("munchkin_pinned_char");
    showToast("Персонажа відкріплено", "info");
  } else {
    pinnedCharId = editingCharId;
    localStorage.setItem("munchkin_pinned_char", pinnedCharId);
    showToast("Персонажа закріплено зверху!", "success");
  }
  lastBoardStateHash = "";
  lastEditorStateHash = "";
  renderEditor();
  renderBoard();
});

async function toggleRace(raceId) {
  const c = roomData.characters.find((x) => x.id === editingCharId);
  let races = (c.races || ["Людина"]).map(normalizeRace);
  if (c.halfBreed) {
    if (races.includes(raceId)) races = races.filter((r) => r !== raceId);
    else if (races.length < 2) races.push(raceId);
    else races = [races[1], raceId];
    if (!races.length) races = ["Людина"];
  } else {
    races = [raceId];
  }
  await updateChar(editingCharId, { races });
}

async function toggleClass(classId) {
  const c = roomData.characters.find((x) => x.id === editingCharId);
  let classes = (c.classes || []).map(normalizeClass);
  if (classes.includes(classId)) {
    classes = classes.filter((x) => x !== classId);
  } else if (c.superMunchkin) {
    if (classes.length < 2) classes.push(classId);
    else classes = [classes[1], classId];
  } else {
    classes = [classId];
  }
  await updateChar(editingCharId, { classes });
}

$("ed-lvl-plus").addEventListener("click", () => {
  if (editingCharId) queueQuickStatDelta(editingCharId, "level", 1);
});
$("ed-lvl-minus").addEventListener("click", () => {
  if (editingCharId) queueQuickStatDelta(editingCharId, "level", -1);
});
$("ed-gear-plus").addEventListener("click", () => {
  if (editingCharId) queueQuickStatDelta(editingCharId, "gear", 1);
});
$("ed-gear-minus").addEventListener("click", () => {
  if (editingCharId) queueQuickStatDelta(editingCharId, "gear", -1);
});

$("ed-win-lvl-btn").addEventListener("click", () => {
  $("ed-win-confirm-box").classList.toggle("hidden");
});

$("ed-win-confirm-no").addEventListener("click", () => {
  $("ed-win-confirm-box").classList.add("hidden");
});

$("ed-win-confirm-yes").addEventListener("click", () => {
  const c = roomData.characters.find((x) => x.id === editingCharId);
  const maxLvl = roomData.winLevel || 10;
  if (!c || c.level !== maxLvl - 1) return;
  $("ed-win-confirm-box").classList.add("hidden");
  $("modal-editor").classList.add("hidden");

  updateChar(
    editingCharId,
    { level: maxLvl },
    `${c.name} взяв переможний ${maxLvl} рівень!`,
    { winner: { charId: c.id, name: c.name, avatar: c.avatar, color: c.color, level: maxLvl, power: maxLvl + c.gear } }
  );
});

$("ed-death-btn").addEventListener("click", async () => {
  const c = roomData.characters.find((x) => x.id === editingCharId);
  if (!c) return;
  await updateChar(editingCharId, { gear: 0 }, `${c.name} здох — усі шмотки профукано.`);
  showToast(`${c.name} здох — шмотки обнулено`, "danger");
});
$("ed-sex-m").addEventListener("click", () => updateChar(editingCharId, { sex: "m" }));
$("ed-sex-f").addEventListener("click", () => updateChar(editingCharId, { sex: "f" }));
$("ed-halfbreed").addEventListener("change", (e) => {
  const c = roomData.characters.find((x) => x.id === editingCharId);
  const races = !e.target.checked && c.races?.length > 1 ? [c.races[0]] : c.races;
  updateChar(editingCharId, { halfBreed: e.target.checked, races });
});
$("ed-supermunchkin").addEventListener("change", (e) => {
  const c = roomData.characters.find((x) => x.id === editingCharId);
  const classes = !e.target.checked && c.classes?.length > 1 ? [c.classes[0]] : c.classes;
  updateChar(editingCharId, { superMunchkin: e.target.checked, classes });
});
$("ed-curse-chicken").addEventListener("click", () => {
  const c = roomData.characters.find((x) => x.id === editingCharId);
  updateChar(editingCharId, { curses: { ...c.curses, chicken: !c.curses?.chicken } });
});
$("ed-curse-mirror").addEventListener("click", () => {
  const c = roomData.characters.find((x) => x.id === editingCharId);
  updateChar(editingCharId, { curses: { ...c.curses, mirror: !c.curses?.mirror } });
});
$("ed-curse-hands").addEventListener("click", () => {
  if (!hasExp2()) return;
  const c = roomData.characters.find((x) => x.id === editingCharId);
  updateChar(editingCharId, { curses: { ...c.curses, tinyHands: !c.curses?.tinyHands } });
});
$("ed-name-save").addEventListener("click", () => {
  const val = $("ed-name-input").value.trim();
  if (val) {
    updateChar(editingCharId, { name: val });
    showToast("Ім'я збережено", "success");
  }
});
$("ed-unbind-btn").addEventListener("click", () => {
  updateChar(editingCharId, { ownerId: null });
  showToast("Власника відв'язано", "info");
});
$("ed-reassign-btn").addEventListener("click", () => {
  const newOwner = $("ed-reassign-select").value;
  if (newOwner) {
    updateChar(editingCharId, { ownerId: newOwner });
    showToast("Власника перепризначено", "success");
  }
});
$("ed-delete-btn").addEventListener("click", async () => {
  if (!currentRoomCode) return;
  const targetId = editingCharId;
  if (pinnedCharId === targetId) {
    pinnedCharId = null;
    localStorage.removeItem("munchkin_pinned_char");
  }
  const ref = doc(db, "rooms", currentRoomCode);
  await runTransaction(db, async (tx) => {
    const snap = await tx.get(ref);
    if (!snap.exists()) return;
    const d = snap.data();
    const chars = (d.characters || []).filter((c) => c.id !== targetId);
    const nextOrder = (d.initiative?.order || []).filter((id) => id !== targetId);
    const nextActive = d.initiative?.activeCharId === targetId
      ? (nextOrder[0] || null)
      : (d.initiative?.activeCharId || nextOrder[0] || null);
    tx.update(ref, {
      characters: chars,
      initiative: {
        order: nextOrder,
        activeCharId: nextActive,
        turnPulseId: d.initiative?.turnPulseId || null,
        turnPulseOwnerId: d.initiative?.turnPulseOwnerId || null
      },
      serverPulseAt: serverTimestamp()
    });
  });
  $("modal-editor").classList.add("hidden");
  editingCharId = null;
  lastEditorStateHash = "";
});

// --- NEW CHARACTER MODAL ---
$("btn-add-char").addEventListener("click", () => {
  $("new-char-name").value = "";
  newCharAvatar = AVATARS[Math.floor(Math.random() * AVATARS.length)];
  newCharColor = COLORS[Math.floor(Math.random() * COLORS.length)];
  renderNewCharPickers();
  $("modal-new-char").classList.remove("hidden");
});

function renderNewCharPickers() {
  $("new-avatars-grid").innerHTML = AVATARS.map((av) => `
    <button data-av="${av}" class="avatar-btn ${newCharAvatar === av ? "selected" : ""}">
      <iconify-icon icon="${av}" class="text-xl"></iconify-icon>
    </button>
  `).join("");
  $("new-avatars-grid").querySelectorAll(".avatar-btn").forEach((b) => {
    b.addEventListener("click", () => { newCharAvatar = b.dataset.av; renderNewCharPickers(); });
  });

  $("new-colors-grid").innerHTML = COLORS.map((col) => `
    <button data-col="${col}" class="color-dot ${newCharColor === col ? "selected" : ""}" style="background:${col}"></button>
  `).join("");
  $("new-colors-grid").querySelectorAll(".color-dot").forEach((b) => {
    b.addEventListener("click", () => { newCharColor = b.dataset.col; renderNewCharPickers(); });
  });
}

$("btn-save-new-char").addEventListener("click", async () => {
  const name = $("new-char-name").value.trim();
  if (!name) return showToast("Введи ім'я персонажа", "warn");
  if (!currentRoomCode) return;

  const ref = doc(db, "rooms", currentRoomCode);
  const time = new Date(nowSynced()).toLocaleTimeString("uk-UA", { hour: "2-digit", minute: "2-digit" });

  await runTransaction(db, async (tx) => {
    const snap = await tx.get(ref);
    if (!snap.exists()) return;
    const d = snap.data();
    const existingChars = d.characters || [];
    const hasOwn = existingChars.some((c) => c.ownerId === myClientId);
    const newChar = {
      id: "c_" + Date.now(),
      name,
      ownerId: hasOwn ? null : myClientId,
      level: 1,
      gear: 0,
      wins: 0,
      sex: "m",
      races: ["Людина"],
      halfBreed: false,
      classes: [],
      superMunchkin: false,
      curses: { chicken: false, mirror: false, tinyHands: false },
      avatar: newCharAvatar,
      color: newCharColor
    };
    const nextChars = [...existingChars, newChar];
    const resolvedInit = resolveInitiativeState({ ...d, characters: nextChars });
    const history = [...(d.history || [])];
    history.unshift({ time, text: `Додано персонажа ${name}` });
    if (history.length > HISTORY_LIMIT) history.length = HISTORY_LIMIT;

    tx.update(ref, {
      characters: nextChars,
      initiative: {
        order: resolvedInit.order,
        activeCharId: resolvedInit.activeCharId,
        turnPulseId: d.initiative?.turnPulseId || null,
        turnPulseOwnerId: d.initiative?.turnPulseOwnerId || null
      },
      history,
      serverPulseAt: serverTimestamp()
    });
  });

  $("modal-new-char").classList.add("hidden");
});

// --- CURSE MODAL ---
$("btn-open-curse").addEventListener("click", () => {
  curseTargetId = null;
  $("curse-modal-title").textContent = "Кого проклинаємо?";
  $("curse-step-1").classList.remove("hidden");
  $("curse-step-2").classList.add("hidden");
  $("btn-orc-resist-curse").classList.add("hidden");

  if (hasExp2()) $("curse-choice-hands").classList.remove("hidden");
  else $("curse-choice-hands").classList.add("hidden");

  $("curse-step-1").innerHTML = (roomData.characters || []).map((c) => `
    <button data-target="${c.id}" class="w-full p-3 rounded-2xl bg-[#0b0f19] border border-slate-800 hover:border-fuchsia-500 flex items-center gap-3 transition">
      <iconify-icon icon="${c.avatar || AVATARS[0]}" class="text-2xl" style="color:${c.color}"></iconify-icon>
      <span class="font-bold text-white text-sm">${c.name}</span>
    </button>
  `).join("");

  $("curse-step-1").querySelectorAll("button").forEach((b) => {
    b.addEventListener("click", () => {
      curseTargetId = b.dataset.target;
      const t = roomData.characters.find((x) => x.id === curseTargetId);
      $("curse-modal-title").textContent = `Проклясти: ${t?.name}`;
      $("curse-step-1").classList.add("hidden");
      $("curse-step-2").classList.remove("hidden");

      if (isCharOrc(t)) {
        $("btn-orc-resist-curse").classList.remove("hidden");
      } else {
        $("btn-orc-resist-curse").classList.add("hidden");
      }
    });
  });

  $("modal-curse").classList.remove("hidden");
});

$("btn-orc-resist-curse").addEventListener("click", async () => {
  const target = roomData.characters.find((x) => x.id === curseTargetId);
  if (!target || !isCharOrc(target)) return;
  const actor = getClientDisplayName(myClientId);
  const nextLvl = Math.max(1, target.level - 1);
  const lostLvl = target.level > 1;

  await updateChar(
    curseTargetId,
    { level: nextLvl },
    lostLvl
      ? `${target.name} (Орк) скинув рівень до ${nextLvl} і проігнорував прокляття від ${actor}!`
      : `${target.name} (Орк) проігнорував прокляття від ${actor} (рівень вже 1)!`
  );

  $("modal-curse").classList.add("hidden");
  showToast(
    lostLvl ? `${target.name} скинув 1 рівень і проігнорував прокляття!` : `${target.name} проігнорував прокляття!`,
    "success"
  );
});

$("curse-back-btn").addEventListener("click", () => {
  $("curse-modal-title").textContent = "Кого проклинаємо?";
  $("curse-step-1").classList.remove("hidden");
  $("curse-step-2").classList.add("hidden");
  $("btn-orc-resist-curse").classList.add("hidden");
});

document.querySelectorAll(".curse-choice-btn").forEach((btn) => {
  btn.addEventListener("click", async () => {
    const type = btn.dataset.curse;
    if (type === "hands" && !hasExp2()) return;
    if (!currentRoomCode || !curseTargetId) return;

    const ref = doc(db, "rooms", currentRoomCode);
    const time = new Date(nowSynced()).toLocaleTimeString("uk-UA", { hour: "2-digit", minute: "2-digit" });
    let targetName = "";
    let targetOwnerId = null;

    await runTransaction(db, async (tx) => {
      const snap = await tx.get(ref);
      if (!snap.exists()) return;
      const d = snap.data();
      const target = (d.characters || []).find((x) => x.id === curseTargetId);
      if (!target) return;

      targetName = target.name;
      targetOwnerId = target.ownerId || null;
      const actor = getActorName(d, myClientId);
      const actorCharId = getActorCharId(d, myClientId);

      const stats = ensurePartyStats(d.partyStats);
      if (actorCharId) {
        getPlayerStatEntry(stats, actorCharId).cursesCast += 1;
      }

      let charPatch = null;
      let histText = "";
      if (type === "sex") {
        charPatch = { sex: target.sex === "f" ? "m" : "f" };
        histText = `${actor} кинув Зміну статі на ${target.name}!`;
      } else if (type === "chicken") {
        charPatch = { curses: { ...target.curses, chicken: true } };
        histText = `${actor} посадив Курку на голову ${target.name}!`;
      } else if (type === "mirror") {
        charPatch = { curses: { ...target.curses, mirror: true } };
        histText = `${actor} кинув Зле дзеркало на ${target.name}!`;
      } else if (type === "hands") {
        charPatch = { curses: { ...target.curses, tinyHands: true } };
        histText = `${actor} наклав Крихітні руцята на ${target.name}!`;
      }
      if (!charPatch) return;

      const nextChars = (d.characters || []).map((c) => c.id === curseTargetId ? { ...c, ...charPatch } : c);
      const history = [...(d.history || [])];
      history.unshift({ time, text: histText });
      if (history.length > HISTORY_LIMIT) history.length = HISTORY_LIMIT;

      tx.update(ref, {
        characters: nextChars,
        partyStats: stats,
        history,
        cursePulse: {
          key: `${curseTargetId}_${Date.now()}_${Math.random().toString(36).slice(2, 6)}`,
          targetOwnerId
        },
        serverPulseAt: serverTimestamp()
      });
    });

    $("modal-curse").classList.add("hidden");
    if (targetName) showToast(`Прокляття накладено на ${targetName}!`, "warn");
  });
});

// --- OTHER MODALS ---
function renderOnlineModal() {
  if (!roomData) return;
  const online = getOnlineClients();
  const amHost = isHost();

  $("online-users-list").innerHTML = online.map((uid) => {
    const c = (roomData.characters || []).find((x) => x.ownerId === uid);
    const isH = roomData.hostId === uid;
    const canTransfer = amHost && uid !== myClientId;

    return `
      <div class="flex items-center justify-between gap-2 p-2.5 rounded-xl bg-[#0b0f19] border border-slate-800">
        <div class="flex items-center gap-2.5 min-w-0">
          <div class="w-8 h-8 rounded-lg bg-slate-900 flex items-center justify-center shrink-0">
            <iconify-icon icon="${c?.avatar || "game-icons:person"}" class="text-lg" style="color:${c?.color || "#94a3b8"}"></iconify-icon>
          </div>
          <span class="text-sm font-bold text-white truncate">${c ? c.name : "Гість"}${uid === myClientId ? " (Ти)" : ""}</span>
        </div>
        <div class="flex items-center gap-1.5 shrink-0">
          ${isH ? `<span class="px-2 py-0.5 rounded-full bg-amber-500/15 text-amber-400 text-[10px] font-bold">Правитель</span>` : ""}
          ${canTransfer ? `<button data-transfer-uid="${uid}" class="btn-transfer-host px-2.5 py-1 rounded-lg bg-amber-500/20 hover:bg-amber-500/30 border border-amber-500/40 text-amber-300 text-[11px] font-bold transition">Передати титул</button>` : ""}
        </div>
      </div>
    `;
  }).join("");

  $("online-users-list").querySelectorAll(".btn-transfer-host").forEach((btn) => {
    btn.addEventListener("click", () => transferHostTo(btn.dataset.transferUid));
  });
}

$("btn-online-list").addEventListener("click", () => {
  renderOnlineModal();
  $("modal-online").classList.remove("hidden");
});

$("btn-room-qr").addEventListener("click", () => {
  $("qr-room-code-text").textContent = currentRoomCode;
  const box = $("qr-code-box");
  box.innerHTML = "";
  const link = `${location.origin}${location.pathname}?room=${currentRoomCode}`;
  new QRCode(box, { text: link, width: 180, height: 180 });
  $("modal-qr").classList.remove("hidden");
});

$("btn-copy-link").addEventListener("click", () => {
  const link = `${location.origin}${location.pathname}?room=${currentRoomCode}`;
  navigator.clipboard.writeText(link);
  showToast("Посилання скопійовано!", "success");
});

$("btn-rules").addEventListener("click", () => $("modal-rules").classList.remove("hidden"));
$("tab-rules-turn").addEventListener("click", () => {
  $("tab-rules-turn").classList.add("active");
  $("tab-rules-gold").classList.remove("active");
  $("rules-content-turn").classList.remove("hidden");
  $("rules-content-gold").classList.add("hidden");
});
$("tab-rules-gold").addEventListener("click", () => {
  $("tab-rules-gold").classList.add("active");
  $("tab-rules-turn").classList.remove("active");
  $("rules-content-gold").classList.remove("hidden");
  $("rules-content-turn").classList.add("hidden");
});

$("btn-history").addEventListener("click", () => {
  const hist = roomData.history || [];
  $("history-list").innerHTML = hist.length
    ? hist.map((h) => `<div class="p-2.5 rounded-xl bg-[#0b0f19] border border-slate-800 flex gap-2"><span class="text-slate-500 font-mono shrink-0">${h.time}</span><span class="text-slate-200">${h.text}</span></div>`).join("")
    : `<div class="text-slate-500 text-center py-4">Хроніка поки порожня</div>`;
  $("modal-history").classList.remove("hidden");
});

$("btn-reset-game").addEventListener("click", async () => {
  if (!isHost()) return;
  const resetChars = roomData.characters.map((c) => ({
    ...c, level: 1, gear: 0, races: ["Людина"], halfBreed: false, classes: [], superMunchkin: false, curses: { chicken: false, mirror: false, tinyHands: false }
  }));
  const order = resetChars.map((c) => c.id);
  await updateDoc(doc(db, "rooms", currentRoomCode), {
    characters: resetChars,
    initiative: {
      order,
      activeCharId: order[0] || null,
      turnPulseId: null,
      turnPulseOwnerId: null
    },
    cursePulse: null,
    battle: null,
    winner: null,
    partyStats: getEmptyPartyStats(),
    serverPulseAt: serverTimestamp()
  });
  pushHistory("Правитель почав нову партію (усіх скинуто до 1 рівня)");
  showToast("Нова партія розпочата!", "success");
});

$("btn-exit-room").addEventListener("click", () => $("modal-exit").classList.remove("hidden"));
$("btn-exit-confirm").addEventListener("click", leaveRoomVoluntarily);

// Close modals
document.querySelectorAll(".modal-close").forEach((btn) => {
  btn.addEventListener("click", () => {
    const bd = btn.closest(".modal-backdrop");
    if (!bd) return;
    bd.classList.add("hidden");
    if (bd.id === "modal-editor") {
      editingCharId = null;
      lastEditorStateHash = "";
    }
  });
});
document.querySelectorAll(".modal-backdrop").forEach((bd) => {
  bd.addEventListener("click", (e) => {
    if (e.target === bd) {
      bd.classList.add("hidden");
      if (bd.id === "modal-editor") {
        editingCharId = null;
        lastEditorStateHash = "";
      }
    }
  });
});

console.info(`[Манчкін Трекер] Завантажено версію ${APP_VERSION}`);
initLobby();
