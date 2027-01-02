/* ============================================================================
 * [round-app.js] Standalone 4-Player Golf Scorecard & GPS Nearest Course App
 * ============================================================================ */

var APP_BUILD_VERSION = "20261231ed";
var ROUND_STORAGE_KEY = "golf_round_active_v1";
var FREQUENT_PLAYERS_KEY = "golf_round_frequent_players_v1";
var DEFAULT_FALLBACK_COURSE_KEY = "baylands";
var FIREBASE_RTDB_URL = "https://golf-round-c775b-default-rtdb.firebaseio.com";

// Real-time room sharing state (Host sync / Teammate view-only)
var isLiveViewerMode = false;
var liveViewerRoomId = "";
var liveEventSource = null;
var livePollTimer = null;
var liveReconnectTimer = null;
var liveReconnectDelay = 3000;
var livePushTimer = null;
var liveViewerHasLoadedOnce = false;
var liveViewerLocalTeeSet = false;

// Shared globals expected by js/gps-map.js
var SELECTED_COURSE_KEY = "";
var ACTIVE_COURSE = {
  key: "",
  name: "",
  city: "",
  defaultTeeKey: "white",
  teeList: [],
  holes: []
};
var COURSE_DATA = [];
var COURSE_TEE_LIST = [];
var currentHole = 1;

var userGpsPos = null; // { lat, lon }
var roundState = null; // { courseKey, courseName, city, dateStr, teeKey, currentHole, players: [{name, scores[18]}], notes[18] }
var toastTimer = null;

function showToast(msg, durationMs) {
  var el = document.getElementById("toast");
  if (!el) return;
  el.textContent = String(msg || "");
  el.className = "show";
  if (toastTimer) clearTimeout(toastTimer);
  toastTimer = setTimeout(function () {
    el.className = "";
  }, durationMs || 2600);
}

function escapeHtmlText(str) {
  return String(str === null || str === undefined ? "" : str)
    .replace(/&/g, "&amp;")
    .replace(/</g, "&lt;")
    .replace(/>/g, "&gt;")
    .replace(/"/g, "&quot;");
}

function getTodayDateStr() {
  var d = new Date();
  var yyyy = d.getFullYear();
  var mm = ("0" + (d.getMonth() + 1)).slice(-2);
  var dd = ("0" + d.getDate()).slice(-2);
  return yyyy + "-" + mm + "-" + dd;
}

function calcMiles(lat1, lon1, lat2, lon2) {
  var R = 3958.7613;
  var dLat = (lat2 - lat1) * Math.PI / 180;
  var dLon = (lon2 - lon1) * Math.PI / 180;
  var a = Math.sin(dLat / 2) * Math.sin(dLat / 2) +
    Math.cos(lat1 * Math.PI / 180) * Math.cos(lat2 * Math.PI / 180) *
    Math.sin(dLon / 2) * Math.sin(dLon / 2);
  var c = 2 * Math.atan2(Math.sqrt(a), Math.sqrt(1 - a));
  return R * c;
}

function makeRoundId() {
  return "r_" + Date.now() + "_" + Math.random().toString(36).slice(2, 6);
}

function ensurePlayerArrays(rs) {
  if (!rs || !Array.isArray(rs.players)) return;
  if (!rs.roundId) {
    rs.roundId = makeRoundId();
  }
  var legacyDefaultMap = {
    "플레이어 1": "선수1",
    "플레이어 2": "선수2",
    "플레이어 3": "선수3",
    "플레이어 4": "선수4"
  };
  rs.players.forEach(function (p) {
    if (p && typeof p.name === "string" && legacyDefaultMap[p.name]) {
      p.name = legacyDefaultMap[p.name];
    }
    if (!Array.isArray(p.scores) || p.scores.length !== 18) {
      p.scores = new Array(18).fill("");
    }
    if (!Array.isArray(p.bets) || p.bets.length !== 18) {
      p.bets = new Array(18).fill("");
    }
    if (p.team !== "red" && p.team !== "blue") {
      p.team = "";
    }
    var hVal = Math.round(Number(p.hdcp) || 0);
    p.hdcp = (isFinite(hVal) && hVal > 0) ? Math.min(18, hVal) : 0;
  });
  ensureBetManualHoles(rs);
  ensureHoleBonuses(rs);
  ensureHoleDraws(rs);
  ensureHoleMultipliers(rs);
}

function createEmptyHoleMultipliers() {
  return new Array(18).fill(1);
}

function ensureHoleMultipliers(state) {
  if (!state) return createEmptyHoleMultipliers();
  var out = [];
  for (var i = 0; i < 18; i++) {
    var raw = Array.isArray(state.holeMultipliers) ? state.holeMultipliers[i] : 1;
    var n = Math.round(Number(raw));
    if (!isFinite(n) || n < 1) n = 1;
    if (n > 10) n = 10;
    out.push(n);
  }
  state.holeMultipliers = out;
  return out;
}

function getHoleMultiplier(state, hIdx) {
  var st = state || roundState;
  if (!st) return 1;
  var cfg = ensureGameConfig(st);
  if (cfg.mode !== "team" || cfg.teamType === "draw") return 1;
  var mults = ensureHoleMultipliers(st);
  var idx = Math.max(0, Math.min(17, Number(hIdx) || 0));
  return mults[idx] || 1;
}

function createEmptyHoleDraws() {
  return new Array(18).fill(null);
}

function ensureHoleDraws(state) {
  if (!state) return createEmptyHoleDraws();
  var out = [];
  for (var i = 0; i < 18; i++) {
    var src = (Array.isArray(state.holeDraws) && Array.isArray(state.holeDraws[i])) ? state.holeDraws[i] : null;
    if (!src) {
      out.push(null);
    } else {
      var clean = src.map(function (v) {
        return (v === "red" || v === "green" || v === "black") ? v : "";
      });
      out.push(clean);
    }
  }
  state.holeDraws = out;
  return out;
}

function createEmptyHoleBonuses() {
  var arr = [];
  for (var i = 0; i < 18; i++) arr.push({ near: -1, long: -1 });
  return arr;
}

function ensureHoleBonuses(state) {
  if (!state) return createEmptyHoleBonuses();
  var maxLen = Array.isArray(state.players) ? state.players.length : 4;
  var out = [];
  for (var i = 0; i < 18; i++) {
    var src = (Array.isArray(state.holeBonuses) && state.holeBonuses[i] && typeof state.holeBonuses[i] === "object")
      ? state.holeBonuses[i]
      : null;
    var nIdx = (src && src.near !== undefined && src.near !== null && src.near !== "") ? Math.round(Number(src.near)) : -1;
    var lIdx = (src && src.long !== undefined && src.long !== null && src.long !== "") ? Math.round(Number(src.long)) : -1;
    if (!isFinite(nIdx) || nIdx < 0 || nIdx >= maxLen) nIdx = -1;
    if (!isFinite(lIdx) || lIdx < 0 || lIdx >= maxLen) lIdx = -1;
    out.push({ near: nIdx, long: lIdx });
  }
  state.holeBonuses = out;
  return out;
}

function ensureBetManualHoles(state) {
  if (!state) return new Array(18).fill(false);
  if (!Array.isArray(state.betManualHoles) || state.betManualHoles.length !== 18) {
    var arr = [];
    for (var i = 0; i < 18; i++) {
      arr.push(!!(state.betManualHoles && state.betManualHoles[i]));
    }
    state.betManualHoles = arr;
  } else {
    for (var j = 0; j < 18; j++) {
      state.betManualHoles[j] = !!state.betManualHoles[j];
    }
  }
  return state.betManualHoles;
}

function getTeamDotHtml(team) {
  if (team === "red") return '<span class="team-dot red" aria-label="A팀"></span>';
  if (team === "blue") return '<span class="team-dot blue" aria-label="B팀"></span>';
  return "";
}

function getTeamPrefixText(team) {
  if (team === "red") return "🔴 ";
  if (team === "blue") return "🔵 ";
  return "";
}

function getGameBetUnitSuffix(state) {
  var cfg = ensureGameConfig(state);
  if (cfg.mode === "skins") return "불";
  if (cfg.mode === "team") return "점";
  return "";
}

function buildMiniDrawTubeSvg(w, h) {
  w = w || 10;
  h = h || 17;
  return '<svg class="draw-tube-mini-svg" width="' + w + '" height="' + h + '" viewBox="0 0 40 70" fill="none" xmlns="http://www.w3.org/2000/svg" aria-hidden="true">' +
    '<path d="M11 11 C11 4.5, 29 4.5, 29 11 Z" fill="#ffb703" stroke="#c2410c" stroke-width="1.6"/>' +
    '<rect x="6" y="10" width="28" height="6.5" rx="2.2" fill="#ff922b" stroke="#c2410c" stroke-width="1.6"/>' +
    '<path d="M8.5 16.5 H31.5 L30 62.5 C30 65.5, 10 65.5, 10 62.5 Z" fill="#ff7b00" stroke="#c2410c" stroke-width="1.6"/>' +
    '<rect x="11.5" y="17.5" width="3.2" height="44" rx="1.6" fill="rgba(255,255,255,0.38)"/>' +
    '<polygon points="15.5,31 24.5,31 20,41" fill="none" stroke="#111111" stroke-width="2.2" stroke-linejoin="round"/>' +
    '<rect x="9.6" y="53.5" width="20.8" height="2.8" fill="#111111"/>' +
    '<rect x="9.9" y="58" width="20.2" height="2.8" fill="#111111"/>' +
    '</svg>';
}

function getBetModeDisplayInfo(state) {
  var cfg = state ? ensureGameConfig(state) : null;
  var m = cfg ? cfg.mode : "none";
  if (m === "team") {
    if (cfg.teamType === "draw") {
      return { name: "뽑기", icon: "", iconHtml: buildMiniDrawTubeSvg(10, 17), isDraw: true, sumLabel: "뽑기합" };
    }
    return { name: "팀전", icon: "👥", iconHtml: "👥", isDraw: false, sumLabel: "팀전합" };
  }
  if (m === "skins") return { name: "스킨스", icon: "🏆", iconHtml: "🏆", isDraw: false, sumLabel: "스킨스합" };
  return { name: "내기", icon: "💰", iconHtml: "💰", isDraw: false, sumLabel: "내기합" };
}

function isNoneScoreBetMirror(state) {
  var st = state || roundState;
  if (!st) return false;
  return ensureGameConfig(st).mode === "none";
}

function isFixedTeamDisplayActive(state) {
  var cfg = ensureGameConfig(state);
  if (cfg.mode === "skins") return false;
  if (cfg.mode === "team" && cfg.teamType === "draw") return false;
  return true;
}

function calcTeamBetTotals(players, state) {
  var res = { hasTeams: false, redSum: 0, redCount: 0, blueSum: 0, blueCount: 0 };
  if (state && !isFixedTeamDisplayActive(state)) return res;
  var cfg = state ? ensureGameConfig(state) : null;
  var redPlayers = [];
  var bluePlayers = [];
  (players || []).forEach(function (p) {
    if (p.team === "red") {
      res.hasTeams = true;
      res.redCount++;
      redPlayers.push(p);
    } else if (p.team === "blue") {
      res.hasTeams = true;
      res.blueCount++;
      bluePlayers.push(p);
    }
  });
  if (cfg && cfg.mode === "team" && cfg.teamType !== "draw") {
    for (var h = 0; h < 18; h++) {
      var rVals = [];
      redPlayers.forEach(function (p) {
        var v = normalizeBetVal(Array.isArray(p.bets) ? p.bets[h] : "");
        if (typeof v === "number") rVals.push(v);
      });
      if (rVals.length > 0) res.redSum += Math.max.apply(null, rVals);

      var bVals = [];
      bluePlayers.forEach(function (p) {
        var v2 = normalizeBetVal(Array.isArray(p.bets) ? p.bets[h] : "");
        if (typeof v2 === "number") bVals.push(v2);
      });
      if (bVals.length > 0) res.blueSum += Math.max.apply(null, bVals);
    }
  } else {
    redPlayers.forEach(function (p) {
      var bs = calcPlayerBetSummary(p);
      if (bs.filled > 0) res.redSum += bs.sum;
    });
    bluePlayers.forEach(function (p) {
      var bs2 = calcPlayerBetSummary(p);
      if (bs2.filled > 0) res.blueSum += bs2.sum;
    });
  }
  res.redSum = Math.round(res.redSum * 100) / 100;
  res.blueSum = Math.round(res.blueSum * 100) / 100;
  return res;
}

function isFixedTeamBetBoard(state) {
  if (!state || !Array.isArray(state.players)) return false;
  var cfg = ensureGameConfig(state);
  if (cfg.mode !== "team" || cfg.teamType === "draw") return false;
  var hasRed = false;
  var hasBlue = false;
  for (var i = 0; i < state.players.length; i++) {
    if (state.players[i].team === "red") hasRed = true;
    else if (state.players[i].team === "blue") hasBlue = true;
  }
  return hasRed && hasBlue;
}

function getFixedTeamBetRows(state) {
  if (!isFixedTeamBetBoard(state)) return null;
  var defs = [
    { key: "red", dot: "🔴", label: "A팀" },
    { key: "blue", dot: "🔵", label: "B팀" }
  ];
  return defs.map(function (def) {
    var members = [];
    var memberNames = [];
    (state.players || []).forEach(function (p, idx) {
      if (p.team === def.key) {
        members.push(idx);
        memberNames.push(p.name);
      }
    });
    var holeVals = [];
    var totalSum = 0;
    var filled = 0;
    for (var h = 0; h < 18; h++) {
      var vals = [];
      for (var mi = 0; mi < members.length; mi++) {
        var pl = state.players[members[mi]];
        var v = normalizeBetVal(Array.isArray(pl.bets) ? pl.bets[h] : "");
        if (typeof v === "number") vals.push(v);
      }
      if (vals.length > 0) {
        var teamVal = Math.max.apply(null, vals);
        holeVals.push(teamVal);
        totalSum += teamVal;
        filled++;
      } else {
        holeVals.push("");
      }
    }
    totalSum = Math.round(totalSum * 100) / 100;
    if (Object.is(totalSum, -0)) totalSum = 0;
    return {
      key: def.key,
      dot: def.dot,
      label: def.label,
      members: members,
      memberNames: memberNames,
      holeVals: holeVals,
      totalSum: totalSum,
      filled: filled
    };
  });
}

function getHoleTeamGroups(state, hIdx) {
  if (!state || !Array.isArray(state.players)) return null;
  var cfg = ensureGameConfig(state);
  if (cfg.mode !== "team") return null;
  var pars = (typeof getOfficialPars === "function") ? getOfficialPars() : [];
  var hPar = Number(pars[hIdx]) || 4;
  var jokerInfo = JOKER_PRESETS[cfg.jokerPreset] || JOKER_PRESETS.bogey;
  var jokerGross = Math.max(1, hPar + jokerInfo.diff);

  var isDraw = (cfg.teamType === "draw");
  var drawRow = isDraw ? getEffectiveHoleDrawInfo(state, hIdx).draw : null;
  if (isDraw && !Array.isArray(drawRow)) return null;
  var jokerTeamCol = isDraw ? getDrawJokerTeamColor(drawRow) : "";

  var teamA = { key: "red", dot: "🔴", label: isDraw ? "빨강팀" : "A팀", memberIndices: [], members: [], holeVal: "" };
  var teamB = { key: isDraw ? "green" : "blue", dot: isDraw ? "🟢" : "🔵", label: isDraw ? "녹색팀" : "B팀", memberIndices: [], members: [], holeVal: "" };

  for (var i = 0; i < state.players.length; i++) {
    var p = state.players[i];
    var target = null;
    var isJoker = false;
    if (isDraw) {
      var tip = drawRow[i];
      if (tip === "red") target = teamA;
      else if (tip === "green") target = teamB;
      else if (tip === "black") {
        isJoker = true;
        target = (jokerTeamCol === "red") ? teamA : teamB;
      }
    } else {
      if (p.team === "red") target = teamA;
      else if (p.team === "blue") target = teamB;
    }
    if (!target) continue;
    var rawSc = normalizeScoreVal(Array.isArray(p.scores) ? p.scores[hIdx] : "");
    var gross = (rawSc === "") ? null : (hPar + rawSc);
    target.memberIndices.push(i);
    target.members.push({ idx: i, name: p.name, gross: gross, isJoker: isJoker, jokerGross: jokerGross });
  }

  if (teamA.memberIndices.length === 0 || teamB.memberIndices.length === 0) return null;

  [teamA, teamB].forEach(function (tg) {
    var vals = [];
    for (var mi = 0; mi < tg.memberIndices.length; mi++) {
      var pl = state.players[tg.memberIndices[mi]];
      var bv = normalizeBetVal(Array.isArray(pl.bets) ? pl.bets[hIdx] : "");
      if (typeof bv === "number") vals.push(bv);
    }
    if (vals.length > 0) {
      var picked = Math.max.apply(null, vals);
      tg.holeVal = Object.is(picked, -0) ? 0 : picked;
    }
  });

  return [teamA, teamB];
}

function createDefaultRoundState(courseKey) {
  var entry = getCourseManifestEntry(courseKey) || (window.COURSE_MANIFEST && window.COURSE_MANIFEST[0]) || null;
  var key = entry ? entry.key : DEFAULT_FALLBACK_COURSE_KEY;
  return {
    roundId: makeRoundId(),
    courseKey: key,
    courseName: entry ? entry.name : "Baylands Golf Links",
    city: entry ? (entry.city || "") : "",
    dateStr: getTodayDateStr(),
    teeKey: "white",
    currentHole: 1,
    players: [
      { name: "선수1", team: "", hdcp: 0, scores: new Array(18).fill(""), bets: new Array(18).fill("") },
      { name: "선수2", team: "", hdcp: 0, scores: new Array(18).fill(""), bets: new Array(18).fill("") },
      { name: "선수3", team: "", hdcp: 0, scores: new Array(18).fill(""), bets: new Array(18).fill("") },
      { name: "선수4", team: "", hdcp: 0, scores: new Array(18).fill(""), bets: new Array(18).fill("") }
    ],
    notes: new Array(18).fill(""),
    betManualHoles: new Array(18).fill(false),
    holeBonuses: createEmptyHoleBonuses(),
    holeDraws: createEmptyHoleDraws(),
    holeMultipliers: createEmptyHoleMultipliers(),
    gameConfig: { mode: "none", skinsUnit: 1, skinsCarryOver: true, skinsUseHdcp: true, nearBonus: 1, nearCount: 1, longBonus: 1, longCount: 1, teamType: "mul", jokerPreset: "bogey", drawCalc: "add", teamCarryOver: true, teamUseHdcp: false }
  };
}

function getDrawJokerTeamColor(drawnSticks) {
  var r = 0;
  var g = 0;
  if (Array.isArray(drawnSticks)) {
    for (var i = 0; i < drawnSticks.length; i++) {
      if (drawnSticks[i] === "red") r++;
      else if (drawnSticks[i] === "green") g++;
    }
  }
  return (r <= g) ? "red" : "green";
}

function flattenDrawForCarry(drawnSticks) {
  if (!Array.isArray(drawnSticks)) return null;
  var joinCol = getDrawJokerTeamColor(drawnSticks);
  return drawnSticks.map(function (tip) {
    return (tip === "black") ? joinCol : tip;
  });
}

function buildMiniBlackStickSvg(w, h) {
  w = w || 28;
  h = h || 10;
  return '<svg width="' + w + '" height="' + h + '" viewBox="0 0 136 24" fill="none" xmlns="http://www.w3.org/2000/svg" aria-hidden="true" style="flex-shrink:0;vertical-align:middle;">' +
    '<path d="M12 2.5 H127 C131.5 2.5, 134 6.5, 134 12 C134 17.5, 131.5 21.5, 127 21.5 H12 Z" fill="#ff7b00" stroke="#c2410c" stroke-width="1.2"/>' +
    '<path d="M16 4.8 H126 C128.5 4.8, 130 6.2, 130.5 8 H16 Z" fill="#ffb347" opacity="0.72"/>' +
    '<line x1="25" y1="3.4" x2="25" y2="20.6" stroke="#c2410c" stroke-width="1.3" opacity="0.55"/>' +
    '<line x1="30" y1="3.4" x2="30" y2="20.6" stroke="#c2410c" stroke-width="1.3" opacity="0.55"/>' +
    '<ellipse cx="11.5" cy="12" rx="9" ry="9.5" fill="#ff922b" stroke="#c2410c" stroke-width="1.3"/>' +
    '<ellipse cx="11.5" cy="12" rx="5.8" ry="6.2" fill="#1c1e21"/>' +
    '</svg>';
}

var JOKER_PRESETS = {
  birdie: { label: "버디", diff: -1 },
  par: { label: "파", diff: 0 },
  bogey: { label: "보기", diff: 1 },
  double: { label: "더블", diff: 2 }
};

var TEAM_TYPE_LABELS = {
  mul: "곱하기",
  add: "더하기",
  fourball: "베스트볼",
  highlow: "하이-로우",
  draw: "뽑기"
};

var TEAM_TYPE_DESCS = {
  mul: "팀 타수 곱으로 홀별 승부(A팀: 4,6점, B팀: 5,5점, A팀 승)",
  add: "팀 타수 합으로 홀별 승부(A팀: 4,6점, B팀: 5,5점, 비김)",
  fourball: "팀 내 더 잘 친 사람 1명의 스코어로 홀별 승부. (2:1, 3:1 승부도 가능)",
  highlow: "매 홀 팀 내 최저타(잘 친 사람)끼리 1점 + 최고타(못 친 사람)끼리 1점으로 총 2점 승부",
  draw: "매 홀 뽑기통으로 2:2 팀을 랜덤 결성해 승부 (이월 ON 시 팀 유지)"
};

function ensureGameConfig(state) {
  if (!state) return { mode: "none", skinsUnit: 1, skinsCarryOver: true, skinsUseHdcp: true, nearBonus: 1, nearCount: 1, longBonus: 1, longCount: 1, teamType: "mul", jokerPreset: "bogey", drawCalc: "add", teamCarryOver: true, teamUseHdcp: false };
  if (!state.gameConfig || typeof state.gameConfig !== "object") {
    state.gameConfig = { mode: "none", skinsUnit: 1, skinsCarryOver: true, skinsUseHdcp: true, nearBonus: 1, nearCount: 1, longBonus: 1, longCount: 1, teamType: "mul", jokerPreset: "bogey", drawCalc: "add", teamCarryOver: true, teamUseHdcp: false };
  }
  var m = state.gameConfig.mode;
  state.gameConfig.mode = (m === "skins" || m === "team" || m === "manual") ? m : "none";
  var tt = state.gameConfig.teamType;
  state.gameConfig.teamType = (tt && TEAM_TYPE_DESCS[tt]) ? tt : "mul";
  var jp = state.gameConfig.jokerPreset;
  state.gameConfig.jokerPreset = (jp && JOKER_PRESETS[jp]) ? jp : "bogey";
  state.gameConfig.drawCalc = (state.gameConfig.drawCalc === "mul") ? "mul" : "add";
  state.gameConfig.teamCarryOver = (state.gameConfig.teamCarryOver !== false);
  state.gameConfig.teamUseHdcp = (state.gameConfig.teamUseHdcp === true);
  var u = Number(state.gameConfig.skinsUnit);
  state.gameConfig.skinsUnit = (isFinite(u) && u > 0) ? Math.round(u * 100) / 100 : 1;
  state.gameConfig.skinsCarryOver = (state.gameConfig.skinsCarryOver !== false);
  state.gameConfig.skinsUseHdcp = (state.gameConfig.skinsUseHdcp !== false);
  var nbRaw = state.gameConfig.nearBonus;
  var nb = (nbRaw === undefined || nbRaw === null || nbRaw === "") ? NaN : Number(nbRaw);
  state.gameConfig.nearBonus = (isFinite(nb) && nb >= 0) ? Math.round(nb * 100) / 100 : 1;
  var lbRaw = state.gameConfig.longBonus;
  var lb = (lbRaw === undefined || lbRaw === null || lbRaw === "") ? NaN : Number(lbRaw);
  state.gameConfig.longBonus = (isFinite(lb) && lb >= 0) ? Math.round(lb * 100) / 100 : 1;
  var ncRaw = state.gameConfig.nearCount;
  var nc = (ncRaw === undefined || ncRaw === null || ncRaw === "") ? NaN : Number(ncRaw);
  state.gameConfig.nearCount = isFinite(nc) ? Math.max(0, Math.min(18, Math.round(nc))) : 1;
  var lcRaw = state.gameConfig.longCount;
  var lc = (lcRaw === undefined || lcRaw === null || lcRaw === "") ? NaN : Number(lcRaw);
  state.gameConfig.longCount = isFinite(lc) ? Math.max(0, Math.min(18, Math.round(lc))) : 1;
  return state.gameConfig;
}

function calcHoleBonusDeltas(state, holeIdx0) {
  var N = (state && Array.isArray(state.players)) ? state.players.length : 0;
  var deltas = new Array(N).fill(0);
  if (N < 1) return { hasAny: false, deltas: deltas };
  var cfg = ensureGameConfig(state);
  var hb = ensureHoleBonuses(state)[holeIdx0] || { near: -1, long: -1 };
  var hasAny = false;
  if (cfg.nearBonus > 0 && cfg.nearCount > 0 && hb.near >= 0 && hb.near < N) {
    hasAny = true;
    deltas[hb.near] += cfg.nearBonus;
  }
  if (cfg.longBonus > 0 && cfg.longCount > 0 && hb.long >= 0 && hb.long < N) {
    hasAny = true;
    deltas[hb.long] += cfg.longBonus;
  }
  for (var k = 0; k < N; k++) {
    deltas[k] = Math.round(deltas[k] * 100) / 100;
    if (Object.is(deltas[k], -0)) deltas[k] = 0;
  }
  return { hasAny: hasAny, deltas: deltas };
}

function calcSkinsPotSummary(state) {
  var cfg = ensureGameConfig(state);
  var players = (state && Array.isArray(state.players)) ? state.players : [];
  var N = players.length;
  var bonuses = ensureHoleBonuses(state);
  var nearUsed = 0;
  var longUsed = 0;
  for (var h = 0; h < 18; h++) {
    if (cfg.nearBonus > 0 && cfg.nearCount > 0 && bonuses[h] && bonuses[h].near >= 0 && bonuses[h].near < N) nearUsed++;
    if (cfg.longBonus > 0 && cfg.longCount > 0 && bonuses[h] && bonuses[h].long >= 0 && bonuses[h].long < N) longUsed++;
  }
  var totalAwarded = 0;
  players.forEach(function (p) {
    var bs = calcPlayerBetSummary(p);
    if (bs.filled > 0) totalAwarded += bs.sum;
  });
  totalAwarded = Math.round(totalAwarded * 100) / 100;
  var totalPot = Math.round((18 * cfg.skinsUnit + cfg.nearBonus * cfg.nearCount + cfg.longBonus * cfg.longCount) * 100) / 100;
  var perPlayer = N > 0 ? Math.round((totalPot / N) * 100) / 100 : 0;
  return {
    totalPot: totalPot,
    perPlayer: perPlayer,
    totalAwarded: totalAwarded,
    nearCount: cfg.nearCount,
    longCount: cfg.longCount,
    nearUsed: nearUsed,
    longUsed: longUsed
  };
}

function getOfficialHoleHdcps() {
  if (Array.isArray(COURSE_DATA) && COURSE_DATA.length === 18) {
    var list = [];
    var seen = {};
    var ok = true;
    for (var i = 0; i < 18; i++) {
      var hv = Number(COURSE_DATA[i] && COURSE_DATA[i].hdcp);
      if (!isFinite(hv) || hv < 1 || hv > 18 || seen[hv]) {
        ok = false;
        break;
      }
      seen[hv] = true;
      list.push(Math.round(hv));
    }
    if (ok) return list;
  }
  // Fallback for the rare courses without official hdcp numbers: rank by active tee yardage (longest = 1)
  var teeObj = getActiveTeeObj();
  if (teeObj && Array.isArray(teeObj.yds) && teeObj.yds.length === 18) {
    var indexed = teeObj.yds.map(function (y, idx) { return { idx: idx, y: Number(y) || 0 }; });
    indexed.sort(function (a, b) { return b.y - a.y || a.idx - b.idx; });
    var ranks = new Array(18);
    for (var r = 0; r < 18; r++) ranks[indexed[r].idx] = r + 1;
    return ranks;
  }
  return [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18];
}

function getPlayerHoleHdcpStrokes(state, pIdx, holeIdx0) {
  if (!state || !Array.isArray(state.players) || !state.players[pIdx]) return 0;
  var cfg = ensureGameConfig(state);
  var hdcpActive = (cfg.mode === "skins" && !!cfg.skinsUseHdcp) || (cfg.mode === "team" && !!cfg.teamUseHdcp);
  if (!hdcpActive) return 0;
  var players = state.players;
  if (players.length < 2) return 0;
  var myH = Math.max(0, Math.min(18, Math.round(Number(players[pIdx].hdcp) || 0)));
  if (myH <= 0) return 0;
  var hdcps = getOfficialHoleHdcps();
  var holeSi = hdcps[holeIdx0] || (holeIdx0 + 1);
  return (holeSi <= myH) ? 1 : 0;
}

function recalcSkinsBets(state) {
  if (!state || !Array.isArray(state.players)) return [];
  ensurePlayerArrays(state);
  var manualHoles = ensureBetManualHoles(state);
  var bonuses = ensureHoleBonuses(state);
  var pars = getOfficialPars();
  var cfg = ensureGameConfig(state);
  var unit = cfg.skinsUnit;
  var carryOver = cfg.skinsCarryOver;
  var useHdcp = cfg.skinsUseHdcp;
  var N = state.players.length;
  var results = [];
  function buildBonusReasonTail(hIdx) {
    var hb = bonuses[hIdx];
    if (!hb) return "";
    var bParts = [];
    if (cfg.nearBonus > 0 && cfg.nearCount > 0 && hb.near >= 0 && hb.near < N) {
      bParts.push("🎯니어 " + state.players[hb.near].name + " +" + cfg.nearBonus + "불");
    }
    if (cfg.longBonus > 0 && cfg.longCount > 0 && hb.long >= 0 && hb.long < N) {
      bParts.push("🚀롱기 " + state.players[hb.long].name + " +" + cfg.longBonus + "불");
    }
    return bParts.length > 0 ? (" · " + bParts.join(" · ")) : "";
  }
  if (N < 2) {
    for (var z = 0; z < 18; z++) {
      if (!manualHoles[z]) {
        state.players.forEach(function (p) { p.bets[z] = ""; });
      }
      results.push({
        status: manualHoles[z] ? "manual" : "incomplete",
        carryBefore: 0,
        carryAfter: 0,
        reason: manualHoles[z] ? "✏️ 수동 수정됨" : "⏳ 전원 스코어 입력 대기"
      });
    }
    return results;
  }

  var carry = 0;
  for (var h = 0; h < 18; h++) {
    if (manualHoles[h]) {
      var bonusM = calcHoleBonusDeltas(state, h);
      var manualAwarded = false;
      for (var mIdx = 0; mIdx < N; mIdx++) {
        var mv = normalizeBetVal(state.players[mIdx].bets[h]);
        var skinOnly = (typeof mv === "number") ? (mv - bonusM.deltas[mIdx]) : 0;
        if (skinOnly > 0) {
          manualAwarded = true;
          break;
        }
      }
      var carryBeforeM = carry;
      if (manualAwarded) carry = 0;
      results.push({ status: "manual", carryBefore: carryBeforeM, carryAfter: carry, reason: "✏️ 수동 수정됨" });
      continue;
    }

    var allFilled = true;
    var minVal = Infinity;
    var effScores = [];
    var grossStrokes = [];
    var netStrokes = [];
    var gives = [];
    var hPar = Number(pars[h]) || 4;
    for (var i = 0; i < N; i++) {
      var v = normalizeScoreVal(state.players[i].scores[h]);
      if (v === "") {
        allFilled = false;
        break;
      }
      var strokeGive = useHdcp ? getPlayerHoleHdcpStrokes(state, i, h) : 0;
      var gross = hPar + v;
      var net = Math.max(1, gross - strokeGive);
      effScores.push(net);
      grossStrokes.push(gross);
      netStrokes.push(net);
      gives.push(strokeGive);
      if (net < minVal) minVal = net;
    }

    var bonusTail = buildBonusReasonTail(h);
    if (!allFilled) {
      var bonusInc = calcHoleBonusDeltas(state, h);
      for (var i2 = 0; i2 < N; i2++) {
        state.players[i2].bets[h] = (bonusInc.hasAny && bonusInc.deltas[i2] !== 0) ? bonusInc.deltas[i2] : "";
      }
      results.push({
        status: "incomplete",
        carryBefore: carry,
        carryAfter: carry,
        reason: "⏳ 전원 스코어 입력 대기" + (carryOver && carry > 0 ? (" (이월 " + carry + "스킨 대기)") : "") + bonusTail
      });
      continue;
    }

    var winners = [];
    for (var i3 = 0; i3 < N; i3++) {
      if (effScores[i3] === minVal) winners.push(i3);
    }

    var bonus = calcHoleBonusDeltas(state, h);
    if (winners.length === 1) {
      var winnerIdx = winners[0];
      var carryBefore = carry;
      var skinsWon = 1 + carry;
      var win = Math.round(unit * skinsWon * 100) / 100;
      for (var i4 = 0; i4 < N; i4++) {
        var baseVal = (i4 === winnerIdx) ? win : 0;
        var totalVal = Math.round((baseVal + bonus.deltas[i4]) * 100) / 100;
        if (Object.is(totalVal, -0)) totalVal = 0;
        state.players[i4].bets[h] = totalVal;
      }
      var wStroke = gives[winnerIdx] > 0
        ? (netStrokes[winnerIdx] + "(" + grossStrokes[winnerIdx] + "-" + gives[winnerIdx] + ")")
        : String(netStrokes[winnerIdx]);
      var wReason = "🏆 " + state.players[winnerIdx].name + " 단독 최저 " + wStroke + "타 → " + formatSignedBet(win) + "불" +
        (carryBefore > 0 ? (" (이월 " + carryBefore + " 포함)") : "") + bonusTail;
      results.push({ status: "win", winnerIdx: winnerIdx, skinsWon: skinsWon, potWin: win, carryAfter: 0, reason: wReason });
      carry = 0;
    } else {
      var tieNet = netStrokes[winners[0]];
      var tieLabels = winners.map(function (wi) {
        return gives[wi] > 0
          ? (state.players[wi].name + "(" + grossStrokes[wi] + "-" + gives[wi] + ")")
          : state.players[wi].name;
      });
      if (!carryOver || h === 17) {
        var carryBeforeS = carry;
        var skinsSplit = 1 + carry;
        var potSplit = Math.round(unit * skinsSplit * 100) / 100;
        var splitEach = Math.round((potSplit / winners.length) * 100) / 100;
        var winSet = {};
        winners.forEach(function (wi) { winSet[wi] = true; });
        for (var i5 = 0; i5 < N; i5++) {
          var baseS = winSet[i5] ? splitEach : 0;
          var totalS = Math.round((baseS + bonus.deltas[i5]) * 100) / 100;
          if (Object.is(totalS, -0)) totalS = 0;
          state.players[i5].bets[h] = totalS;
        }
        carry = 0;
        var sReason = "🤝 공동 1등 분할 (최저 " + tieNet + "타: " + tieLabels.join(", ") + ") → 각 " + formatSignedBet(splitEach) + "불" +
          (carryBeforeS > 0 ? (" (18H 이월 " + carryBeforeS + " 포함)") : "") + bonusTail;
        results.push({ status: "split", winners: winners, skinsWon: skinsSplit, potWin: potSplit, splitEach: splitEach, carryAfter: 0, reason: sReason });
      } else {
        for (var i6 = 0; i6 < N; i6++) {
          state.players[i6].bets[h] = bonus.hasAny ? bonus.deltas[i6] : 0;
        }
        carry += 1;
        var tReason = "🤝 동타 (최저 " + tieNet + "타: " + tieLabels.join(", ") + ") → 다음 홀 이월 · 누적 " + carry + "스킨" + bonusTail;
        results.push({ status: "tie", carryAfter: carry, reason: tReason });
      }
    }
  }
  return results;
}

function recalcTeamBets(state, dryRun) {
  if (!state || !Array.isArray(state.players)) return [];
  ensurePlayerArrays(state);
  var manualHoles = ensureBetManualHoles(state);
  var draws = ensureHoleDraws(state);
  var mults = ensureHoleMultipliers(state);
  var cfg = ensureGameConfig(state);
  var pars = getOfficialPars();
  var type = cfg.teamType;
  var carryOver = cfg.teamCarryOver;
  var useHdcp = cfg.teamUseHdcp;
  var jokerInfo = JOKER_PRESETS[cfg.jokerPreset] || JOKER_PRESETS.bogey;
  var N = state.players.length;
  var results = [];
  var carry = 0;
  var carryDraw = null;
  var carryFromHole = 0;
  var carryBest = 0;
  var carryWorst = 0;

  for (var h = 0; h < 18; h++) {
    var holeMult = (type !== "draw") ? (mults[h] || 1) : 1;
    var carryBeforeHole = carry;
    var isCarriedDraw = (type === "draw" && carryOver && carry > 0 && Array.isArray(carryDraw) && carryDraw.length >= 2);
    var holeCarryFrom = isCarriedDraw ? carryFromHole : 0;
    var d = (type === "draw") ? (isCarriedDraw ? carryDraw : draws[h]) : null;

    if (manualHoles[h]) {
      var teamManualAwarded = false;
      for (var tmIdx = 0; tmIdx < N; tmIdx++) {
        var tmv = normalizeBetVal(state.players[tmIdx].bets[h]);
        if (typeof tmv === "number" && tmv > 0) {
          teamManualAwarded = true;
          break;
        }
      }
      if (teamManualAwarded) {
        carry = 0;
        carryDraw = null;
        carryFromHole = 0;
        carryBest = 0;
        carryWorst = 0;
      }
      results.push({
        status: "manual",
        reason: "✏️ 수동 수정됨",
        effectiveDraw: Array.isArray(d) ? d : null,
        carriedDraw: isCarriedDraw,
        carryFromHole: holeCarryFrom,
        carryBefore: carryBeforeHole
      });
      continue;
    }

    var teamA = [];
    var teamB = [];
    var jokerIdx = -1;
    if (type === "draw") {
      if (!Array.isArray(d) || d.length < 2) {
        if (!dryRun) {
          for (var c0 = 0; c0 < N; c0++) state.players[c0].bets[h] = "";
        }
        results.push({
          status: "nodraw",
          reason: "뽑기통을 흔들어 이 홀의 팀을 정해주세요",
          effectiveDraw: null,
          carriedDraw: false,
          carryFromHole: 0,
          carryBefore: carryBeforeHole
        });
        continue;
      }
      var reds = [];
      var greens = [];
      var blacks = [];
      for (var di = 0; di < Math.min(N, d.length); di++) {
        if (d[di] === "red") reds.push(di);
        else if (d[di] === "green") greens.push(di);
        else if (d[di] === "black") blacks.push(di);
      }
      if (blacks.length > 0) {
        jokerIdx = blacks[0];
        blacks.forEach(function (bi) {
          if (reds.length <= greens.length) reds.push(bi);
          else greens.push(bi);
        });
      }
      teamA = reds;
      teamB = greens;
    } else {
      for (var ti = 0; ti < N; ti++) {
        if (state.players[ti].team === "red") teamA.push(ti);
        else if (state.players[ti].team === "blue") teamB.push(ti);
      }
    }

    if (teamA.length === 0 || teamB.length === 0) {
      if (!dryRun) {
        for (var c1 = 0; c1 < N; c1++) state.players[c1].bets[h] = "";
      }
      results.push({
        status: "incomplete",
        reason: "A팀·B팀에 각각 최소 1명씩 선택해 주세요",
        effectiveDraw: Array.isArray(d) ? d : null,
        carriedDraw: isCarriedDraw,
        carryFromHole: holeCarryFrom,
        carryBefore: carryBeforeHole
      });
      continue;
    }

    var participants = teamA.concat(teamB);
    var allFilled = true;
    var netMap = {};
    var grossMap = {};
    var giveMap = {};
    var hPar = Number(pars[h]) || 4;
    for (var pi = 0; pi < participants.length; pi++) {
      var idx = participants[pi];
      var raw = normalizeScoreVal(state.players[idx].scores[h]);
      if (raw === "") {
        allFilled = false;
        break;
      }
      grossMap[idx] = hPar + raw;
      if (type === "draw" && idx === jokerIdx) {
        giveMap[idx] = 0;
        netMap[idx] = Math.max(1, hPar + jokerInfo.diff);
      } else {
        var strokeGive = useHdcp ? getPlayerHoleHdcpStrokes(state, idx, h) : 0;
        giveMap[idx] = strokeGive;
        netMap[idx] = Math.max(1, grossMap[idx] - strokeGive);
      }
    }

    if (!allFilled) {
      if (!dryRun) {
        for (var c2 = 0; c2 < N; c2++) state.players[c2].bets[h] = "";
      }
      var waitCarryTxt = "";
      if (carryOver) {
        if (type === "highlow") {
          var hlWaitParts = [];
          if (carryBest > 0) hlWaitParts.push("최저타 이월 " + carryBest + "점");
          if (carryWorst > 0) hlWaitParts.push("최고타 이월 " + carryWorst + "점");
          if (hlWaitParts.length > 0) waitCarryTxt = " (" + hlWaitParts.join(" · ") + " 대기)";
        } else if (carry > 0) {
          waitCarryTxt = " (이월 " + carry + "점 대기)";
        }
      }
      results.push({
        status: "incomplete",
        carryBefore: carryBeforeHole,
        reason: "⏳ 전원 스코어 입력 대기" + waitCarryTxt,
        effectiveDraw: Array.isArray(d) ? d : null,
        carriedDraw: isCarriedDraw,
        carryFromHole: holeCarryFrom
      });
      continue;
    }

    function fmtTStroke(pIdx) {
      if (type === "draw" && pIdx === jokerIdx) {
        return "[조커:" + jokerInfo.label + netMap[pIdx] + "]";
      }
      return giveMap[pIdx] > 0
        ? (netMap[pIdx] + "(" + grossMap[pIdx] + "-" + giveMap[pIdx] + ")")
        : String(netMap[pIdx]);
    }

    var inA = {};
    var inB = {};
    teamA.forEach(function (x) { inA[x] = true; });
    teamB.forEach(function (x) { inB[x] = true; });

    if (type === "highlow") {
      if (teamA.length < 2 || teamB.length < 2) {
        if (!dryRun) {
          for (var hl0 = 0; hl0 < N; hl0++) state.players[hl0].bets[h] = "";
        }
        results.push({
          status: "incomplete",
          reason: "하이-로우는 각 팀 2명 이상 필요합니다",
          effectiveDraw: null,
          carriedDraw: false,
          carryFromHole: 0,
          carryBefore: carryBeforeHole
        });
        continue;
      }
      var bestAIdx = teamA[0];
      var worstAIdx = teamA[0];
      teamA.forEach(function (x) {
        if (netMap[x] < netMap[bestAIdx]) bestAIdx = x;
        if (netMap[x] > netMap[worstAIdx]) worstAIdx = x;
      });
      var bestBIdx = teamB[0];
      var worstBIdx = teamB[0];
      teamB.forEach(function (x) {
        if (netMap[x] < netMap[bestBIdx]) bestBIdx = x;
        if (netMap[x] > netMap[worstBIdx]) worstBIdx = x;
      });
      var bestA = netMap[bestAIdx];
      var bestB = netMap[bestBIdx];
      var worstA = netMap[worstAIdx];
      var worstB = netMap[worstBIdx];
      var ptsA = 0;
      var ptsB = 0;
      var bestMsg = "";
      if (bestA < bestB) {
        var bWon = holeMult + carryBest;
        ptsA += bWon;
        bestMsg = "A +" + bWon + (carryBest > 0 ? "(이월)" : "");
        carryBest = 0;
      } else if (bestB < bestA) {
        var bWon2 = holeMult + carryBest;
        ptsB += bWon2;
        bestMsg = "B +" + bWon2 + (carryBest > 0 ? "(이월)" : "");
        carryBest = 0;
      } else {
        if (carryOver) carryBest += holeMult;
        bestMsg = (h === 17)
          ? ("무승부 종료" + (carryOver && carryBest > 0 ? (" (누적 " + carryBest + "점 · 팀전수정 가능)") : ""))
          : (carryOver ? ("이월 " + carryBest) : "무승부");
      }
      var worstMsg = "";
      if (worstA < worstB) {
        var wWon = holeMult + carryWorst;
        ptsA += wWon;
        worstMsg = "A +" + wWon + (carryWorst > 0 ? "(이월)" : "");
        carryWorst = 0;
      } else if (worstB < worstA) {
        var wWon2 = holeMult + carryWorst;
        ptsB += wWon2;
        worstMsg = "B +" + wWon2 + (carryWorst > 0 ? "(이월)" : "");
        carryWorst = 0;
      } else {
        if (carryOver) carryWorst += holeMult;
        worstMsg = (h === 17)
          ? ("무승부 종료" + (carryOver && carryWorst > 0 ? (" (누적 " + carryWorst + "점 · 팀전수정 가능)") : ""))
          : (carryOver ? ("이월 " + carryWorst) : "무승부");
      }
      if (!dryRun) {
        for (var r0 = 0; r0 < N; r0++) {
          if (inA[r0]) state.players[r0].bets[h] = ptsA;
          else if (inB[r0]) state.players[r0].bets[h] = ptsB;
          else state.players[r0].bets[h] = "";
        }
      }
      var hlReason = (holeMult > 1 ? ("[×" + holeMult + " 배판] ") : "") +
        "최저타 A(" + fmtTStroke(bestAIdx) + ") vs B(" + fmtTStroke(bestBIdx) + ") → " + bestMsg +
        " · 최고타 A(" + fmtTStroke(worstAIdx) + ") vs B(" + fmtTStroke(worstBIdx) + ") → " + worstMsg;
      results.push({
        status: "highlow",
        ptsA: ptsA,
        ptsB: ptsB,
        mult: holeMult,
        reason: hlReason,
        effectiveDraw: null,
        carriedDraw: false,
        carryFromHole: 0,
        carryBefore: carryBeforeHole
      });
    } else {
      if (type !== "draw" && type !== "fourball" && teamA.length !== teamB.length) {
        if (!dryRun) {
          for (var ub0 = 0; ub0 < N; ub0++) state.players[ub0].bets[h] = "";
        }
        results.push({
          status: "incomplete",
          reason: (type === "mul" ? "곱하기" : "더하기") + "는 양 팀 인원이 같아야 합니다 (불균형 팀은 베스트볼 선택)",
          effectiveDraw: null,
          carriedDraw: false,
          carryFromHole: 0,
          carryBefore: carryBeforeHole
        });
        continue;
      }
      var scoreA, scoreB;
      var isMul = (type === "mul" || (type === "draw" && cfg.drawCalc === "mul"));
      var op = isMul ? "×" : "+";
      if (isMul) {
        scoreA = teamA.reduce(function (acc, x) { return acc * netMap[x]; }, 1);
        scoreB = teamB.reduce(function (acc, x) { return acc * netMap[x]; }, 1);
      } else if (type === "fourball") {
        scoreA = Math.min.apply(null, teamA.map(function (x) { return netMap[x]; }));
        scoreB = Math.min.apply(null, teamB.map(function (x) { return netMap[x]; }));
      } else {
        scoreA = teamA.reduce(function (acc, x) { return acc + netMap[x]; }, 0);
        scoreB = teamB.reduce(function (acc, x) { return acc + netMap[x]; }, 0);
      }

      var matchupText = "";
      if (type === "fourball") {
        var fbAIdx = teamA[0];
        teamA.forEach(function (x) { if (netMap[x] < netMap[fbAIdx]) fbAIdx = x; });
        var fbBIdx = teamB[0];
        teamB.forEach(function (x) { if (netMap[x] < netMap[fbBIdx]) fbBIdx = x; });
        var fbALbl = (teamA.length > 1 ? "최저 " : "") + fmtTStroke(fbAIdx);
        var fbBLbl = (teamB.length > 1 ? "최저 " : "") + fmtTStroke(fbBIdx);
        matchupText = "🔴 A팀 " + fbALbl + " vs 🔵 B팀 " + fbBLbl;
      } else if (type === "draw") {
        var rParts = teamA.map(function (x) { return state.players[x].name + fmtTStroke(x); });
        var gParts = teamB.map(function (x) { return state.players[x].name + fmtTStroke(x); });
        matchupText = "🔴(" + rParts.join(op) + "=" + scoreA + ") vs 🟢(" + gParts.join(op) + "=" + scoreB + ")";
      } else {
        var aParts = teamA.map(function (x) { return fmtTStroke(x); });
        var bParts = teamB.map(function (x) { return fmtTStroke(x); });
        var aExpr = (aParts.length > 1) ? (scoreA + "(" + aParts.join(op) + ")") : aParts[0];
        var bExpr = (bParts.length > 1) ? (scoreB + "(" + bParts.join(op) + ")") : bParts[0];
        matchupText = "🔴 A팀 " + aExpr + " vs 🔵 B팀 " + bExpr;
      }

      if (scoreA < scoreB || scoreB < scoreA) {
        var winIsA = (scoreA < scoreB);
        var carryBeforeT = carry;
        var winPts = holeMult + carry;
        carry = 0;
        carryDraw = null;
        carryFromHole = 0;
        if (!dryRun) {
          for (var r1 = 0; r1 < N; r1++) {
            var isWinner = (winIsA && inA[r1]) || (!winIsA && inB[r1]);
            var isLoser = (winIsA && inB[r1]) || (!winIsA && inA[r1]);
            if (isWinner) {
              state.players[r1].bets[h] = winPts;
            } else if (isLoser) {
              state.players[r1].bets[h] = 0;
            } else {
              state.players[r1].bets[h] = "";
            }
          }
        }
        var winName = winIsA ? (type === "draw" ? "🔴팀 승" : "A팀 승") : (type === "draw" ? "🟢팀 승" : "B팀 승");
        var oTags = [];
        if (holeMult > 1) oTags.push("×" + holeMult + " 배판");
        if (carryBeforeT > 0) oTags.push("이월 " + carryBeforeT + " 포함");
        var outcomeText = winName + " (+" + winPts + "점" + (oTags.length ? (", " + oTags.join(" · ")) : "") + ")";
        results.push({
          status: winIsA ? "winA" : "winB",
          winPts: winPts,
          mult: holeMult,
          reason: matchupText + " → " + outcomeText,
          effectiveDraw: Array.isArray(d) ? d : null,
          carriedDraw: isCarriedDraw,
          carryFromHole: holeCarryFrom,
          carryBefore: carryBeforeHole
        });
      } else {
        if (!dryRun) {
          for (var r2 = 0; r2 < N; r2++) {
            state.players[r2].bets[h] = (inA[r2] || inB[r2]) ? 0 : "";
          }
        }
        if (carryOver) {
          carry += holeMult;
          if (type === "draw" && !carryDraw && Array.isArray(d) && d.length >= 2) {
            carryDraw = flattenDrawForCarry(d.slice(0, N));
            carryFromHole = h + 1;
          }
        }
        var hadJokerTie = (type === "draw" && jokerIdx >= 0);
        var modeEditLbl = (type === "draw") ? "뽑기수정" : "팀전수정";
        var multTieTag = (holeMult > 1) ? (" · ×" + holeMult + " 배판") : "";
        var tieOutcome = (h === 17)
          ? ("동타" + multTieTag + " → 18H 무승부 종료" + (carryOver && carry > 0 ? (" (누적 +" + carry + "점 미배정 · 필요 시 " + modeEditLbl + ")") : ""))
          : (carryOver
            ? (type === "draw"
              ? ("동타 → 같은 팀으로 다음 홀 이월 · 누적 +" + carry + "점" + (hadJokerTie ? " (이월 홀은 조커 해제 · 실제 타수)" : ""))
              : ("동타" + multTieTag + " → 다음 홀 이월 · 누적 +" + carry + "점"))
            : ("동타" + multTieTag + " → 무승부 (0점)"));
        results.push({
          status: "tie",
          carryAfter: carry,
          mult: holeMult,
          hadJoker: hadJokerTie,
          reason: matchupText + " → " + tieOutcome,
          effectiveDraw: Array.isArray(d) ? d : null,
          carriedDraw: isCarriedDraw,
          carryFromHole: holeCarryFrom,
          carryBefore: carryBeforeHole
        });
      }
    }
  }
  return results;
}

function getEffectiveHoleDrawInfo(state, hIdx) {
  var st = state || roundState;
  if (!st) return { draw: null, carried: false, carryFromHole: 0, carryBefore: 0 };
  var cfg = ensureGameConfig(st);
  if (cfg.mode !== "team" || cfg.teamType !== "draw") {
    var rawD = ensureHoleDraws(st)[hIdx];
    return { draw: Array.isArray(rawD) ? rawD : null, carried: false, carryFromHole: 0, carryBefore: 0 };
  }
  var resArr = recalcTeamBets(st, true);
  var r = resArr && resArr[hIdx];
  return {
    draw: (r && Array.isArray(r.effectiveDraw)) ? r.effectiveDraw : null,
    carried: !!(r && r.carriedDraw),
    carryFromHole: (r && r.carryFromHole) || 0,
    carryBefore: (r && r.carryBefore) || 0
  };
}

function recalcGameBetsIfAuto() {
  if (!roundState) return null;
  var cfg = ensureGameConfig(roundState);
  if (cfg.mode === "skins") {
    return recalcSkinsBets(roundState);
  }
  if (cfg.mode === "team") {
    return recalcTeamBets(roundState);
  }
  return null;
}

function loadActiveRoundFromStorage() {
  try {
    var raw = localStorage.getItem(ROUND_STORAGE_KEY);
    if (!raw) return null;
    var parsed = JSON.parse(raw);
    if (!parsed || !Array.isArray(parsed.players) || parsed.players.length === 0) return null;
    if (!Array.isArray(parsed.notes) || parsed.notes.length !== 18) {
      parsed.notes = new Array(18).fill("");
    }
    ensurePlayerArrays(parsed);
    ensureGameConfig(parsed);
    return parsed;
  } catch (e) {
    return null;
  }
}

function saveActiveRoundToStorage() {
  if (!roundState || isLiveViewerMode) return;
  try {
    roundState.currentHole = currentHole;
    localStorage.setItem(ROUND_STORAGE_KEY, JSON.stringify(roundState));
  } catch (e) { }
  if (roundState.liveRoomId && roundState.liveHostKey) {
    scheduleLiveRoomPush(false);
  }
}

function getOfficialPars() {
  if (Array.isArray(COURSE_DATA) && COURSE_DATA.length === 18) {
    return COURSE_DATA.map(function (h) { return Number(h.par) || 4; });
  }
  var entry = getCourseManifestEntry(SELECTED_COURSE_KEY);
  if (entry && Array.isArray(entry.pars) && entry.pars.length === 18) {
    return entry.pars.map(function (p) { return Number(p) || 4; });
  }
  return [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4];
}

function getActiveTeeObj() {
  if (!Array.isArray(COURSE_TEE_LIST) || COURSE_TEE_LIST.length === 0) return null;
  var key = (roundState && roundState.teeKey) || (ACTIVE_COURSE && ACTIVE_COURSE.defaultTeeKey) || "white";
  for (var i = 0; i < COURSE_TEE_LIST.length; i++) {
    if (COURSE_TEE_LIST[i].key === key) return COURSE_TEE_LIST[i];
  }
  return COURSE_TEE_LIST[0];
}

function applyLoadedCourseToApp(courseObj) {
  if (!courseObj || !Array.isArray(courseObj.holes)) return;
  SELECTED_COURSE_KEY = courseObj.key;
  ACTIVE_COURSE = courseObj;
  COURSE_DATA = courseObj.holes;
  COURSE_TEE_LIST = Array.isArray(courseObj.teeList) ? courseObj.teeList : [];

  if (roundState) {
    roundState.courseKey = courseObj.key;
    roundState.courseName = courseObj.name || roundState.courseName;
    roundState.city = courseObj.city || "";
    var teeExists = COURSE_TEE_LIST.some(function (t) { return t.key === roundState.teeKey; });
    if (!teeExists) {
      roundState.teeKey = courseObj.defaultTeeKey || (COURSE_TEE_LIST[0] ? COURSE_TEE_LIST[0].key : "white");
    }
    saveActiveRoundToStorage();
  }

  if (typeof hmState !== "undefined" && hmState) {
    hmState.teeKey = (roundState && roundState.teeKey) || courseObj.defaultTeeKey || "white";
  }

  updateTopCourseHeader();
  updateSetupHdcpHolesPreview();
  if (!isLiveViewerMode && roundState && (ensureGameConfig(roundState).mode === "skins" || ensureGameConfig(roundState).mode === "team")) {
    recalcGameBetsIfAuto();
    saveActiveRoundToStorage();
  }
  renderHole(currentHole, false);
}

function onHoleMapTeeChanged(newTeeKey) {
  if (roundState && newTeeKey) {
    if (isLiveViewerMode) liveViewerLocalTeeSet = true;
    roundState.teeKey = newTeeKey;
    saveActiveRoundToStorage();
    updateTopCourseHeader();
    renderHoleHeaderMeta(currentHole);
  }
}

function cycleMainTee() {
  if (!Array.isArray(COURSE_TEE_LIST) || COURSE_TEE_LIST.length === 0) return;
  var curKey = (roundState && roundState.teeKey) || "white";
  var idx = 0;
  for (var i = 0; i < COURSE_TEE_LIST.length; i++) {
    if (COURSE_TEE_LIST[i].key === curKey) {
      idx = i;
      break;
    }
  }
  var nextTee = COURSE_TEE_LIST[(idx + 1) % COURSE_TEE_LIST.length];
  if (roundState) {
    if (isLiveViewerMode) liveViewerLocalTeeSet = true;
    roundState.teeKey = nextTee.key;
    saveActiveRoundToStorage();
  }
  if (typeof hmState !== "undefined" && hmState) {
    hmState.teeKey = nextTee.key;
  }
  updateTopCourseHeader();
  renderHoleHeaderMeta(currentHole);
  showToast("🏌️ 티 변경: " + nextTee.label, 1400);
}

function updateTopCourseHeader() {
  var nameEl = document.getElementById("topCourseName");
  var subEl = document.getElementById("topCourseSub");
  var landingNameEl = document.getElementById("landingCourseName");
  var landingParEl = document.getElementById("landingCoursePar");
  if (!roundState) return;

  var courseLabel = roundState.courseName || "골프장 선택";
  var pars = getOfficialPars();
  var parSum = pars.reduce(function (a, b) { return a + b; }, 0);

  if (nameEl) nameEl.textContent = courseLabel;
  if (landingNameEl) landingNameEl.textContent = courseLabel;
  if (landingParEl) landingParEl.textContent = "Par " + parSum;

  if (subEl) {
    var parts = ["Par " + parSum];
    var teeObj = getActiveTeeObj();
    if (teeObj && teeObj.label) {
      parts.push(teeObj.label + " Tee");
    }
    var entry = getCourseManifestEntry(roundState.courseKey);
    if (userGpsPos && entry && typeof entry.lat === "number" && typeof entry.lon === "number") {
      var mi = calcMiles(userGpsPos.lat, userGpsPos.lon, entry.lat, entry.lon);
      parts.push("📍 " + (mi < 10 ? mi.toFixed(1) : Math.round(mi)) + " mi");
    } else if (roundState.city) {
      parts.push(roundState.city);
    }
    subEl.textContent = parts.join(" · ");
  }
}

function selectCourse(courseKey, fromGpsAuto) {
  var entry = getCourseManifestEntry(courseKey);
  if (!entry) return;

  SELECTED_COURSE_KEY = entry.key;
  if (roundState) {
    roundState.courseKey = entry.key;
    roundState.courseName = entry.name;
    roundState.city = entry.city || "";
    saveActiveRoundToStorage();
  }

  // Provide lightweight placeholder geometry until full course script loads
  ACTIVE_COURSE = {
    key: entry.key,
    name: entry.name,
    city: entry.city || "",
    defaultTeeKey: "white",
    teeList: [],
    holes: (entry.pars || []).map(function (p, i) { return { hole: i + 1, par: p }; })
  };
  COURSE_DATA = ACTIVE_COURSE.holes;
  COURSE_TEE_LIST = [];

  if (typeof resetHoleMapForCourseSwitch === "function") {
    resetHoleMapForCourseSwitch("white");
  }

  updateTopCourseHeader();
  updateSetupHdcpHolesPreview();
  if (!isLiveViewerMode && roundState && (ensureGameConfig(roundState).mode === "skins" || ensureGameConfig(roundState).mode === "team")) {
    recalcGameBetsIfAuto();
    saveActiveRoundToStorage();
  }
  renderHole(currentHole, false);

  ensureCourseLoaded(entry.key, function (loadedObj) {
    if (loadedObj && SELECTED_COURSE_KEY === entry.key) {
      applyLoadedCourseToApp(loadedObj);
      if (fromGpsAuto) {
        showToast("📍 가장 가까운 골프장 자동 선택:\n" + entry.name, 2600);
      }
    }
  });
}

function findNearestCourseFromManifest(lat, lon) {
  var list = window.COURSE_MANIFEST || [];
  var best = null;
  var bestDist = Infinity;
  for (var i = 0; i < list.length; i++) {
    var c = list[i];
    if (!c || typeof c.lat !== "number" || typeof c.lon !== "number") continue;
    var d = calcMiles(lat, lon, c.lat, c.lon);
    if (d < bestDist) {
      bestDist = d;
      best = c;
    }
  }
  return best ? { entry: best, miles: bestDist } : null;
}

function detectNearestCourseByGps(userTriggered) {
  var statusEl = document.getElementById("cpStatusBar");
  var btnEl = document.getElementById("cpGpsBtn");
  if (statusEl && userTriggered) statusEl.textContent = "📡 GPS 위치 확인 중...";
  if (btnEl && userTriggered) btnEl.textContent = "📡 위치 확인 중...";

  if (!navigator.geolocation) {
    if (userTriggered) {
      showToast("⚠️ 이 브라우저에서는 GPS를 지원하지 않습니다.");
      if (btnEl) btnEl.textContent = "📍 GPS로 가장 가까운 골프장 찾기";
    }
    return;
  }

  navigator.geolocation.getCurrentPosition(
    function (pos) {
      userGpsPos = {
        lat: pos.coords.latitude,
        lon: pos.coords.longitude
      };
      var nearest = findNearestCourseFromManifest(userGpsPos.lat, userGpsPos.lon);
      if (btnEl) btnEl.textContent = "📍 GPS로 가장 가까운 골프장 찾기";

      if (nearest && nearest.entry) {
        if (userTriggered) {
          selectCourse(nearest.entry.key, false);
          closeCoursePickerModal();
          var distTxt = nearest.miles < 10 ? nearest.miles.toFixed(1) : Math.round(nearest.miles);
          showToast("📍 가장 가까운 골프장 선택됨:\n" + nearest.entry.name + " (" + distTxt + " mi)", 2800);
        } else {
          // On initial boot without active saved round, auto-select nearest
          selectCourse(nearest.entry.key, true);
        }
      }
      updateTopCourseHeader();
      renderCoursePickerList();
    },
    function () {
      if (btnEl) btnEl.textContent = "📍 GPS로 가장 가까운 골프장 찾기";
      if (userTriggered) {
        if (statusEl) statusEl.textContent = "⚠️ GPS 권한이 거부되었거나 위치를 가져올 수 없습니다. 아래에서 직접 검색해 주세요.";
        showToast("📍 GPS 위치를 가져올 수 없어 검색으로 선택해 주세요.", 2800);
      } else {
        // Fallback silently on boot if GPS denied
        if (!SELECTED_COURSE_KEY) {
          selectCourse(DEFAULT_FALLBACK_COURSE_KEY, false);
        }
        updateTopCourseHeader();
      }
    },
    { enableHighAccuracy: false, timeout: 7000, maximumAge: 180000 }
  );
}

/* ============================================================================
 * Course Picker Modal
 * ============================================================================ */
function openCoursePickerModal() {
  if (isLiveViewerMode) return;
  var modal = document.getElementById("coursePickerModal");
  if (!modal) return;
  var input = document.getElementById("cpSearchInput");
  if (input) input.value = "";
  renderCoursePickerList();
  modal.style.display = "flex";
}

function closeCoursePickerModal() {
  var modal = document.getElementById("coursePickerModal");
  if (modal) modal.style.display = "none";
}

function renderCoursePickerList() {
  var listEl = document.getElementById("cpList");
  var statusEl = document.getElementById("cpStatusBar");
  if (!listEl) return;

  var q = ((document.getElementById("cpSearchInput") && document.getElementById("cpSearchInput").value) || "").trim().toLowerCase();
  var rawList = (window.COURSE_MANIFEST || []).slice();

  var items = rawList.map(function (c) {
    var dist = null;
    if (userGpsPos && typeof c.lat === "number" && typeof c.lon === "number") {
      dist = calcMiles(userGpsPos.lat, userGpsPos.lon, c.lat, c.lon);
    }
    return { entry: c, dist: dist };
  });

  if (q) {
    items = items.filter(function (it) {
      var name = (it.entry.name || "").toLowerCase();
      var city = (it.entry.city || "").toLowerCase();
      return name.indexOf(q) !== -1 || city.indexOf(q) !== -1;
    });
  }

  if (userGpsPos) {
    items.sort(function (a, b) {
      if (a.dist === null && b.dist === null) return 0;
      if (a.dist === null) return 1;
      if (b.dist === null) return -1;
      return a.dist - b.dist;
    });
  }

  if (statusEl) {
    if (userGpsPos) {
      statusEl.textContent = "📍 GPS 기준 가까운 순 정렬 · " + items.length + "개 코스";
    } else {
      statusEl.textContent = "가나다(A-Z) 순 · " + items.length + "개 코스 (위 버튼으로 GPS 정렬 가능)";
    }
  }

  var maxRender = q ? 80 : 60;
  var slice = items.slice(0, maxRender);
  if (slice.length === 0) {
    listEl.innerHTML = '<div class="rs-hist-empty">검색 결과가 없습니다.</div>';
    return;
  }

  var html = "";
  slice.forEach(function (it) {
    var c = it.entry;
    var isActive = (c.key === SELECTED_COURSE_KEY);
    var distHtml = "";
    if (it.dist !== null) {
      distHtml = '<span class="cp-item-dist">' + (it.dist < 10 ? it.dist.toFixed(1) : Math.round(it.dist)) + ' mi</span>';
    } else if (isActive) {
      distHtml = '<span class="cp-item-dist">선택됨</span>';
    }
    html += '<button type="button" class="cp-item' + (isActive ? ' active' : '') + '" onclick="onPickCourseFromModal(\'' + escapeHtmlText(c.key) + '\')">' +
      '<div class="cp-item-main">' +
      '<div class="cp-item-name">' + escapeHtmlText(c.name) + '</div>' +
      '<div class="cp-item-sub">' + escapeHtmlText(c.city || "California") + ' · Par ' + (c.parTotal || 72) + '</div>' +
      '</div>' +
      distHtml +
      '</button>';
  });

  if (items.length > maxRender) {
    html += '<div class="rs-hist-empty">검색어를 입력하면 나머지 ' + (items.length - maxRender) + '개 코스도 바로 찾을 수 있습니다.</div>';
  }
  listEl.innerHTML = html;
}

function onPickCourseFromModal(courseKey) {
  selectCourse(courseKey, false);
  closeCoursePickerModal();
  var entry = getCourseManifestEntry(courseKey);
  if (entry) {
    showToast("⛳ 골프장 변경: " + entry.name, 2000);
  }
}

/* ============================================================================
 * Scorecard Rendering & Input
 * ============================================================================ */
function normalizeScoreVal(v) {
  if (v === "" || v === null || v === undefined) return "";
  var s = String(v).trim();
  if (s === "" || isNaN(Number(s))) return "";
  return Number(s);
}

function normalizeBetVal(v) {
  if (v === "" || v === null || v === undefined) return "";
  var s = String(v).trim();
  if (s === "" || s === "-" || s === "+") return "";
  var n = Number(s);
  if (!isFinite(n)) return "";
  return Math.round(n * 100) / 100;
}

function formatSignedBet(n) {
  var rounded = Math.round(n * 100) / 100;
  if (Object.is(rounded, -0) || rounded === 0) return "0";
  return rounded > 0 ? ("+" + rounded) : String(rounded);
}

function calcPlayerBetSummary(player) {
  var bets = (player && Array.isArray(player.bets)) ? player.bets : [];
  var sum = 0;
  var filled = 0;
  for (var h = 0; h < 18; h++) {
    var v = normalizeBetVal(bets[h]);
    if (v !== "") {
      sum += v;
      filled++;
    }
  }
  return { sum: Math.round(sum * 100) / 100, filled: filled };
}

function calcPlayerSummary(player) {
  var pars = getOfficialPars();
  var diffSum = 0;
  var strokeSum = 0;
  var filled = 0;
  for (var h = 0; h < 18; h++) {
    var val = normalizeScoreVal(player.scores[h]);
    if (val !== "") {
      diffSum += val;
      strokeSum += (pars[h] + val);
      filled++;
    }
  }
  return { diffSum: diffSum, strokeSum: strokeSum, filled: filled };
}

function formatTotalScoreText(player) {
  var s = calcPlayerSummary(player);
  if (s.filled === 0) return "-";
  var diffTxt = s.diffSum > 0 ? ("+" + s.diffSum) : (s.diffSum === 0 ? "E" : String(s.diffSum));
  return diffTxt + " (" + s.strokeSum + "타)";
}

function isHoleFilled(h) {
  if (!roundState || !Array.isArray(roundState.players) || roundState.players.length === 0) return false;
  for (var i = 0; i < roundState.players.length; i++) {
    if (normalizeScoreVal(roundState.players[i].scores[h - 1]) === "") return false;
  }
  return true;
}

function getMissingHolesList(upToHole) {
  var missing = [];
  for (var h = 1; h <= upToHole; h++) {
    if (!isHoleFilled(h)) missing.push(h);
  }
  return missing;
}

function renderHoleBar(scrollToActive) {
  var bar = document.getElementById("holeBar");
  if (!bar || !roundState) return;
  var chips = bar.children;
  var needCreate = (chips.length !== 18);
  if (needCreate) {
    bar.innerHTML = "";
  }

  var activeChipEl = null;
  for (var h = 1; h <= 18; h++) {
    var btn = needCreate ? document.createElement("div") : chips[h - 1];
    var isActive = (h === currentHole);
    var hasData = isHoleFilled(h);

    var classNames = ["hole-chip"];
    if (hasData) classNames.push("has-data");
    if (isActive) classNames.push("active");

    btn.className = classNames.join(" ");
    if (needCreate) {
      btn.innerText = h + "H";
      btn.onclick = (function (holeNum) {
        return function () {
          goToHole(holeNum);
        };
      })(h);
      bar.appendChild(btn);
    }
    if (isActive) activeChipEl = btn;
  }

  if ((needCreate || scrollToActive) && activeChipEl) {
    requestAnimationFrame(function () {
      var chipCenter = activeChipEl.offsetLeft + (activeChipEl.offsetWidth / 2);
      bar.scrollLeft = Math.max(0, chipCenter - (bar.clientWidth / 2));
    });
  }
}

function renderHoleHeaderMeta(holeNum) {
  var pars = getOfficialPars();
  var par = pars[holeNum - 1] || 4;
  var hdcps = getOfficialHoleHdcps();
  var hdcp = hdcps[holeNum - 1];
  var parBadge = document.getElementById("parBadge");
  if (parBadge) {
    parBadge.innerHTML = '<span class="par-main">Par ' + par + '</span>' +
      (hdcp ? ('<span class="par-hdcp">HDCP ' + hdcp + '</span>') : '');
  }
}

function updateHoleBetBtn(h) {
  if (!roundState) return;
  var holeBetBtn = document.getElementById("holeBetBtn");
  var holeBonusBtn = document.getElementById("holeBonusBtn");
  var holeMultBtn = document.getElementById("holeMultBtn");
  var holeMultText = document.getElementById("holeMultBtnText");
  var hbCfg = ensureGameConfig(roundState);
  var isFixedTeamMode = (hbCfg.mode === "team" && hbCfg.teamType !== "draw");
  var curMult = ensureHoleMultipliers(roundState)[h - 1] || 1;
  if (isLiveViewerMode) {
    if (holeBetBtn) holeBetBtn.style.display = "none";
    if (holeBonusBtn) holeBonusBtn.style.display = "none";
    if (holeMultBtn) {
      if (isFixedTeamMode && curMult > 1) {
        holeMultBtn.style.display = "inline-flex";
        holeMultBtn.disabled = true;
        holeMultBtn.classList.add("is-active");
        if (holeMultText) holeMultText.textContent = "배판 ×" + curMult;
        holeMultBtn.title = "현재 홀 배판 ×" + curMult;
      } else {
        holeMultBtn.style.display = "none";
      }
    }
    return;
  }
  var hbIcon = document.getElementById("holeBetBtnIcon");
  var hbText = document.getElementById("holeBetBtnText");
  var hbBonusText = document.getElementById("holeBonusBtnText");
  var hbCur = ensureHoleBonuses(roundState)[h - 1];
  var hasHoleBonus = !!(hbCur && (hbCur.near >= 0 || hbCur.long >= 0));
  var hasHoleMemo = Array.isArray(roundState.notes) && String(roundState.notes[h - 1] || "").trim() !== "";
  var isNone = (hbCfg.mode === "none");
  var hasHoleBet = hasHoleMemo || roundState.players.some(function (p) {
    return normalizeBetVal(Array.isArray(p.bets) ? p.bets[h - 1] : "") !== "";
  });

  if (holeBetBtn) {
    if (isNone) {
      holeBetBtn.style.display = "none";
    } else {
      holeBetBtn.style.display = "inline-flex";
      var bm = getBetModeDisplayInfo(roundState);
      if (hbIcon) hbIcon.innerHTML = bm.iconHtml;
      if (hbText) hbText.textContent = hasHoleBet ? (bm.name + "수정") : (bm.name + "입력");
      holeBetBtn.title = "현재 홀 " + bm.name + (hasHoleBet ? " 수정" : " 입력");
      holeBetBtn.classList.toggle("has-bet", hasHoleBet);
    }
  }

  if (holeBonusBtn) {
    var showBonusBtn = (hbCfg.mode === "skins")
      ? ((hbCfg.nearBonus > 0 && hbCfg.nearCount > 0) || (hbCfg.longBonus > 0 && hbCfg.longCount > 0))
      : true;
    holeBonusBtn.style.display = showBonusBtn ? "inline-flex" : "none";
    if (hbBonusText) hbBonusText.textContent = "니어 롱기 입력";
    var hasBonusState = isNone ? (hasHoleBonus || hasHoleMemo) : hasHoleBonus;
    holeBonusBtn.title = hasBonusState ? "현재 홀 니어·롱기 수정" : "현재 홀 니어·롱기 입력";
    holeBonusBtn.classList.toggle("has-bet", hasBonusState);
  }

  if (holeMultBtn) {
    if (isFixedTeamMode) {
      holeMultBtn.style.display = "inline-flex";
      holeMultBtn.disabled = false;
      holeMultBtn.classList.toggle("is-active", curMult > 1);
      if (holeMultText) holeMultText.textContent = (curMult > 1) ? ("배판 ×" + curMult) : "배판";
      holeMultBtn.title = (curMult > 1) ? ("현재 홀 배판 ×" + curMult + " 수정") : "현재 홀 배판 설정";
    } else {
      holeMultBtn.style.display = "none";
      if (typeof closeMultPickerModal === "function") closeMultPickerModal();
    }
  }
}

var multDraft = 2;

function syncMultPickerUi() {
  var valEl = document.getElementById("multDraftVal");
  var applyBtn = document.getElementById("multApplyBtn");
  if (valEl) valEl.textContent = multDraft + "배";
  if (applyBtn) applyBtn.textContent = multDraft + "배 적용 ✓";
  var grid = document.getElementById("multPresetGrid");
  if (grid && typeof grid.querySelectorAll === "function") {
    var btns = grid.querySelectorAll(".mult-preset-btn");
    for (var i = 0; i < btns.length; i++) {
      var m = Number(btns[i].getAttribute("data-mult")) || 0;
      btns[i].classList.toggle("active", m === multDraft);
    }
  }
}

function openMultPickerModal() {
  if (!roundState || isLiveViewerMode) return;
  var cfg = ensureGameConfig(roundState);
  if (cfg.mode !== "team" || cfg.teamType === "draw") return;
  var hIdx = Math.max(0, Math.min(17, (Number(currentHole) || 1) - 1));
  var curMult = ensureHoleMultipliers(roundState)[hIdx] || 1;
  multDraft = (curMult >= 2) ? curMult : 2;
  var titleEl = document.getElementById("multModalTitle");
  var par = Number((getOfficialPars())[hIdx]) || 4;
  if (titleEl) titleEl.textContent = "🔥 " + (hIdx + 1) + "H (Par " + par + ") 배판 설정";
  var clearBtn = document.getElementById("multClearBtn");
  if (clearBtn) clearBtn.style.display = (curMult >= 2) ? "inline-flex" : "none";
  syncMultPickerUi();
  var modal = document.getElementById("multPickerModal");
  if (modal) modal.style.display = "flex";
}

function closeMultPickerModal() {
  var modal = document.getElementById("multPickerModal");
  if (modal) modal.style.display = "none";
}

function selectMultDraft(val) {
  var n = Math.round(Number(val));
  if (!isFinite(n)) n = 2;
  multDraft = Math.max(2, Math.min(10, n));
  syncMultPickerUi();
}

function stepMultDraft(delta) {
  selectMultDraft(multDraft + (Number(delta) || 0));
}

function applyHoleMult() {
  if (!roundState || isLiveViewerMode) return;
  var cfg = ensureGameConfig(roundState);
  if (cfg.mode !== "team" || cfg.teamType === "draw") return;
  var hIdx = Math.max(0, Math.min(17, (Number(currentHole) || 1) - 1));
  var manualHoles = ensureBetManualHoles(roundState);
  if (manualHoles[hIdx] && !confirm("이 홀은 수동 수정된 상태입니다.\n자동 계산으로 되돌리고 배판을 적용할까요?")) {
    return;
  }
  var safeMult = Math.round(Number(multDraft));
  if (!isFinite(safeMult)) safeMult = 2;
  safeMult = Math.max(2, Math.min(10, safeMult));
  multDraft = safeMult;
  ensureHoleMultipliers(roundState)[hIdx] = safeMult;
  manualHoles[hIdx] = false;
  recalcGameBetsIfAuto();
  saveActiveRoundToStorage();
  renderHole(currentHole, false);
  closeMultPickerModal();
  showToast("🔥 " + (hIdx + 1) + "H 배판(×" + safeMult + ") 적용됨", 1500);
}

function clearHoleMult() {
  if (!roundState || isLiveViewerMode) return;
  var cfg = ensureGameConfig(roundState);
  if (cfg.mode !== "team" || cfg.teamType === "draw") return;
  var hIdx = Math.max(0, Math.min(17, (Number(currentHole) || 1) - 1));
  var manualHoles = ensureBetManualHoles(roundState);
  if (manualHoles[hIdx] && !confirm("이 홀은 수동 수정된 상태입니다.\n자동 계산으로 되돌리고 배판을 해제할까요?")) {
    return;
  }
  ensureHoleMultipliers(roundState)[hIdx] = 1;
  manualHoles[hIdx] = false;
  recalcGameBetsIfAuto();
  saveActiveRoundToStorage();
  renderHole(currentHole, false);
  closeMultPickerModal();
  showToast((hIdx + 1) + "H 배판이 해제되었습니다.", 1400);
}

function isDrawTubeAllowed(state) {
  var cfg = ensureGameConfig(state || roundState);
  if (cfg.mode === "skins") return false;
  if (cfg.mode === "team" && cfg.teamType !== "draw") return false;
  return true;
}

function updateDrawTubeBtn() {
  var btn = document.getElementById("drawTubeBtn");
  var allowed = !!roundState && isDrawTubeAllowed(roundState);
  var hIdx = Math.max(0, Math.min(17, (Number(currentHole) || 1) - 1));
  var drawInfo = (allowed && roundState) ? getEffectiveHoleDrawInfo(roundState, hIdx) : null;
  var isCarriedLocked = !!(drawInfo && drawInfo.carried);
  if (btn) {
    btn.style.display = allowed ? "inline-flex" : "none";
    btn.disabled = isCarriedLocked;
    btn.classList.toggle("is-disabled", isCarriedLocked);
    btn.title = isCarriedLocked
      ? ((drawInfo.carryFromHole ? (drawInfo.carryFromHole + "H ") : "전 홀 ") + "동점 이월로 팀 유지 중 (뽑기 불가)")
      : "골프 뽑기통";
    var btnLbl = document.getElementById("drawTubeBtnLabel");
    if (btnLbl) {
      btnLbl.innerHTML = isCarriedLocked ? '뽑기통<small class="dt-btn-sub">이월유지</small>' : '뽑기통';
    }
  }
  var splitRow = btn ? btn.closest(".round-split-row") : document.querySelector(".round-split-row");
  if (splitRow) splitRow.classList.toggle("no-draw-tube", !allowed);
  if ((!allowed || isCarriedLocked) && typeof closeDrawTubeModal === "function") {
    closeDrawTubeModal();
  }
}

function renderHole(holeNum, scrollMiniSc) {
  if (!roundState) return;
  var h = Math.max(1, Math.min(18, Number(holeNum) || 1));
  var holeChanged = (h !== currentHole) || !!scrollMiniSc;
  if (holeChanged && typeof closeDrawRemindModal === "function") closeDrawRemindModal();
  currentHole = h;

  var titleEl = document.getElementById("holeTitle");
  if (titleEl) {
    titleEl.innerHTML = '<span class="hole-label">HOLE</span><span class="hole-num">' + h + '</span>';
  }
  renderHoleHeaderMeta(h);
  renderHoleBar(holeChanged);

  updateHoleBetBtn(h);
  updateDrawTubeBtn();

  var container = document.getElementById("playersList");
  if (container) {
    container.innerHTML = "";
    var presets = [-2, -1, 0, 1, 2, 3, 4, 5];
    var pars = getOfficialPars();

    var showFixedTeam = isFixedTeamDisplayActive(roundState);
    var hCfgAll = ensureGameConfig(roundState);
    var hDrawInfo = (hCfgAll.mode === "team" && hCfgAll.teamType === "draw") ? getEffectiveHoleDrawInfo(roundState, h - 1) : null;
    roundState.players.forEach(function (p, pIdx) {
      var card = document.createElement("div");
      var teamCls = showFixedTeam ? (p.team === "red" ? " team-red" : (p.team === "blue" ? " team-blue" : "")) : "";
      var fixedDotHtml = showFixedTeam ? getTeamDotHtml(p.team) : "";
      var val = normalizeScoreVal(p.scores[h - 1]);
      var hdcpGive = getPlayerHoleHdcpStrokes(roundState, pIdx, h - 1);
      var drawBadgeHtml = "";
      var hCfg = hCfgAll;
      var isDrawJoker = false;
      if (hCfg.mode === "team" && hCfg.teamType === "draw") {
        var hDraw = hDrawInfo ? hDrawInfo.draw : null;
        var dStick = (Array.isArray(hDraw) && hDraw[pIdx]) ? hDraw[pIdx] : "";
        if (dStick === "red") drawBadgeHtml = '<span class="draw-stick-pill">🔴</span>';
        else if (dStick === "green") drawBadgeHtml = '<span class="draw-stick-pill">🟢</span>';
        else if (dStick === "black") {
          isDrawJoker = true;
          var jLbl = (JOKER_PRESETS[hCfg.jokerPreset] || JOKER_PRESETS.bogey).label;
          var jTeamDot = (getDrawJokerTeamColor(hDraw) === "red") ? "🔴" : "🟢";
          drawBadgeHtml = '<span class="draw-stick-pill"><span>' + jTeamDot + '</span>' + buildMiniBlackStickSvg(26, 9) + '<span>조커(' + jLbl + ')</span></span>';
        }
      }
      var hdcpBadgeHtml = (hdcpGive > 0 && !isDrawJoker) ? '<span class="player-hdcp-badge">핸디</span>' : '';

      if (isLiveViewerMode) {
        card.className = "player-card viewer-card" + teamCls;
        var scoreChipHtml = '<span class="vc-hole-score empty">-</span>';
        if (val !== "") {
          var stroke = (pars[h - 1] || 4) + val;
          var diffTxt = val > 0 ? ("+" + val) : (val === 0 ? "E" : String(val));
          var scCls = val < 0 ? "birdie" : (val === 0 ? "par" : "bogey");
          scoreChipHtml = '<span class="vc-hole-score ' + scCls + '">' + stroke + ' (' + diffTxt + ')</span>';
        }
        var bs = calcPlayerBetSummary(p);
        var betPillHtml = "";
        if (bs.filled > 0) {
          var bpCls = bs.sum > 0 ? " pos" : (bs.sum < 0 ? " neg" : "");
          var bmVc = getBetModeDisplayInfo(roundState);
          betPillHtml = '<span class="vc-bet-pill' + bpCls + '">' + bmVc.iconHtml + ' ' + formatSignedBet(bs.sum) + getGameBetUnitSuffix(roundState) + '</span>';
        }
        card.innerHTML = '<div class="vc-row">' +
          '<div class="vc-name-wrap">' + fixedDotHtml + '<span class="vc-name">' + escapeHtmlText(p.name) + '</span>' + drawBadgeHtml + hdcpBadgeHtml + '</div>' +
          '<div class="vc-right">' + betPillHtml + scoreChipHtml + '<div class="tot-score-box">총점: <b id="totDiff_' + pIdx + '">' + formatTotalScoreText(p) + '</b></div></div>' +
          '</div>';
      } else {
        card.className = "player-card" + teamCls;
        var html = '<div class="player-info">' +
          '<div class="player-name-wrap">' +
          '<div class="player-name-btn">' +
          fixedDotHtml +
          '<span class="player-name">' + escapeHtmlText(p.name) + '</span>' +
          drawBadgeHtml +
          hdcpBadgeHtml +
          '</div>' +
          '</div>' +
          '<div class="tot-score-box">총점: <b id="totDiff_' + pIdx + '">' + formatTotalScoreText(p) + '</b></div>' +
          '</div>';

        html += '<div class="btn-group">';
        presets.forEach(function (ps) {
          var isSel = (val !== "" && val === ps);
          var colorClass = ps < 0 ? 'birdie' : (ps === 0 ? 'par' : '');
          var label = ps > 0 ? ("+" + ps) : String(ps);
          html += '<button type="button" class="score-btn ' + colorClass + (isSel ? ' selected' : '') + '" onclick="setScore(' + pIdx + ', ' + ps + ')">' + label + '</button>';
        });
        html += '</div>';
        card.innerHTML = html;
      }

      container.appendChild(card);
    });
  }

  var prevBtn = document.getElementById("prevBtn");
  if (prevBtn) prevBtn.disabled = (h <= 1);
  var saveNextBtn = document.getElementById("saveNextBtn");
  if (saveNextBtn) {
    if (isLiveViewerMode) {
      saveNextBtn.textContent = (h >= 18) ? "📋 전체 카드 보기" : "다음 홀 ▶";
    } else {
      saveNextBtn.textContent = (h >= 18) ? "💾 저장 · 카드 보기" : "💾 저장 · 다음 홀 ▶";
    }
  }

  renderMiniScorecard(holeChanged);
  saveActiveRoundToStorage();
}

function setScore(pIdx, scoreVal) {
  if (isLiveViewerMode) return;
  if (!roundState || !roundState.players[pIdx]) return;
  var curVal = normalizeScoreVal(roundState.players[pIdx].scores[currentHole - 1]);
  // Tap same button again to clear
  roundState.players[pIdx].scores[currentHole - 1] = (curVal === scoreVal) ? "" : scoreVal;
  var autoRes = recalcGameBetsIfAuto();
  saveActiveRoundToStorage();
  renderHole(currentHole, false);
  if (roundState.players[pIdx].scores[currentHole - 1] !== "") {
    if (autoRes && autoRes[currentHole - 1] && isFinalizedAutoResult(autoRes[currentHole - 1])) {
      openBetResultPopup(currentHole, autoRes[currentHole - 1]);
    } else {
      var modeNow = ensureGameConfig(roundState).mode;
      if (modeNow === "manual" && isHoleFilled(currentHole)) {
        openBetKeypadModal(0);
      }
    }
  }
}

function buildScoreSummaryResult(holeNum) {
  var hIdx = holeNum - 1;
  var pars = getOfficialPars();
  var hPar = Number(pars[hIdx]) || 4;
  var minGross = Infinity;
  var rows = [];
  (roundState && Array.isArray(roundState.players) ? roundState.players : []).forEach(function (p, idx) {
    var rel = normalizeScoreVal(Array.isArray(p.scores) ? p.scores[hIdx] : "");
    var gross = (rel === "") ? null : (hPar + rel);
    if (gross !== null && gross < minGross) minGross = gross;
    rows.push({ idx: idx, name: p.name, rel: rel, gross: gross });
  });
  var winners = rows.filter(function (row) { return row.gross !== null && row.gross === minGross; });
  return { status: "score_summary", par: hPar, minGross: isFinite(minGross) ? minGross : hPar, rows: rows, winners: winners };
}

function isFinalizedAutoResult(r) {
  return !!(r && (r.status === "win" || r.status === "split" || r.status === "tie" || r.status === "winA" || r.status === "winB" || r.status === "highlow" || r.status === "score_summary"));
}

var brState = { hole: 1, lastRes: null };

function renderBonusBarInto(el, holeNum) {
  if (!el || !roundState) return;
  var cfg = ensureGameConfig(roundState);
  var isSkins = (cfg.mode === "skins");
  var N = Array.isArray(roundState.players) ? roundState.players.length : 0;
  var showNearBar = isSkins ? (cfg.nearBonus > 0 && cfg.nearCount > 0) : true;
  var showLongBar = isSkins ? (cfg.longBonus > 0 && cfg.longCount > 0) : true;
  if (N >= 1 && (showNearBar || showLongBar)) {
    var allHb = ensureHoleBonuses(roundState);
    var nearUsed = 0;
    var longUsed = 0;
    var nearHoles = [];
    var longHoles = [];
    for (var bi = 0; bi < 18; bi++) {
      if (allHb[bi] && allHb[bi].near >= 0 && allHb[bi].near < N) {
        nearUsed++;
        nearHoles.push((bi + 1) + "H");
      }
      if (allHb[bi] && allHb[bi].long >= 0 && allHb[bi].long < N) {
        longUsed++;
        longHoles.push((bi + 1) + "H");
      }
    }
    var hbRow = allHb[holeNum - 1] || { near: -1, long: -1 };
    var nearFullHere = isSkins && (nearUsed >= cfg.nearCount && hbRow.near < 0);
    var longFullHere = isSkins && (longUsed >= cfg.longCount && hbRow.long < 0);
    var bHtml = '<div class="bk-bonus-hint">' + (isSkins ? '니어·롱기 홀이면 우승자 선택하세요' : '니어·롱기 홀이면 우승자를 선택하세요 (기록용)') + '</div>';
    if (showNearBar) {
      var nearLbl = "";
      if (isSkins) {
        var nearDoneTxt = (nearFullHere && nearHoles.length > 0) ? (" · " + nearHoles.join(",") + " 완료") : "";
        nearLbl = "🎯 니어 (" + cfg.nearBonus + "불" + nearDoneTxt + ")";
      } else {
        var nearRecTxt = nearHoles.length > 0 ? (" (" + (nearHoles.length <= 2 ? nearHoles.join(",") : (nearHoles.length + "회")) + ")") : "";
        nearLbl = "🎯 니어" + nearRecTxt;
      }
      bHtml += '<div class="bk-bonus-row"><span class="bk-bonus-lbl">' + nearLbl + '</span><div class="bk-bonus-pills">';
      roundState.players.forEach(function (pl, pi) {
        var pCls = "bk-bonus-pill" + (hbRow.near === pi ? " active" : (nearFullHere ? " is-full" : ""));
        bHtml += '<button type="button" class="' + pCls + '" onclick="toggleHoleBonusWinner(\'near\', ' + pi + ', ' + holeNum + ')">' + escapeHtmlText(pl.name) + '</button>';
      });
      bHtml += '</div></div>';
    }
    if (showLongBar) {
      var longLbl = "";
      if (isSkins) {
        var longDoneTxt = (longFullHere && longHoles.length > 0) ? (" · " + longHoles.join(",") + " 완료") : "";
        longLbl = "🚀 롱기 (" + cfg.longBonus + "불" + longDoneTxt + ")";
      } else {
        var longRecTxt = longHoles.length > 0 ? (" (" + (longHoles.length <= 2 ? longHoles.join(",") : (longHoles.length + "회")) + ")") : "";
        longLbl = "🚀 롱기" + longRecTxt;
      }
      bHtml += '<div class="bk-bonus-row"><span class="bk-bonus-lbl">' + longLbl + '</span><div class="bk-bonus-pills">';
      roundState.players.forEach(function (pl, pi) {
        var pClsL = "bk-bonus-pill" + (hbRow.long === pi ? " active" : (longFullHere ? " is-full" : ""));
        bHtml += '<button type="button" class="' + pClsL + '" onclick="toggleHoleBonusWinner(\'long\', ' + pi + ', ' + holeNum + ')">' + escapeHtmlText(pl.name) + '</button>';
      });
      bHtml += '</div></div>';
    }
    el.innerHTML = bHtml;
    el.style.display = "flex";
  } else {
    el.style.display = "none";
    el.innerHTML = "";
  }
}

function openBetResultPopup(holeNum, res) {
  if (!roundState || !res || !isFinalizedAutoResult(res)) return;
  var activeToastEl = document.getElementById("toast");
  if (activeToastEl) activeToastEl.classList.remove("show");
  brState.hole = holeNum;
  brState.lastRes = res;
  var cfg = ensureGameConfig(roundState);
  var isScoreSummary = (res.status === "score_summary");
  var isTeam = (cfg.mode === "team");
  var isTie = (res.status === "tie");
  var hIdx = holeNum - 1;
  var unitSuffix = isTeam ? "점" : "불";
  var brPars = (typeof getOfficialPars === "function") ? getOfficialPars() : [];
  var brHPar = Number(brPars[hIdx]) || 4;

  var titleEl = document.getElementById("brModalTitle");
  if (titleEl) {
    if (isScoreSummary) {
      titleEl.textContent = (cfg.mode === "manual" ? "✏️ " : "⛳ ") + holeNum + "H (Par " + brHPar + ") 스코어 결과";
    } else {
      var bmTitle = getBetModeDisplayInfo(roundState);
      titleEl.innerHTML = bmTitle.iconHtml + " " + holeNum + "H (Par " + brHPar + ") " + bmTitle.name + " 결과";
    }
  }

  var headlineEl = document.getElementById("brHeadline");
  var playersRow = document.getElementById("brPlayersRow");
  var reasonEl = document.getElementById("brReasonBox");

  if (isScoreSummary) {
    var sr = buildScoreSummaryResult(holeNum);
    brState.lastRes = sr;
    var minRel = sr.minGross - sr.par;
    var minRelTxt = (minRel === 0) ? "E" : (minRel > 0 ? ("+" + minRel) : String(minRel));
    if (headlineEl) {
      if (sr.rows.length <= 1 && sr.rows[0] && sr.rows[0].gross !== null) {
        headlineEl.textContent = "⛳ " + holeNum + "H (Par " + sr.par + ") · " + sr.rows[0].gross + "타 (" + minRelTxt + ")";
      } else if (sr.winners.length === 1) {
        headlineEl.textContent = "🏆 최저타 " + sr.winners[0].name + " (" + sr.minGross + "타, " + minRelTxt + ")";
      } else if (sr.winners.length > 1) {
        headlineEl.textContent = "🤝 공동 최저타 " + sr.winners.map(function (w) { return w.name; }).join("·") + " (" + sr.minGross + "타, " + minRelTxt + ")";
      } else {
        headlineEl.textContent = "⛳ " + holeNum + "H (Par " + sr.par + ") 스코어";
      }
      headlineEl.className = "br-headline is-score";
    }
    if (playersRow) {
      var showFixedS = isFixedTeamDisplayActive(roundState);
      playersRow.innerHTML = sr.rows.map(function (row) {
        var pl = roundState.players[row.idx];
        var isBest = (sr.rows.length > 1 && row.gross !== null && row.gross === sr.minGross);
        var relStr = (row.rel === "") ? "-" : (row.rel === 0 ? "E" : (row.rel > 0 ? ("+" + row.rel) : String(row.rel)));
        var valStr = (row.gross === null) ? "-" : (row.gross + "타 (" + relStr + ")");
        var pPrefix = (showFixedS && pl) ? getTeamDotHtml(pl.team) : "";
        return '<div class="br-player-chip' + (isBest ? ' is-win' : '') + '">' +
          '<span class="br-pc-name">' + pPrefix + escapeHtmlText(row.name) + '</span>' +
          '<span class="br-pc-val' + (isBest ? ' pos' : '') + '">' + valStr + '</span>' +
          '</div>';
      }).join("");
    }
    if (reasonEl) {
      var hbS = ensureHoleBonuses(roundState)[hIdx];
      var sParts = [];
      if (hbS && hbS.near >= 0 && roundState.players[hbS.near]) sParts.push("🎯 니어: " + roundState.players[hbS.near].name);
      if (hbS && hbS.long >= 0 && roundState.players[hbS.long]) sParts.push("🚀 롱기: " + roundState.players[hbS.long].name);
      if (sParts.length > 0) {
        reasonEl.textContent = sParts.join(" · ");
        reasonEl.className = "br-reason-box is-score";
        reasonEl.style.display = "block";
      } else {
        reasonEl.textContent = "";
        reasonEl.style.display = "none";
      }
    }
  } else {
    var headlineTxt = "";
    if (!isTeam) {
      if (res.status === "win" && roundState.players[res.winnerIdx]) {
        headlineTxt = "🏆 " + roundState.players[res.winnerIdx].name + " 승! (" + formatSignedBet(res.potWin) + "불" + (res.skinsWon > 1 ? ", 이월 포함" : "") + ")";
      } else if (res.status === "split") {
        headlineTxt = "🤝 공동 1등 분할! (각 " + formatSignedBet(res.splitEach) + "불" + (res.skinsWon > 1 ? ", 이월 포함" : "") + ")";
      } else if (res.status === "tie") {
        headlineTxt = cfg.skinsCarryOver
          ? ("🤝 동타 · 다음 홀 이월 (누적 " + res.carryAfter + "스킨)")
          : "🤝 동타 (무승부)";
      }
    } else {
      if (res.status === "winA" || res.status === "winB") {
        var wTeamName = (res.status === "winA")
          ? (cfg.teamType === "draw" ? "🔴팀" : "🔴 A팀")
          : (cfg.teamType === "draw" ? "🟢팀" : "🔵 B팀");
        var hTags = [];
        if (res.mult > 1) hTags.push("×" + res.mult + " 배판");
        if (res.carryBefore > 0) hTags.push("이월 " + res.carryBefore + " 포함");
        headlineTxt = "🏆 " + wTeamName + " 승! (+" + res.winPts + "점" + (hTags.length ? (", " + hTags.join(" · ")) : "") + ")";
      } else if (res.status === "tie") {
        var hMultTag = (res.mult > 1) ? (" · ×" + res.mult + " 배판") : "";
        if (holeNum === 18) {
          headlineTxt = (cfg.teamCarryOver && res.carryAfter > 0)
            ? ("🤝 18H 무승부 종료" + hMultTag + " (누적 +" + res.carryAfter + "점 · 필요 시 " + (cfg.teamType === "draw" ? "뽑기수정" : "팀전수정") + ")")
            : ("🤝 18H 무승부 종료" + hMultTag);
        } else {
          headlineTxt = cfg.teamCarryOver
            ? (cfg.teamType === "draw"
              ? ("🤝 동타 · 같은 팀 이월 (누적 +" + res.carryAfter + "점" + (res.hadJoker ? " · 조커 해제" : "") + ")")
              : ("🤝 동타" + hMultTag + " · 다음 홀 이월 (누적 +" + res.carryAfter + "점)"))
            : ("🤝 동타" + hMultTag + " (무승부)");
        }
      } else if (res.status === "highlow") {
        var hlPref = (res.mult > 1) ? ("[×" + res.mult + " 배판] ") : "";
        if (res.ptsA > res.ptsB) {
          headlineTxt = hlPref + "🏆 🔴 A팀 우세 (A +" + res.ptsA + "점 · B +" + res.ptsB + "점)";
        } else if (res.ptsB > res.ptsA) {
          headlineTxt = hlPref + "🏆 🔵 B팀 우세 (A +" + res.ptsA + "점 · B +" + res.ptsB + "점)";
        } else if (res.ptsA > 0) {
          headlineTxt = hlPref + "🤝 무승부 (A +" + res.ptsA + "점 · B +" + res.ptsB + "점)";
        } else {
          headlineTxt = hlPref + "🤝 동타 (전 항목 무승부/이월)";
        }
      }
    }

    if (headlineEl) {
      headlineEl.textContent = headlineTxt;
      headlineEl.className = "br-headline" + (isTie || (res.status === "highlow" && res.ptsA === res.ptsB) ? " is-tie" : (isTeam ? " is-team" : ""));
    }

    if (playersRow) {
      var brTeamGroups = isTeam ? getHoleTeamGroups(roundState, hIdx) : null;
      if (brTeamGroups) {
        playersRow.innerHTML = brTeamGroups.map(function (tg) {
          var isWinChip = (typeof tg.holeVal === "number" && tg.holeVal > 0);
          var valStr = (tg.holeVal === "") ? "-" : (tg.holeVal > 0 ? (formatSignedBet(tg.holeVal) + unitSuffix) : ("0" + unitSuffix));
          var memHtml = tg.members.map(function (m) {
            var scTxt = "";
            if (m.gross !== null) {
              scTxt = m.isJoker ? ("(" + m.gross + "→<b>" + m.jokerGross + "</b>)") : ("(" + m.gross + ")");
            }
            return escapeHtmlText(m.name) + scTxt;
          }).join(" · ");
          return '<div class="br-team-chip' + (isWinChip ? ' is-win' : '') + '">' +
            '<div class="br-tc-top">' +
            '<span class="br-tc-title">' + tg.dot + ' ' + tg.label + '</span>' +
            '<span class="br-pc-val' + (isWinChip ? ' pos' : '') + '">' + valStr + '</span>' +
            '</div>' +
            '<div class="br-tc-members">' + memHtml + '</div>' +
            '</div>';
        }).join("");
      } else {
        var drawRow = (isTeam && cfg.teamType === "draw") ? getEffectiveHoleDrawInfo(roundState, hIdx).draw : null;
        var brJokerInfo = JOKER_PRESETS[cfg.jokerPreset] || JOKER_PRESETS.bogey;
        var brJokerGross = Math.max(1, brHPar + brJokerInfo.diff);
        playersRow.innerHTML = roundState.players.map(function (p, idx) {
          var val = normalizeBetVal(Array.isArray(p.bets) ? p.bets[hIdx] : "");
          var isWinChip = (typeof val === "number" && val > 0);
          var prefixHtml = "";
          var isDrawJokerChip = false;
          if (isTeam) {
            if (cfg.teamType === "draw" && Array.isArray(drawRow)) {
              var tip = drawRow[idx];
              if (tip === "red") prefixHtml = "<span>🔴</span>";
              else if (tip === "green") prefixHtml = "<span>🟢</span>";
              else if (tip === "black") {
                isDrawJokerChip = true;
                var jDotPop = (getDrawJokerTeamColor(drawRow) === "red") ? "🔴" : "🟢";
                prefixHtml = '<span>' + jDotPop + '</span>' + buildMiniBlackStickSvg(24, 9);
              }
            } else {
              if (p.team === "red") prefixHtml = "<span>🔴</span>";
              else if (p.team === "blue") prefixHtml = "<span>🔵</span>";
            }
          }
          var brRawSc = normalizeScoreVal(Array.isArray(p.scores) ? p.scores[hIdx] : "");
          var brScoreHtml = "";
          if (brRawSc !== "") {
            if (isDrawJokerChip) {
              brScoreHtml = '<span class="br-pc-score">(' + (brHPar + brRawSc) + '→<b>' + brJokerGross + '</b>)</span>';
            } else {
              brScoreHtml = '<span class="br-pc-score">(' + (brHPar + brRawSc) + ')</span>';
            }
          }
          var valStr = (val === "") ? "-" : (val > 0 ? (formatSignedBet(val) + unitSuffix) : ("0" + unitSuffix));
          return '<div class="br-player-chip' + (isWinChip ? ' is-win' : '') + '">' +
            '<span class="br-pc-name-wrap"><span class="br-pc-name">' + prefixHtml + escapeHtmlText(p.name) + '</span>' + brScoreHtml + '</span>' +
            '<span class="br-pc-val' + (isWinChip ? ' pos' : '') + '">' + valStr + '</span>' +
            '</div>';
        }).join("");
      }
    }

    if (reasonEl) {
      reasonEl.textContent = res.reason || "";
      reasonEl.className = "br-reason-box" + (isTeam ? " is-team" : "");
      reasonEl.style.display = res.reason ? "block" : "none";
    }
  }

  var editBtn = document.getElementById("brEditBetBtn");
  if (editBtn) {
    var hasAnyBetHere = isScoreSummary && roundState.players.some(function (p) {
      return normalizeBetVal(Array.isArray(p.bets) ? p.bets[hIdx] : "") !== "";
    });
    var bmPop = getBetModeDisplayInfo(roundState);
    editBtn.textContent = (isScoreSummary && !hasAnyBetHere) ? ("✏️ " + bmPop.name + "입력") : ("✏️ " + bmPop.name + "수정");
  }

  var brBonusEl = document.getElementById("brBonusBar");
  if (brBonusEl) {
    brBonusEl.style.display = "none";
    brBonusEl.innerHTML = "";
  }
  var brMemoLbl = document.getElementById("brHoleMemoLbl");
  if (brMemoLbl) brMemoLbl.textContent = "📝 " + holeNum + "H 메모";
  var brMemoInp = document.getElementById("brHoleMemoInput");
  if (brMemoInp) {
    ensureNotesArray(roundState);
    var noteVal = (roundState.notes && roundState.notes[hIdx]) ? roundState.notes[hIdx] : "";
    if (document.activeElement !== brMemoInp || brMemoInp.value !== noteVal) {
      brMemoInp.value = noteVal;
    }
  }

  var nextBtn = document.getElementById("brNextHoleBtn");
  if (nextBtn) {
    nextBtn.textContent = (holeNum >= 18) ? "📋 카드 보기" : "다음 홀 ▶";
  }

  var modal = document.getElementById("betResultPopup");
  if (modal) modal.style.display = "flex";
}

function closeBetResultPopup() {
  var modal = document.getElementById("betResultPopup");
  if (modal) modal.style.display = "none";
}

function editBetFromResultPopup() {
  closeBetResultPopup();
  openBetKeypadModal(0);
}

function nextHoleFromResultPopup() {
  closeBetResultPopup();
  saveAndNextHole();
}

function goToHole(holeNum) {
  if (holeNum === currentHole) return;
  if (isLiveViewerMode) {
    renderHole(holeNum, true);
    return;
  }
  var missingList = [];
  if (holeNum > currentHole) {
    var checkUpTo = (holeNum === currentHole + 1 && !isHoleFilled(currentHole)) ? (currentHole - 1) : (holeNum - 1);
    missingList = getMissingHolesList(checkUpTo);
  }
  renderHole(holeNum, true);
  if (missingList.length > 0) {
    showToast("⚠️ 이전 홀(" + missingList.map(function (m) { return m + "H"; }).join(", ") + ")에 미입력 점수가 있습니다.", 3500);
  }
}

function prevHole() {
  if (currentHole > 1) renderHole(currentHole - 1, true);
}

function needsDrawBeforeNextHole(h) {
  if (isLiveViewerMode || !roundState || !Array.isArray(roundState.players) || roundState.players.length === 0) return false;
  var cfg = ensureGameConfig(roundState);
  if (cfg.mode !== "team" || cfg.teamType !== "draw") return false;
  if (!isHoleFilled(h)) return false;
  if (ensureBetManualHoles(roundState)[h - 1]) return false;
  var drawInfo = getEffectiveHoleDrawInfo(roundState, h - 1);
  if (drawInfo && Array.isArray(drawInfo.draw) && drawInfo.draw.length >= roundState.players.length) {
    var allValid = true;
    for (var i = 0; i < roundState.players.length; i++) {
      var sv = drawInfo.draw[i];
      if (sv !== "red" && sv !== "green" && sv !== "black") {
        allValid = false;
        break;
      }
    }
    if (allValid) return false;
  }
  return true;
}

function openDrawRemindModal(h) {
  var modal = document.getElementById("drawRemindModal");
  if (!modal) {
    proceedSaveAndNextHole();
    return;
  }
  var titleEl = document.getElementById("drawRemindTitle");
  var msgEl = document.getElementById("drawRemindMsg");
  var skipBtn = document.getElementById("drawRemindSkipBtn");
  if (titleEl) titleEl.textContent = h + "H 뽑기통을 아직 안 뽑았습니다";
  if (msgEl) {
    msgEl.innerHTML = (h < 18)
      ? ("<b>" + h + "H 점수는 저장되었습니다.</b><br>뽑기통을 뽑으면 팀·승부가 자동 계산됩니다.<br>실물 사용·건너뛰기는 <b style=\"white-space:nowrap;\">그냥 다음 홀</b>을 눌러 주세요.")
      : ("<b>18H 점수는 저장되었습니다.</b><br>뽑기통을 뽑으면 마지막 홀 승부와 합계가 자동 계산됩니다.<br>건너뛰기는 <b style=\"white-space:nowrap;\">그냥 카드 보기</b>를 눌러 주세요.");
  }
  if (skipBtn) skipBtn.textContent = (h < 18) ? "그냥 다음 홀" : "그냥 카드 보기";
  modal.style.display = "flex";
}

function closeDrawRemindModal() {
  var modal = document.getElementById("drawRemindModal");
  if (modal) modal.style.display = "none";
}

function openDrawTubeFromRemindModal() {
  closeDrawRemindModal();
  if (!roundState || isLiveViewerMode) return;
  openDrawTubeModal();
}

function skipDrawAndProceedNextHole() {
  closeDrawRemindModal();
  if (!roundState || isLiveViewerMode) return;
  proceedSaveAndNextHole();
}

function proceedSaveAndNextHole() {
  if (currentHole < 18) {
    var savedHole = currentHole;
    if (typeof stopShotMeasureOnSave === "function") {
      stopShotMeasureOnSave(savedHole);
    }
    var prevMissing = getMissingHolesList(savedHole - 1);
    var missingWarn = prevMissing.length > 0
      ? ("\n⚠️ 이전 홀(" + prevMissing.map(function (m) { return m + "H"; }).join(", ") + ") 점수 입력이 누락되어 있습니다.")
      : "";
    renderHole(savedHole + 1, true);
    showToast("✅ " + savedHole + "H 저장 완료! → " + (savedHole + 1) + "H 이동" + missingWarn, prevMissing.length > 0 ? 3800 : 2500);
  } else {
    if (typeof stopShotMeasureOnSave === "function") {
      stopShotMeasureOnSave(18);
    }
    var allMissing18 = getMissingHolesList(18);
    if (allMissing18.length > 0) {
      showToast("✅ 18H 저장 완료!\n⚠️ 미입력 홀(" + allMissing18.map(function (m) { return m + "H"; }).join(", ") + ")을 확인해주세요.", 4000);
    } else {
      showToast("🎉 18홀 모든 점수 저장 완료!", 2800);
    }
    openScorecardModal();
  }
}

function saveAndNextHole() {
  if (isLiveViewerMode) {
    if (currentHole < 18) {
      renderHole(currentHole + 1, true);
    } else {
      openScorecardModal(miniBoardMode === "bet" ? "bet" : "score");
    }
    return;
  }
  saveActiveRoundToStorage();
  if (needsDrawBeforeNextHole(currentHole)) {
    openDrawRemindModal(currentHole);
    return;
  }
  proceedSaveAndNextHole();
}

var miniBoardMode = "score"; // "score" | "bet"

function switchMiniBoardMode(mode) {
  miniBoardMode = (mode === "bet") ? "bet" : "score";
  var scoreBtn = document.getElementById("miniModeScoreBtn");
  var betBtn = document.getElementById("miniModeBetBtn");
  if (scoreBtn) scoreBtn.className = "mini-sc-mode-btn" + (miniBoardMode === "score" ? " active" : "");
  if (betBtn) betBtn.className = "mini-sc-mode-btn" + (miniBoardMode === "bet" ? " active" : "");
  renderMiniScorecard(false);
}

function renderMiniScorecard(scrollToActive) {
  var scrollEl = document.getElementById("miniScScroll");
  if (!scrollEl || !roundState || !roundState.players) return;

  var players = roundState.players;
  var isBet = (miniBoardMode === "bet");
  var isNoneMirror = isBet && isNoneScoreBetMirror(roundState);
  var useTeamBetBoard = isBet && isFixedTeamBetBoard(roundState);
  var wrapEl = document.getElementById("miniScorecardWrap");
  if (wrapEl) {
    wrapEl.className = "mini-sc-wrap " + (isBet ? "mode-bet" : "mode-score");
  }
  var bmMsc = getBetModeDisplayInfo(roundState);
  var miniModeBetBtnEl = document.getElementById("miniModeBetBtn");
  if (miniModeBetBtnEl) miniModeBetBtnEl.innerHTML = bmMsc.iconHtml + " " + bmMsc.name + " 보기";
  var openTab = isBet ? "bet" : "score";
  var nameLabel = useTeamBetBoard ? (bmMsc.iconHtml + " 팀") : (isBet ? (bmMsc.iconHtml + " " + bmMsc.name) : "⛳ 스코어");
  var sumLabel = isBet ? bmMsc.sumLabel : "총점";

  var html = '<table class="mini-sc-table' + (useTeamBetBoard ? ' is-team-bet' : '') + '"><thead><tr>' +
    '<th class="msc-col-name" onclick="openScorecardModal(\'' + openTab + '\')">' + nameLabel + '</th>';
  for (var h = 1; h <= 18; h++) {
    var curThCls = (h === currentHole) ? " msc-cur-hole" : "";
    html += '<th class="msc-col-hole' + curThCls + '" id="mscHoleTh_' + h + '" onclick="goToHole(' + h + ')">' + h + '</th>';
  }
  html += '<th class="msc-col-sum" onclick="openScorecardModal(\'' + openTab + '\')">' + sumLabel + '</th></tr></thead><tbody>';

  if (useTeamBetBoard) {
    var teamRowsMsc = getFixedTeamBetRows(roundState) || [];
    teamRowsMsc.forEach(function (tr) {
      html += '<tr><td class="msc-col-name is-team-cell" onclick="openScorecardModal(\'bet\')">' +
        '<div class="msc-team-lbl">' + tr.dot + ' ' + tr.label + '</div>' +
        '<div class="msc-team-members">' + escapeHtmlText(tr.memberNames.join("·")) + '</div>' +
        '</td>';
      for (var htb = 1; htb <= 18; htb++) {
        var tbVal = tr.holeVals[htb - 1];
        var curTdClsTb = (htb === currentHole) ? " msc-cur-hole" : "";
        if (tbVal !== "") {
          var tbCls = tbVal > 0 ? " sc-bet-pos" : (tbVal < 0 ? " sc-bet-neg" : "");
          html += '<td class="msc-col-hole' + curTdClsTb + tbCls + '" onclick="goToHole(' + htb + ')">' + formatSignedBet(tbVal) + '</td>';
        } else {
          html += '<td class="msc-col-hole' + curTdClsTb + '" style="color:#adb5bd;" onclick="goToHole(' + htb + ')">.</td>';
        }
      }
      var tbSumCls = tr.filled > 0 ? (tr.totalSum > 0 ? " sc-bet-pos" : (tr.totalSum < 0 ? " sc-bet-neg" : "")) : "";
      var tbSumTxt = tr.filled > 0 ? (formatSignedBet(tr.totalSum) + "점") : "-";
      html += '<td class="msc-col-sum' + tbSumCls + '" onclick="openScorecardModal(\'bet\')">' + tbSumTxt + '</td></tr>';
    });
  } else {
    var showFixedTeamMsc = isFixedTeamDisplayActive(roundState);
    players.forEach(function (p) {
      html += '<tr><td class="msc-col-name" onclick="openScorecardModal(\'' + openTab + '\')">' + (showFixedTeamMsc ? getTeamDotHtml(p.team) : "") + escapeHtmlText(p.name) + '</td>';
      if (isBet && !isNoneMirror) {
        var bets = Array.isArray(p.bets) ? p.bets : [];
        var bs = calcPlayerBetSummary(p);
        for (var hb = 1; hb <= 18; hb++) {
          var bVal = normalizeBetVal(bets[hb - 1]);
          var curTdClsB = (hb === currentHole) ? " msc-cur-hole" : "";
          if (bVal !== "") {
            var bCls = bVal > 0 ? " sc-bet-pos" : (bVal < 0 ? " sc-bet-neg" : "");
            html += '<td class="msc-col-hole' + curTdClsB + bCls + '" onclick="goToHole(' + hb + ')">' + formatSignedBet(bVal) + '</td>';
          } else {
            html += '<td class="msc-col-hole' + curTdClsB + '" style="color:#adb5bd;" onclick="goToHole(' + hb + ')">.</td>';
          }
        }
        var bSumCls = bs.filled > 0 ? (bs.sum > 0 ? " sc-bet-pos" : (bs.sum < 0 ? " sc-bet-neg" : "")) : "";
        var bSumTxt = bs.filled > 0 ? (formatSignedBet(bs.sum) + getGameBetUnitSuffix(roundState)) : "-";
        html += '<td class="msc-col-sum' + bSumCls + '" onclick="openScorecardModal(\'bet\')">' + bSumTxt + '</td></tr>';
      } else {
        var s = calcPlayerSummary(p);
        for (var h2 = 1; h2 <= 18; h2++) {
          var val = normalizeScoreVal(p.scores[h2 - 1]);
          var curTdCls = (h2 === currentHole) ? " msc-cur-hole" : "";
          if (val !== "") {
            var valCls = val < 0 ? " sc-val-birdie" : (val === 0 ? " sc-val-par" : "");
            var txt = val > 0 ? ("+" + val) : String(val);
            html += '<td class="msc-col-hole' + curTdCls + valCls + '" onclick="goToHole(' + h2 + ')">' + txt + '</td>';
          } else {
            html += '<td class="msc-col-hole' + curTdCls + '" style="color:#adb5bd;" onclick="goToHole(' + h2 + ')">.</td>';
          }
        }
        var diffText = s.diffSum > 0 ? ("+" + s.diffSum) : (s.diffSum === 0 ? "E" : String(s.diffSum));
        var sumCellText = s.filled > 0 ? (diffText + "(" + s.strokeSum + ")") : "-";
        html += '<td class="msc-col-sum" onclick="openScorecardModal(\'' + openTab + '\')">' + sumCellText + '</td></tr>';
      }
    });
  }

  html += '</tbody></table>';
  var prevScroll = scrollEl.scrollLeft;
  scrollEl.innerHTML = html;
  renderMiniBetMemoBar();

  if (scrollToActive) {
    requestAnimationFrame(function () {
      var activeTh = document.getElementById("mscHoleTh_" + currentHole);
      if (activeTh && scrollEl) {
        var leftFixedW = useTeamBetBoard ? 82 : 64;
        var rightFixedW = 68;
        var visibleW = scrollEl.clientWidth - leftFixedW - rightFixedW;
        var visibleCenter = leftFixedW + (visibleW / 2);
        var thCenter = activeTh.offsetLeft + (activeTh.offsetWidth / 2);
        scrollEl.scrollLeft = Math.max(0, thCenter - visibleCenter);
      }
    });
  } else {
    scrollEl.scrollLeft = prevScroll;
  }
}

function renderMiniBetMemoBar() {
  var memoBar = document.getElementById("miniBetMemoBar");
  if (!memoBar) return;
  if (miniBoardMode !== "bet" || !roundState) {
    memoBar.style.display = "none";
    memoBar.innerHTML = "";
    return;
  }
  var memos = getFilledHoleMemos();
  if (memos.length === 0) {
    memoBar.style.display = "none";
    memoBar.innerHTML = "";
    return;
  }
  var html = '<span class="mbm-lead" onclick="openScorecardModal(\'bet\')">📝 메모</span>';
  memos.forEach(function (m) {
    var curCls = (m.hole === currentHole) ? " is-cur" : "";
    html += '<button type="button" class="mbm-chip' + curCls + '" onclick="openHoleBetFromMemo(' + m.hole + ')">' +
      '<b>' + m.hole + 'H</b>' + escapeHtmlText(m.text) + '</button>';
  });
  memoBar.innerHTML = html;
  memoBar.style.display = "flex";
}

function openHoleBetFromMemo(holeNum) {
  var h = Math.max(1, Math.min(18, Number(holeNum) || currentHole));
  if (h !== currentHole) {
    renderHole(h, true);
  }
  if (isLiveViewerMode) {
    openScorecardModal("bet");
  } else {
    openBetKeypadModal(0);
  }
}

/* ============================================================================
 * Player Names & Round Setup / History Modal
 * ============================================================================ */
var rsTeamDrafts = ["", "", "", ""];
var rsGameModeDraft = "none";
var rsTeamTypeDraft = "mul";
var rsTeamJokerDraft = "bogey";
var rsDrawCalcDraft = "add";
var rsSkinsCarryDraft = true;
var rsSkinsHdcpDraft = true;
var rsTeamCarryDraft = true;
var rsTeamHdcpDraft = false;
var landingScreenMode = "start"; // "start" | "edit"

function clearRoundScoresOnly(rs) {
  if (!rs) return;
  if (livePushTimer) {
    clearTimeout(livePushTimer);
    livePushTimer = null;
  }
  rs.roundId = makeRoundId();
  rs.dateStr = getTodayDateStr();
  rs.currentHole = 1;
  rs.liveRoomId = "";
  rs.liveHostKey = "";
  if (Array.isArray(rs.players)) {
    rs.players.forEach(function (p) {
      if (!p) return;
      p.scores = new Array(18).fill("");
      p.bets = new Array(18).fill("");
    });
  }
  rs.notes = new Array(18).fill("");
  rs.betManualHoles = new Array(18).fill(false);
  rs.holeBonuses = createEmptyHoleBonuses();
  rs.holeDraws = createEmptyHoleDraws();
  rs.holeMultipliers = createEmptyHoleMultipliers();
}

function syncSetupTeamButtons() {
  for (var i = 0; i < 4; i++) {
    var t = rsTeamDrafts[i] || "";
    var redBtn = document.getElementById("rsTeamRed_" + i);
    var blueBtn = document.getElementById("rsTeamBlue_" + i);
    if (redBtn) redBtn.className = "rs-team-btn red" + (t === "red" ? " active" : "");
    if (blueBtn) blueBtn.className = "rs-team-btn blue" + (t === "blue" ? " active" : "");
  }
}

function selectSetupGameMode(mode) {
  rsGameModeDraft = (mode === "skins" || mode === "team" || mode === "draw" || mode === "manual") ? mode : "none";
  syncSetupGameUi();
}

function selectSetupTeamType(type) {
  rsTeamTypeDraft = (type && type !== "draw" && TEAM_TYPE_DESCS[type]) ? type : "mul";
  syncSetupGameUi();
}

function selectSetupJokerPreset(preset) {
  rsTeamJokerDraft = (preset && JOKER_PRESETS[preset]) ? preset : "bogey";
  syncSetupGameUi();
}

function selectSetupDrawCalc(calc) {
  rsDrawCalcDraft = (calc === "mul") ? "mul" : "add";
  syncSetupGameUi();
}

function toggleSetupSkinsCarry() {
  rsSkinsCarryDraft = !rsSkinsCarryDraft;
  syncSetupGameUi();
}

function toggleSetupSkinsHdcp() {
  rsSkinsHdcpDraft = !rsSkinsHdcpDraft;
  syncSetupGameUi();
}

function toggleSetupTeamCarry() {
  rsTeamCarryDraft = !rsTeamCarryDraft;
  syncSetupGameUi();
}

function toggleSetupTeamHdcp() {
  rsTeamHdcpDraft = !rsTeamHdcpDraft;
  syncSetupGameUi();
}

function formatPotNum(n) {
  var r = Math.round((Number(n) || 0) * 100) / 100;
  if (Object.is(r, -0)) r = 0;
  return String(r);
}

function parseSetupBonusCount(id) {
  var el = document.getElementById(id);
  if (!el) return 1;
  var raw = String(el.value || "").trim();
  if (raw === "") return 1;
  var n = Number(raw);
  if (!isFinite(n)) return 1;
  return Math.max(0, Math.min(18, Math.round(n)));
}

function updateSkinsTotalPreview() {
  var unitInp = document.getElementById("rsSkinsUnitInput");
  var nearInp = document.getElementById("rsNearBonusInput");
  var longInp = document.getElementById("rsLongBonusInput");
  var unitVal = unitInp ? Number(unitInp.value) : 0;
  if (!isFinite(unitVal) || unitVal < 0) unitVal = 0;
  unitVal = Math.round(unitVal * 100) / 100;
  var nearAmt = nearInp ? Number(nearInp.value) : 0;
  if (!isFinite(nearAmt) || nearAmt < 0) nearAmt = 0;
  nearAmt = Math.round(nearAmt * 100) / 100;
  var longAmt = longInp ? Number(longInp.value) : 0;
  if (!isFinite(longAmt) || longAmt < 0) longAmt = 0;
  longAmt = Math.round(longAmt * 100) / 100;
  var nearCnt = parseSetupBonusCount("rsNearCountInput");
  var longCnt = parseSetupBonusCount("rsLongCountInput");

  var isEditModePreview = (typeof landingScreenMode !== "undefined" && landingScreenMode === "edit");
  var activePlayers = 0;
  for (var i = 0; i < 4; i++) {
    var pInp = document.getElementById("rsPlayerInput_" + i);
    var pNm = pInp ? pInp.value.trim() : "";
    if (pNm !== "") {
      activePlayers++;
    } else if (isEditModePreview && roundState && Array.isArray(roundState.players) && roundState.players[i]) {
      activePlayers++;
    }
  }
  var N = activePlayers > 0 ? activePlayers : 4;

  var holesPot = Math.round(18 * unitVal * 100) / 100;
  var nearPot = Math.round(nearAmt * nearCnt * 100) / 100;
  var longPot = Math.round(longAmt * longCnt * 100) / 100;
  var totalPot = Math.round((holesPot + nearPot + longPot) * 100) / 100;
  var perPlayer = Math.round((totalPot / N) * 100) / 100;

  var totalEl = document.getElementById("rsSkinsTotalVal");
  var perEl = document.getElementById("rsSkinsPerPlayerVal");
  var formulaEl = document.getElementById("rsSkinsTotalFormula");
  if (totalEl) totalEl.textContent = formatPotNum(totalPot) + "불";
  if (perEl) perEl.textContent = "1인 " + formatPotNum(perPlayer) + "불 (" + (activePlayers > 0 ? (N + "명") : "4명 기준") + ")";
  if (formulaEl) {
    formulaEl.textContent =
      "18홀(" + formatPotNum(holesPot) + "불) + 니어(" + formatPotNum(nearAmt) + "불×" + nearCnt + ") + 롱기(" + formatPotNum(longAmt) + "불×" + longCnt + ")";
  }
  updateSetupHdcpHolesPreview();
  syncSetupTeamRuleDescHint();
}

function getSetupTeamSummary() {
  var isEditModePreview = (typeof landingScreenMode !== "undefined" && landingScreenMode === "edit");
  var total = 0;
  var red = 0;
  var blue = 0;
  var allAssigned = true;
  for (var i = 0; i < 4; i++) {
    var pInp = document.getElementById("rsPlayerInput_" + i);
    var pNm = pInp ? pInp.value.trim() : "";
    var active = (pNm !== "") || (isEditModePreview && roundState && Array.isArray(roundState.players) && roundState.players[i]);
    if (!active) continue;
    total++;
    if (rsTeamDrafts[i] === "red") red++;
    else if (rsTeamDrafts[i] === "blue") blue++;
    else allAssigned = false;
  }
  return { total: total, red: red, blue: blue, allAssigned: allAssigned };
}

function getSetupNamedPlayerCount() {
  return getSetupTeamSummary().total;
}

function syncSetupTeamRuleDescHint() {
  var descEl = document.getElementById("rsTeamRuleDesc");
  var isDrawDraft = (rsGameModeDraft === "draw");
  var isTeamDraft = (rsGameModeDraft === "team");
  var summary = getSetupTeamSummary();
  var isTwo = (summary.total === 2);
  var isThree = (summary.total === 3);
  var isFourUnbalanced = (summary.total === 4 && summary.allAssigned && summary.red > 0 && summary.blue > 0 && summary.red !== summary.blue);

  var unavailMap = {
    mul: isTeamDraft && (isThree || isFourUnbalanced),
    add: isTeamDraft && (isThree || isFourUnbalanced),
    fourball: false,
    highlow: isTeamDraft && (isTwo || isThree || isFourUnbalanced)
  };
  var titleMap = {
    mul: isThree ? "3명(2:1)은 베스트볼만 가능합니다" : (isFourUnbalanced ? "양 팀 인원이 같아야(2:2) 가능합니다" : ""),
    add: isThree ? "3명(2:1)은 베스트볼만 가능합니다" : (isFourUnbalanced ? "양 팀 인원이 같아야(2:2) 가능합니다" : ""),
    fourball: "",
    highlow: isTwo ? "하이-로우는 4명(2:2) 전용입니다" : (isThree ? "3명(2:1)은 베스트볼만 가능합니다" : (isFourUnbalanced ? "각 팀 2명씩(2:2) 배정해야 합니다" : ""))
  };
  ["mul", "add", "fourball", "highlow"].forEach(function (k) {
    var btn = document.getElementById("rsTeamType_" + k);
    if (!btn) return;
    btn.classList.toggle("is-unavailable", !!unavailMap[k]);
    btn.setAttribute("aria-disabled", unavailMap[k] ? "true" : "false");
    btn.title = titleMap[k] || "";
  });
  var fbBtn = document.getElementById("rsTeamType_fourball");
  if (fbBtn) {
    fbBtn.classList.toggle("is-recommended", isTeamDraft && (isThree || isFourUnbalanced) && rsTeamTypeDraft !== "fourball");
  }

  if (!descEl) return;
  var warnTxt = "";
  if (isDrawDraft) {
    descEl.textContent = TEAM_TYPE_DESCS.draw;
  } else if (isTeamDraft && isThree && rsTeamTypeDraft !== "fourball") {
    warnTxt = "3명(2:1) 팀전은 베스트볼만 가능합니다.\n'베스트볼'을 선택하세요.";
    descEl.textContent = warnTxt;
  } else if (isTeamDraft && isTwo && rsTeamTypeDraft === "highlow") {
    warnTxt = "하이-로우는 4명(2:2) 전용입니다.\n곱하기·더하기·베스트볼을 선택하세요.";
    descEl.textContent = warnTxt;
  } else if (isTeamDraft && isFourUnbalanced && rsTeamTypeDraft !== "fourball") {
    warnTxt = "3:1 팀전은 '베스트볼'만 가능합니다.\n2:2로 맞추거나 '베스트볼'을 선택하세요.";
    descEl.textContent = warnTxt;
  } else {
    descEl.textContent = TEAM_TYPE_DESCS[rsTeamTypeDraft] || TEAM_TYPE_DESCS.mul;
  }
  descEl.classList.toggle("is-warn", warnTxt !== "");
}

function updateSetupHdcpHolesPreview() {
  var skinsBox = document.getElementById("rsSkinsHdcpHolesBox");
  var teamBox = document.getElementById("rsTeamHdcpHolesBox");
  if (!skinsBox && !teamBox) return;

  var showSkins = (rsGameModeDraft === "skins" && !!rsSkinsHdcpDraft);
  var showTeam = ((rsGameModeDraft === "team" || rsGameModeDraft === "draw") && !!rsTeamHdcpDraft);
  if (!showSkins && !showTeam) {
    if (skinsBox) { skinsBox.style.display = "none"; skinsBox.innerHTML = ""; }
    if (teamBox) { teamBox.style.display = "none"; teamBox.innerHTML = ""; }
    return;
  }

  var isEditMode = (typeof landingScreenMode !== "undefined" && landingScreenMode === "edit");
  var players = [];
  for (var i = 0; i < 4; i++) {
    var existingP = (roundState && Array.isArray(roundState.players) && roundState.players[i]) ? roundState.players[i] : null;
    var nInp = document.getElementById("rsPlayerInput_" + i);
    var nm = nInp ? nInp.value.trim() : "";
    if (!nm) {
      if (isEditMode && existingP) {
        nm = (existingP.name && existingP.name.trim()) ? existingP.name.trim() : ("선수" + (i + 1));
      } else {
        continue;
      }
    }
    var hInp = document.getElementById("rsPlayerHdcp_" + i);
    var hv = hInp ? Math.max(0, Math.min(18, Math.round(Number(hInp.value) || 0))) : 0;
    players.push({ name: nm, hdcp: hv });
  }
  var maxH = 0;
  players.forEach(function (pl) {
    if (pl.hdcp > maxH) maxH = pl.hdcp;
  });

  if (players.length < 2 || maxH <= 0) {
    if (skinsBox) { skinsBox.style.display = "none"; skinsBox.innerHTML = ""; }
    if (teamBox) { teamBox.style.display = "none"; teamBox.innerHTML = ""; }
    return;
  }

  var hdcps = getOfficialHoleHdcps();
  var html = '<div class="rshh-title">⛳ 선수별 핸디(-1) 적용 홀</div>';
  players.forEach(function (pl) {
    var giveCnt = Math.min(18, pl.hdcp);
    if (giveCnt <= 0) {
      html += '<div class="rshh-row"><span class="rshh-name">• ' + escapeHtmlText(pl.name) + '</span><span class="rshh-base">기준 (0홀)</span></div>';
    } else if (giveCnt >= 18) {
      html += '<div class="rshh-row"><span class="rshh-name">• ' + escapeHtmlText(pl.name) + ' <b>(18홀)</b></span><span class="rshh-holes">전 홀 (1~18H)</span></div>';
    } else {
      var holes = [];
      for (var h = 1; h <= 18; h++) {
        if ((hdcps[h - 1] || h) <= giveCnt) holes.push(h);
      }
      html += '<div class="rshh-row"><span class="rshh-name">• ' + escapeHtmlText(pl.name) + ' <b>(' + giveCnt + '홀)</b></span><span class="rshh-holes">' + holes.join(", ") + 'H</span></div>';
    }
  });

  if (skinsBox) {
    if (showSkins) { skinsBox.innerHTML = html; skinsBox.style.display = "flex"; }
    else { skinsBox.style.display = "none"; skinsBox.innerHTML = ""; }
  }
  if (teamBox) {
    if (showTeam) { teamBox.innerHTML = html; teamBox.style.display = "flex"; }
    else { teamBox.style.display = "none"; teamBox.innerHTML = ""; }
  }
}

function syncSetupGameUi() {
  var noneBtn = document.getElementById("rsGameBtn_none");
  var drawBtn = document.getElementById("rsGameBtn_draw");
  var manualBtn = document.getElementById("rsGameBtn_manual");
  var skinsBtn = document.getElementById("rsGameBtn_skins");
  var teamBtn = document.getElementById("rsGameBtn_team");
  var noneOptsBox = document.getElementById("rsNoneOptsBox");
  var manualOptsBox = document.getElementById("rsManualOptsBox");
  var optsBox = document.getElementById("rsSkinsOptsBox");
  var teamOptsBox = document.getElementById("rsTeamOptsBox");
  var teamIntro = document.getElementById("rsTeamIntro");
  var teamTypeTitle = document.getElementById("rsTeamTypeTitle");
  var teamTypeGrid = document.getElementById("rsTeamTypeGrid");
  var carryBtn = document.getElementById("rsSkinsCarryBtn");
  var hdcpBtn = document.getElementById("rsSkinsHdcpBtn");
  var teamCarryBtn = document.getElementById("rsTeamCarryBtn");
  var teamHdcpBtn = document.getElementById("rsTeamHdcpBtn");
  var isDrawDraft = (rsGameModeDraft === "draw");
  var isTeamDraft = (rsGameModeDraft === "team");
  if (typeof document.querySelectorAll === "function") {
    var teamToggles = document.querySelectorAll(".rs-team-toggle");
    for (var ttIdx = 0; ttIdx < teamToggles.length; ttIdx++) {
      teamToggles[ttIdx].classList.toggle("is-unused", isDrawDraft);
    }
  }
  if (noneBtn) noneBtn.classList.toggle("active", rsGameModeDraft === "none");
  if (drawBtn) drawBtn.classList.toggle("active", isDrawDraft);
  if (manualBtn) manualBtn.classList.toggle("active", rsGameModeDraft === "manual");
  if (skinsBtn) skinsBtn.classList.toggle("active", rsGameModeDraft === "skins");
  if (teamBtn) teamBtn.classList.toggle("active", isTeamDraft);
  if (noneOptsBox) noneOptsBox.style.display = (rsGameModeDraft === "none") ? "block" : "none";
  if (manualOptsBox) manualOptsBox.style.display = (rsGameModeDraft === "manual") ? "block" : "none";
  if (optsBox) optsBox.style.display = (rsGameModeDraft === "skins") ? "block" : "none";
  if (teamOptsBox) {
    teamOptsBox.style.display = (isTeamDraft || isDrawDraft) ? "block" : "none";
    teamOptsBox.classList.toggle("is-draw", isDrawDraft);
  }
  if (teamIntro) {
    teamIntro.textContent = isDrawDraft
      ? "뽑기통으로 매 홀 팀을 정하고 개인별 점수가 자동 계산됩니다(수정가능)"
      : "스코어 입력 시 홀별 팀 승부가 자동 계산됩니다(수정가능)";
  }
  if (teamTypeTitle) teamTypeTitle.style.display = isTeamDraft ? "block" : "none";
  if (teamTypeGrid) teamTypeGrid.style.display = isTeamDraft ? "flex" : "none";
  ["mul", "add", "fourball", "highlow"].forEach(function (k) {
    var tBtn = document.getElementById("rsTeamType_" + k);
    if (tBtn) tBtn.classList.toggle("active", rsTeamTypeDraft === k);
  });
  syncSetupTeamRuleDescHint();
  var jokerRow = document.getElementById("rsTeamJokerRow");
  if (jokerRow) jokerRow.style.display = isDrawDraft ? "block" : "none";
  ["birdie", "par", "bogey", "double"].forEach(function (jp) {
    var jBtn = document.getElementById("rsJokerBtn_" + jp);
    if (jBtn) jBtn.classList.toggle("active", rsTeamJokerDraft === jp);
  });
  var dcAddBtn = document.getElementById("rsDrawCalc_add");
  var dcMulBtn = document.getElementById("rsDrawCalc_mul");
  if (dcAddBtn) dcAddBtn.classList.toggle("active", rsDrawCalcDraft !== "mul");
  if (dcMulBtn) dcMulBtn.classList.toggle("active", rsDrawCalcDraft === "mul");
  if (carryBtn) {
    carryBtn.classList.toggle("active", rsSkinsCarryDraft);
    carryBtn.textContent = rsSkinsCarryDraft ? "이월 ON" : "이월 OFF";
  }
  if (hdcpBtn) {
    hdcpBtn.classList.toggle("active", rsSkinsHdcpDraft);
    hdcpBtn.textContent = rsSkinsHdcpDraft ? "핸디 ON" : "핸디 OFF";
  }
  if (teamCarryBtn) {
    teamCarryBtn.classList.toggle("active", rsTeamCarryDraft);
    teamCarryBtn.textContent = rsTeamCarryDraft ? "이월 ON" : "이월 OFF";
  }
  if (teamHdcpBtn) {
    teamHdcpBtn.classList.toggle("active", rsTeamHdcpDraft);
    teamHdcpBtn.textContent = rsTeamHdcpDraft ? "핸디 ON" : "핸디 OFF";
  }
  updateSkinsTotalPreview();
}

function toggleSetupPlayerTeam(idx, team) {
  if (idx < 0 || idx > 3) return;
  rsTeamDrafts[idx] = (rsTeamDrafts[idx] === team) ? "" : team;
  syncSetupTeamButtons();
  syncSetupTeamRuleDescHint();
}

function hasAnyRoundInput(rs) {
  if (!rs || !Array.isArray(rs.players)) return false;
  for (var p = 0; p < rs.players.length; p++) {
    var pl = rs.players[p];
    if (!pl) continue;
    for (var h = 0; h < 18; h++) {
      if (Array.isArray(pl.scores) && normalizeScoreVal(pl.scores[h]) !== "") return true;
      if (Array.isArray(pl.bets) && normalizeBetVal(pl.bets[h]) !== "") return true;
    }
  }
  if (Array.isArray(rs.notes)) {
    for (var n = 0; n < 18; n++) {
      if (String(rs.notes[n] || "").trim() !== "") return true;
    }
  }
  if (Array.isArray(rs.holeBonuses)) {
    for (var b = 0; b < 18; b++) {
      var hb = rs.holeBonuses[b];
      if (hb && ((Number(hb.near) >= 0) || (Number(hb.long) >= 0))) return true;
    }
  }
  if (Array.isArray(rs.holeDraws)) {
    for (var d = 0; d < 18; d++) {
      if (Array.isArray(rs.holeDraws[d]) && rs.holeDraws[d].length > 0) return true;
    }
  }
  if (Array.isArray(rs.holeMultipliers)) {
    for (var m = 0; m < 18; m++) {
      if (Number(rs.holeMultipliers[m]) > 1) return true;
    }
  }
  if (rs.liveRoomId && rs.liveHostKey) return true;
  return false;
}

function populateSetupFormFromState() {
  if (!roundState) return;
  ensurePlayerArrays(roundState);
  var cfg = ensureGameConfig(roundState);
  var isFreshDefaults = (landingScreenMode === "start" && !hasAnyRoundInput(roundState) &&
    Array.isArray(roundState.players) && roundState.players.length === 4 &&
    roundState.players.every(function (p, idx) { return p && p.name === ("선수" + (idx + 1)); }));
  var hasAnySavedHdcp = Array.isArray(roundState.players) && roundState.players.some(function (p) {
    return p && Math.round(Number(p.hdcp) || 0) > 0;
  });
  for (var i = 0; i < 4; i++) {
    var inp = document.getElementById("rsPlayerInput_" + i);
    if (inp) {
      var nm = (roundState.players[i] && roundState.players[i].name) ? roundState.players[i].name : "";
      inp.value = isFreshDefaults ? "" : nm;
    }
    var hInp = document.getElementById("rsPlayerHdcp_" + i);
    if (hInp) {
      var hasPlayer = !!(roundState.players[i]);
      var hv = (hasPlayer && Number(roundState.players[i].hdcp)) ? Math.round(Number(roundState.players[i].hdcp)) : 0;
      hInp.value = hv > 0 ? String(hv) : ((hasPlayer && !isFreshDefaults && hasAnySavedHdcp) ? "0" : "");
    }
    rsTeamDrafts[i] = (roundState.players[i] && (roundState.players[i].team === "red" || roundState.players[i].team === "blue"))
      ? roundState.players[i].team
      : "";
  }
  var isSavedDraw = (cfg.mode === "team" && cfg.teamType === "draw");
  rsGameModeDraft = isSavedDraw ? "draw" : cfg.mode;
  rsTeamTypeDraft = (!isSavedDraw && TEAM_TYPE_DESCS[cfg.teamType] && cfg.teamType !== "draw") ? cfg.teamType : "mul";
  rsTeamJokerDraft = cfg.jokerPreset;
  rsDrawCalcDraft = cfg.drawCalc;
  rsSkinsCarryDraft = cfg.skinsCarryOver;
  rsSkinsHdcpDraft = cfg.skinsUseHdcp;
  rsTeamCarryDraft = cfg.teamCarryOver;
  rsTeamHdcpDraft = cfg.teamUseHdcp;
  var unitInp = document.getElementById("rsSkinsUnitInput");
  if (unitInp) unitInp.value = String(cfg.skinsUnit);
  var nearInp = document.getElementById("rsNearBonusInput");
  var longInp = document.getElementById("rsLongBonusInput");
  var nearCntInp = document.getElementById("rsNearCountInput");
  var longCntInp = document.getElementById("rsLongCountInput");
  if (nearInp) nearInp.value = String(cfg.nearBonus);
  if (longInp) longInp.value = String(cfg.longBonus);
  if (nearCntInp) nearCntInp.value = String(cfg.nearCount);
  if (longCntInp) longCntInp.value = String(cfg.longCount);
  syncSetupTeamButtons();
  syncSetupGameUi();
  updateSkinsTotalPreview();
}

function showLandingScreen(mode, focusPlayerIdx) {
  if (isLiveViewerMode || !roundState) return;
  landingScreenMode = (mode === "edit") ? "edit" : "start";
  populateSetupFormFromState();
  var startBtn = document.getElementById("landingStartBtn");
  if (startBtn) {
    startBtn.textContent = (landingScreenMode === "edit") ? "⛳ 경기 계속진행 ▶" : "⛳ 경기 시작 ▶";
  }
  var resetWrap = document.getElementById("landingResetWrap");
  if (resetWrap) resetWrap.style.display = (landingScreenMode === "edit") ? "block" : "none";
  var topBar = document.getElementById("topCompactBar");
  var content = document.getElementById("contentArea");
  var landing = document.getElementById("landingArea");
  if (topBar) topBar.style.display = "none";
  if (content) content.style.display = "none";
  if (landing) {
    landing.style.display = "flex";
    landing.scrollTop = 0;
  }
  updateTopCourseHeader();
  if (typeof focusPlayerIdx === "number" && focusPlayerIdx >= 0 && focusPlayerIdx < 4) {
    setTimeout(function () {
      var target = document.getElementById("rsPlayerInput_" + focusPlayerIdx);
      if (target) {
        target.focus();
        target.select();
      }
    }, 60);
  }
}

function showScorecardScreen() {
  var topBar = document.getElementById("topCompactBar");
  var content = document.getElementById("contentArea");
  var landing = document.getElementById("landingArea");
  if (landing) landing.style.display = "none";
  if (topBar) topBar.style.display = "flex";
  if (content) content.style.display = "flex";
  updateDrawTubeBtn();
}

function openRoundSetupModal(focusPlayerIdx) {
  showLandingScreen("edit", focusPlayerIdx);
}

function hasUnsavedSetupChanges() {
  if (!roundState || !Array.isArray(roundState.players)) return false;
  for (var i = 0; i < 4; i++) {
    var savedP = roundState.players[i] || null;
    var savedName = (savedP && typeof savedP.name === "string") ? savedP.name.trim() : "";
    var savedTeam = (savedP && (savedP.team === "red" || savedP.team === "blue")) ? savedP.team : "";
    var savedHdcp = (savedP && Number(savedP.hdcp)) ? Math.round(Number(savedP.hdcp)) : 0;
    var inp = document.getElementById("rsPlayerInput_" + i);
    var hInp = document.getElementById("rsPlayerHdcp_" + i);
    var curName = inp ? inp.value.trim() : "";
    var curHdcp = hInp ? Math.max(0, Math.min(18, Math.round(Number(hInp.value) || 0))) : 0;
    var curTeam = (rsTeamDrafts[i] === "red" || rsTeamDrafts[i] === "blue") ? rsTeamDrafts[i] : "";
    if (curName !== savedName || curTeam !== savedTeam || curHdcp !== savedHdcp) {
      return true;
    }
  }
  var cfg = ensureGameConfig(roundState);
  var nearInp = document.getElementById("rsNearBonusInput");
  var longInp = document.getElementById("rsLongBonusInput");
  var curNear = nearInp ? Math.max(0, Math.round((Number(nearInp.value) || 0) * 100) / 100) : cfg.nearBonus;
  var curLong = longInp ? Math.max(0, Math.round((Number(longInp.value) || 0) * 100) / 100) : cfg.longBonus;
  var curNearCnt = parseSetupBonusCount("rsNearCountInput");
  var curLongCnt = parseSetupBonusCount("rsLongCountInput");
  if (curNear !== cfg.nearBonus || curLong !== cfg.longBonus || curNearCnt !== cfg.nearCount || curLongCnt !== cfg.longCount) return true;
  var savedUiMode = (cfg.mode === "team" && cfg.teamType === "draw") ? "draw" : cfg.mode;
  if (rsGameModeDraft !== savedUiMode) return true;
  if (rsGameModeDraft === "team") {
    if (rsTeamTypeDraft !== cfg.teamType) return true;
    if (rsTeamCarryDraft !== cfg.teamCarryOver) return true;
    if (rsTeamHdcpDraft !== cfg.teamUseHdcp) return true;
  }
  if (rsGameModeDraft === "draw") {
    if (rsTeamJokerDraft !== cfg.jokerPreset) return true;
    if (rsDrawCalcDraft !== cfg.drawCalc) return true;
    if (rsTeamCarryDraft !== cfg.teamCarryOver) return true;
    if (rsTeamHdcpDraft !== cfg.teamUseHdcp) return true;
  }
  if (rsGameModeDraft === "skins") {
    var unitInp = document.getElementById("rsSkinsUnitInput");
    var u = unitInp ? Number(unitInp.value) : cfg.skinsUnit;
    if (isFinite(u) && u > 0 && Math.round(u * 100) / 100 !== cfg.skinsUnit) return true;
    if (rsSkinsCarryDraft !== cfg.skinsCarryOver) return true;
    if (rsSkinsHdcpDraft !== cfg.skinsUseHdcp) return true;
  }
  return false;
}

function closeRoundSetupModal(forceClose) {
  showScorecardScreen();
}

function applyPlayerNamesFromModal() {
  if (!roundState) return;
  var prevCfg = ensureGameConfig(roundState);
  var isEditMode = (landingScreenMode === "edit");
  var newPlayers = [];
  for (var i = 0; i < 4; i++) {
    var existingP = (Array.isArray(roundState.players) && roundState.players[i]) ? roundState.players[i] : null;
    var inp = document.getElementById("rsPlayerInput_" + i);
    var name = inp ? inp.value.trim() : "";
    if (!name) {
      if (isEditMode && existingP) {
        name = (existingP.name && existingP.name.trim()) ? existingP.name.trim() : ("선수" + (i + 1));
      } else {
        continue;
      }
    }
    var existingScores = (existingP && Array.isArray(existingP.scores))
      ? existingP.scores.slice()
      : new Array(18).fill("");
    var existingBets = (existingP && Array.isArray(existingP.bets))
      ? existingP.bets.slice()
      : new Array(18).fill("");
    var teamVal = (rsTeamDrafts[i] === "red" || rsTeamDrafts[i] === "blue") ? rsTeamDrafts[i] : "";
    var hInp = document.getElementById("rsPlayerHdcp_" + i);
    var hdcpVal = hInp ? Math.max(0, Math.min(18, Math.round(Number(hInp.value) || 0))) : 0;
    newPlayers.push({ name: name, team: teamVal, hdcp: hdcpVal, scores: existingScores, bets: existingBets });
  }
  if (newPlayers.length === 0) {
    alert("플레이어 이름을 1명 이상 입력해 주세요.");
    var firstInp = document.getElementById("rsPlayerInput_0");
    if (firstInp) firstInp.focus();
    return;
  }

  if (rsGameModeDraft === "skins" && newPlayers.length < 2) {
    alert("스킨스는 2명 이상일 때만 시작할 수 있습니다.\n1명 경기는 '직접입력'으로 시작해 주세요.");
    return;
  }
  if (rsGameModeDraft === "draw" && newPlayers.length !== 4) {
    alert("뽑기는 4명일 때만 시작할 수 있습니다.\n" + newPlayers.length + "명 경기는 '직접입력'으로 시작해 주세요.");
    return;
  }
  if (rsGameModeDraft === "team" && newPlayers.length < 2) {
    alert("팀전은 2명 이상일 때만 시작할 수 있습니다.\n1명 경기는 '직접입력'으로 시작해 주세요.");
    return;
  }

  var unitInp = document.getElementById("rsSkinsUnitInput");
  var unitRaw = unitInp ? String(unitInp.value || "").trim() : "";
  var unitVal = (unitRaw === "") ? NaN : Number(unitRaw);
  if (rsGameModeDraft === "skins" && (!isFinite(unitVal) || unitVal <= 0)) {
    alert("홀당 상금을 입력해 주세요.");
    openSkinsKeypadModal(0);
    return;
  }
  if (!isFinite(unitVal) || unitVal <= 0) {
    unitVal = (prevCfg && prevCfg.skinsUnit > 0) ? prevCfg.skinsUnit : 1;
  }
  unitVal = Math.round(unitVal * 100) / 100;

  var switchedToSkins = (prevCfg.mode !== "skins" && rsGameModeDraft === "skins");
  if (switchedToSkins) {
    var hasManualBets = newPlayers.some(function (p) {
      return p.bets.some(function (b) { return normalizeBetVal(b) !== ""; });
    });
    if (hasManualBets && !confirm("스킨스 자동 계산으로 전환하면 기존 직접 입력한 내기 점수가 스킨스 결과로 자동 계산됩니다. 전환할까요?")) {
      return;
    }
    roundState.betManualHoles = new Array(18).fill(false);
  }
  if (rsGameModeDraft === "team") {
    var hasRedTeam = newPlayers.some(function (p) { return p.team === "red"; });
    var hasBlueTeam = newPlayers.some(function (p) { return p.team === "blue"; });
    if (!hasRedTeam || !hasBlueTeam) {
      alert("팀을 선택하세요.\n\n위 플레이어 목록에서 A팀과 B팀에 각각 최소 1명씩 선택해 주세요.");
      var landingEl = document.getElementById("landingArea");
      if (landingEl) landingEl.scrollTo({ top: 0, behavior: "smooth" });
      return;
    }
    var unassignedPlayers = newPlayers.filter(function (p) { return p.team !== "red" && p.team !== "blue"; });
    if (unassignedPlayers.length > 0) {
      var unassignedNames = unassignedPlayers.map(function (p) { return p.name; }).join(", ");
      alert("팀이 지정되지 않은 선수(" + unassignedNames + ")가 있습니다.\n\n모든 선수의 A팀/B팀을 선택하거나, '직접입력'으로 시작해 주세요.");
      var landingEl2 = document.getElementById("landingArea");
      if (landingEl2) landingEl2.scrollTo({ top: 0, behavior: "smooth" });
      return;
    }
    var redCount = newPlayers.filter(function (p) { return p.team === "red"; }).length;
    var blueCount = newPlayers.filter(function (p) { return p.team === "blue"; }).length;
    if (rsTeamTypeDraft === "highlow" && (redCount < 2 || blueCount < 2)) {
      if (newPlayers.length === 2) {
        alert("하이-로우는 각 팀 2명씩(4명, 2:2)일 때만 진행할 수 있습니다.\n2명(1:1) 경기는 곱하기·더하기·베스트볼 중 선택해 주세요.");
      } else if (newPlayers.length === 3) {
        alert("3명(2:1) 팀전은 베스트볼 방식만 가능합니다.\n경기 방식에서 '베스트볼'을 선택해 주세요.");
      } else {
        alert("하이-로우는 각 팀 2명씩(2:2) 배정해야 합니다.\nA팀과 B팀에 각각 2명씩 선택해 주세요.");
      }
      return;
    }
    if ((rsTeamTypeDraft === "mul" || rsTeamTypeDraft === "add") && redCount !== blueCount) {
      if (newPlayers.length === 3) {
        alert("3명(2:1) 팀전은 베스트볼 방식만 가능합니다.\n경기 방식에서 '베스트볼'을 선택해 주세요.");
      } else {
        alert((TEAM_TYPE_LABELS[rsTeamTypeDraft] || "해당") + " 방식은 양 팀 인원이 같아야(2:2) 합니다.\n2:2로 배정하거나 '베스트볼' 방식을 선택해 주세요.");
      }
      return;
    }
  }
  var prevUiMode = (prevCfg.mode === "team" && prevCfg.teamType === "draw") ? "draw" : prevCfg.mode;
  var switchedToTeamOrDraw = (prevUiMode !== rsGameModeDraft && (rsGameModeDraft === "team" || rsGameModeDraft === "draw"));
  if (switchedToTeamOrDraw) {
    var targetModeLabel = (rsGameModeDraft === "draw") ? "뽑기" : "팀전";
    var hasManualTeamBets = newPlayers.some(function (p) {
      return p.bets.some(function (b) { return normalizeBetVal(b) !== ""; });
    });
    if (hasManualTeamBets && !confirm(targetModeLabel + " 자동 계산으로 전환하면 기존 내기 점수가 " + targetModeLabel + " 결과로 자동 계산됩니다. 전환할까요?")) {
      return;
    }
    roundState.betManualHoles = new Array(18).fill(false);
    if (rsGameModeDraft === "team") {
      roundState.holeMultipliers = createEmptyHoleMultipliers();
    }
  }

  var nearInp = document.getElementById("rsNearBonusInput");
  var longInp = document.getElementById("rsLongBonusInput");
  var nearVal = nearInp ? Number(nearInp.value) : 0;
  var longVal = longInp ? Number(longInp.value) : 0;
  if (!isFinite(nearVal) || nearVal < 0) nearVal = 0;
  if (!isFinite(longVal) || longVal < 0) longVal = 0;
  nearVal = Math.round(nearVal * 100) / 100;
  longVal = Math.round(longVal * 100) / 100;
  var nearCountVal = parseSetupBonusCount("rsNearCountInput");
  var longCountVal = parseSetupBonusCount("rsLongCountInput");

  if (rsGameModeDraft === "skins") {
    var existingHb = ensureHoleBonuses(roundState);
    var pCountForHb = newPlayers.length;
    var nearUsedHoles = [];
    var longUsedHoles = [];
    for (var hi = 0; hi < 18; hi++) {
      if (existingHb[hi] && existingHb[hi].near >= 0 && existingHb[hi].near < pCountForHb) nearUsedHoles.push(hi);
      if (existingHb[hi] && existingHb[hi].long >= 0 && existingHb[hi].long < pCountForHb) longUsedHoles.push(hi);
    }
    var nearTrimHoles = (nearUsedHoles.length > nearCountVal) ? nearUsedHoles.slice(nearCountVal) : [];
    var longTrimHoles = (longUsedHoles.length > longCountVal) ? longUsedHoles.slice(longCountVal) : [];
    if (nearTrimHoles.length > 0 || longTrimHoles.length > 0) {
      var trimMsgs = [];
      if (nearTrimHoles.length > 0) {
        trimMsgs.push("니어 초과: " + nearTrimHoles.map(function (hIdx) { return (hIdx + 1) + "H"; }).join(", "));
      }
      if (longTrimHoles.length > 0) {
        trimMsgs.push("롱기 초과: " + longTrimHoles.map(function (hIdx) { return (hIdx + 1) + "H"; }).join(", "));
      }
      if (!confirm("설정한 니어/롱기 갯수가 이미 선택된 홀 수보다 적습니다.\n초과된 홀의 선택을 해제하고 적용할까요?\n\n" + trimMsgs.join("\n"))) {
        return;
      }
      nearTrimHoles.forEach(function (hIdx) { existingHb[hIdx].near = -1; });
      longTrimHoles.forEach(function (hIdx) { existingHb[hIdx].long = -1; });
    }
  }

  roundState.players = newPlayers;
  ensureHoleBonuses(roundState);
  ensureHoleMultipliers(roundState);
  roundState.gameConfig = {
    mode: (rsGameModeDraft === "draw") ? "team" : rsGameModeDraft,
    skinsUnit: unitVal,
    skinsCarryOver: !!rsSkinsCarryDraft,
    skinsUseHdcp: !!rsSkinsHdcpDraft,
    nearBonus: nearVal,
    nearCount: nearCountVal,
    longBonus: longVal,
    longCount: longCountVal,
    teamType: (rsGameModeDraft === "draw") ? "draw" : ((TEAM_TYPE_DESCS[rsTeamTypeDraft] && rsTeamTypeDraft !== "draw") ? rsTeamTypeDraft : "mul"),
    jokerPreset: (JOKER_PRESETS[rsTeamJokerDraft] ? rsTeamJokerDraft : "bogey"),
    drawCalc: (rsDrawCalcDraft === "mul") ? "mul" : "add",
    teamCarryOver: !!rsTeamCarryDraft,
    teamUseHdcp: !!rsTeamHdcpDraft
  };
  var wasEditMode = (landingScreenMode === "edit");
  recordFrequentPlayers(newPlayers);
  recalcGameBetsIfAuto();
  saveActiveRoundToStorage();
  if (typeof closeDrawRemindModal === "function") closeDrawRemindModal();
  renderHole(currentHole, false);
  showScorecardScreen();
  showToast(wasEditMode ? "✅ 경기 설정이 적용되었습니다." : "⛳ 경기를 시작합니다!", 1800);
}

function startNewRound() {
  if (!roundState) return;
  var modal = document.getElementById("newRoundConfirmModal");
  if (modal) {
    modal.style.display = "flex";
  } else {
    confirmAndExecuteNewRound();
  }
}

function closeNewRoundConfirmModal() {
  var modal = document.getElementById("newRoundConfirmModal");
  if (modal) modal.style.display = "none";
}

function confirmAndExecuteNewRound() {
  if (!roundState) return;
  closeNewRoundConfirmModal();
  if (livePushTimer) {
    clearTimeout(livePushTimer);
    livePushTimer = null;
  }
  if (typeof closeBuddyPickerModal === "function") closeBuddyPickerModal();
  if (typeof closeMultPickerModal === "function") closeMultPickerModal();
  if (typeof closeDrawRemindModal === "function") closeDrawRemindModal();
  var curCourseKey = roundState.courseKey || DEFAULT_FALLBACK_COURSE_KEY;
  var curTeeKey = roundState.teeKey || "white";
  roundState = createDefaultRoundState(curCourseKey);
  roundState.teeKey = curTeeKey;
  currentHole = 1;
  saveActiveRoundToStorage();
  updateLiveShareButtonUi();
  renderHole(1, true);
  showLandingScreen("start");
  showToast("🔄 점수 및 설정이 기본값으로 초기화되었습니다.", 2000);
}

/* ============================================================================
 * Frequent Buddy Quick-Picker (localStorage auto-history)
 * ============================================================================ */
var bpState = {
  activeIdx: 0,
  list: [],
  lastGroup: []
};

function isAutoDefaultPlayerName(name) {
  return /^선수[1-4]$/.test(String(name || "").trim());
}

function loadFrequentPlayersData() {
  var data = { list: [], lastGroup: [] };
  try {
    var raw = localStorage.getItem(FREQUENT_PLAYERS_KEY);
    if (raw) {
      var parsed = JSON.parse(raw);
      if (parsed && Array.isArray(parsed.list)) {
        data.list = parsed.list.filter(function (it) {
          return it && typeof it.name === "string" && it.name.trim() !== "" && !isAutoDefaultPlayerName(it.name);
        }).map(function (it) {
          return {
            name: it.name.trim().slice(0, 16),
            count: Math.max(1, Math.round(Number(it.count) || 1)),
            lastUsed: Number(it.lastUsed) || 0
          };
        });
      }
      if (parsed && Array.isArray(parsed.lastGroup)) {
        data.lastGroup = parsed.lastGroup.filter(function (n) {
          return typeof n === "string" && n.trim() !== "" && !isAutoDefaultPlayerName(n);
        }).map(function (n) { return n.trim().slice(0, 16); }).slice(0, 4);
      }
    }
  } catch (e) { }
  if (data.list.length === 0 && roundState && Array.isArray(roundState.players)) {
    var seeded = [];
    roundState.players.forEach(function (p) {
      var nm = (p && typeof p.name === "string") ? p.name.trim() : "";
      if (nm && !isAutoDefaultPlayerName(nm) && seeded.indexOf(nm) === -1) {
        seeded.push(nm.slice(0, 16));
      }
    });
    if (seeded.length > 0) {
      var nowSeed = Date.now();
      data.list = seeded.map(function (nm) { return { name: nm, count: 1, lastUsed: nowSeed }; });
      if (seeded.length >= 2) data.lastGroup = seeded.slice(0, 4);
    }
  }
  data.list.sort(function (a, b) {
    if (b.count !== a.count) return b.count - a.count;
    return b.lastUsed - a.lastUsed;
  });
  return data;
}

function saveFrequentPlayersData(data) {
  try {
    var cleanList = (data && Array.isArray(data.list)) ? data.list.slice(0, 24) : [];
    var cleanGroup = (data && Array.isArray(data.lastGroup)) ? data.lastGroup.slice(0, 4) : [];
    localStorage.setItem(FREQUENT_PLAYERS_KEY, JSON.stringify({ list: cleanList, lastGroup: cleanGroup }));
  } catch (e) { }
}

function recordFrequentPlayers(players) {
  if (!Array.isArray(players) || players.length === 0) return;
  var names = [];
  players.forEach(function (p) {
    var nm = (p && typeof p.name === "string") ? p.name.trim().slice(0, 16) : "";
    if (nm && !isAutoDefaultPlayerName(nm) && names.indexOf(nm) === -1) {
      names.push(nm);
    }
  });
  if (names.length === 0) return;
  var data = loadFrequentPlayersData();
  var now = Date.now();
  var map = {};
  data.list.forEach(function (it) { map[it.name] = it; });
  names.forEach(function (nm) {
    if (map[nm]) {
      map[nm].count = (map[nm].count || 1) + 1;
      map[nm].lastUsed = now;
    } else {
      var added = { name: nm, count: 1, lastUsed: now };
      data.list.push(added);
      map[nm] = added;
    }
  });
  data.list.sort(function (a, b) {
    if (b.count !== a.count) return b.count - a.count;
    return b.lastUsed - a.lastUsed;
  });
  data.list = data.list.slice(0, 24);
  if (names.length >= 2) {
    data.lastGroup = names.slice(0, 4);
  }
  saveFrequentPlayersData(data);
}

function openBuddyPickerModal(startIdx) {
  if (isLiveViewerMode) return;
  bpState.activeIdx = (typeof startIdx === "number" && startIdx >= 0 && startIdx < 4) ? startIdx : 0;
  renderBuddyPickerModal();
  var modal = document.getElementById("buddyPickerModal");
  if (modal) modal.style.display = "flex";
}

function closeBuddyPickerModal() {
  var modal = document.getElementById("buddyPickerModal");
  if (modal) modal.style.display = "none";
}

function selectBuddySlot(idx) {
  if (idx < 0 || idx > 3) return;
  bpState.activeIdx = idx;
  renderBuddyPickerModal();
}

function clearBuddySlot(idx, ev) {
  if (ev && ev.stopPropagation) ev.stopPropagation();
  if (idx < 0 || idx > 3) return;
  var inp = document.getElementById("rsPlayerInput_" + idx);
  if (inp) inp.value = "";
  bpState.activeIdx = idx;
  updateSkinsTotalPreview();
  renderBuddyPickerModal();
}

function renderBuddyPickerModal() {
  var data = loadFrequentPlayersData();
  bpState.list = data.list;
  bpState.lastGroup = data.lastGroup;

  var currentNames = [];
  for (var i = 0; i < 4; i++) {
    var inp = document.getElementById("rsPlayerInput_" + i);
    currentNames.push(inp ? inp.value.trim() : "");
  }

  var slotsEl = document.getElementById("bpSlotsRow");
  if (slotsEl) {
    slotsEl.innerHTML = currentNames.map(function (nm, idx) {
      var actCls = (idx === bpState.activeIdx) ? " active" : "";
      var clearHtml = nm ? '<button type="button" class="bp-slot-clear" onclick="clearBuddySlot(' + idx + ', event)" aria-label="지우기">×</button>' : "";
      return '<div class="bp-slot-chip' + actCls + '" onclick="selectBuddySlot(' + idx + ')">' +
        clearHtml +
        '<span class="bp-slot-num">' + (idx + 1) + '번</span>' +
        '<span class="bp-slot-name' + (nm ? '' : ' empty') + '">' + (nm ? escapeHtmlText(nm) : '빈칸') + '</span>' +
        '</div>';
    }).join("");
  }

  var lastWrap = document.getElementById("bpLastGroupWrap");
  if (lastWrap) {
    if (bpState.lastGroup.length >= 2) {
      lastWrap.innerHTML = '<button type="button" class="bp-last-group-btn" onclick="applyLastBuddyGroup()">⚡ 직전 동반자 한번에 입력: ' +
        escapeHtmlText(bpState.lastGroup.join(" · ")) + '</button>';
      lastWrap.style.display = "block";
    } else {
      lastWrap.innerHTML = "";
      lastWrap.style.display = "none";
    }
  }

  var listEl = document.getElementById("bpBuddyList");
  if (listEl) {
    if (bpState.list.length === 0) {
      listEl.innerHTML = '<div class="bp-empty">아직 저장된 동반자가 없습니다.<br>이름을 입력하고 경기를 시작하면 다음부터 자동으로 여기에 표시됩니다.</div>';
    } else {
      listEl.innerHTML = bpState.list.map(function (it, idx) {
        var picked = (currentNames.indexOf(it.name) !== -1);
        return '<button type="button" class="bp-buddy-chip' + (picked ? ' is-picked' : '') + '" onclick="pickBuddyByIndex(' + idx + ')">' +
          '<span class="bp-buddy-name">' + escapeHtmlText(it.name) + '</span>' +
          '<span class="bp-buddy-cnt">' + it.count + '회</span>' +
          '<span class="bp-buddy-del" onclick="removeFrequentBuddyByIndex(' + idx + ', event)" title="목록에서 삭제">×</span>' +
          '</button>';
      }).join("");
    }
  }
}

function pickBuddyByIndex(bIdx) {
  var item = bpState.list[bIdx];
  if (!item || !item.name) return;
  var idx = bpState.activeIdx;
  if (idx < 0 || idx > 3) idx = 0;
  var inp = document.getElementById("rsPlayerInput_" + idx);
  if (inp) inp.value = item.name;
  updateSkinsTotalPreview();

  var nextEmpty = -1;
  for (var i = 0; i < 4; i++) {
    var cand = (idx + 1 + i) % 4;
    var cInp = document.getElementById("rsPlayerInput_" + cand);
    if (cInp && cInp.value.trim() === "") {
      nextEmpty = cand;
      break;
    }
  }
  if (nextEmpty >= 0) {
    bpState.activeIdx = nextEmpty;
    renderBuddyPickerModal();
  } else {
    closeBuddyPickerModal();
  }
}

function applyLastBuddyGroup() {
  if (!Array.isArray(bpState.lastGroup) || bpState.lastGroup.length === 0) return;
  for (var i = 0; i < 4; i++) {
    var inp = document.getElementById("rsPlayerInput_" + i);
    if (inp) inp.value = bpState.lastGroup[i] || "";
  }
  updateSkinsTotalPreview();
  closeBuddyPickerModal();
  showToast("⚡ 직전 동반자 " + bpState.lastGroup.length + "명을 입력했습니다.", 1600);
}

function removeFrequentBuddyByIndex(bIdx, ev) {
  if (ev && ev.stopPropagation) ev.stopPropagation();
  var item = bpState.list[bIdx];
  if (!item) return;
  var data = loadFrequentPlayersData();
  data.list = data.list.filter(function (it) { return it.name !== item.name; });
  data.lastGroup = data.lastGroup.filter(function (nm) { return nm !== item.name; });
  saveFrequentPlayersData(data);
  renderBuddyPickerModal();
}

function focusManualPlayerInputFromBuddy() {
  var idx = bpState.activeIdx;
  closeBuddyPickerModal();
  setTimeout(function () {
    var target = document.getElementById("rsPlayerInput_" + idx);
    if (target) {
      target.focus();
      target.select();
    }
  }, 50);
}

/* ============================================================================
 * 4-Player Dedicated Handicap Numeric Keypad
 * ============================================================================ */
var hkState = {
  activeIdx: 0,
  slots: [0, 1, 2, 3],
  drafts: ["", "", "", ""]
};

function getHdcpKeypadSlots(startIdx) {
  var isEdit = (typeof landingScreenMode !== "undefined" && landingScreenMode === "edit");
  var slots = [];
  for (var i = 0; i < 4; i++) {
    var inp = document.getElementById("rsPlayerInput_" + i);
    var nm = inp ? inp.value.trim() : "";
    var existingP = (isEdit && roundState && Array.isArray(roundState.players) && roundState.players[i]) ? roundState.players[i] : null;
    if (nm !== "" || existingP) slots.push(i);
  }
  if (slots.length === 0) return [0, 1, 2, 3];
  if (typeof startIdx === "number" && startIdx >= 0 && startIdx < 4 && slots.indexOf(startIdx) < 0) {
    slots.push(startIdx);
    slots.sort(function (a, b) { return a - b; });
  }
  return slots;
}

function openHdcpKeypadModal(startIdx) {
  if (isLiveViewerMode) return;
  var safeStart = (typeof startIdx === "number" && startIdx >= 0 && startIdx < 4) ? startIdx : 0;
  hkState.slots = getHdcpKeypadSlots(safeStart);
  hkState.activeIdx = (hkState.slots.indexOf(safeStart) >= 0) ? safeStart : hkState.slots[0];
  hkState.drafts = [0, 1, 2, 3].map(function (i) {
    var inp = document.getElementById("rsPlayerHdcp_" + i);
    var raw = inp ? String(inp.value || "").trim() : "";
    if (raw === "") return "";
    var n = Math.round(Number(raw));
    if (!isFinite(n) || n < 0) return "";
    return String(Math.min(18, n));
  });
  renderHdcpKeypadModal();
  var modal = document.getElementById("hdcpKeypadModal");
  if (modal) modal.style.display = "flex";
}

function closeHdcpKeypadModal() {
  var modal = document.getElementById("hdcpKeypadModal");
  if (modal) modal.style.display = "none";
}

function selectHdcpKeypadPlayer(idx) {
  if (hkState.slots.indexOf(idx) < 0) return;
  hkState.activeIdx = idx;
  renderHdcpKeypadModal();
}

function syncHdcpDraftToInput(idx) {
  var inp = document.getElementById("rsPlayerHdcp_" + idx);
  if (!inp) return;
  var d = String(hkState.drafts[idx] || "").trim();
  if (d === "") {
    inp.value = "";
  } else {
    var n = Math.round(Number(d));
    inp.value = (isFinite(n) && n >= 0) ? String(Math.min(18, n)) : "";
  }
  updateSetupHdcpHolesPreview();
}

function pressHdcpKey(key) {
  var idx = hkState.activeIdx;
  if (idx < 0 || idx > 3) return;
  if (key === "CLR") {
    hkState.drafts[idx] = "";
  } else {
    var cur = hkState.drafts[idx] || "";
    var nextStr = (cur === "0") ? String(key) : (cur + String(key));
    var n = parseInt(nextStr, 10);
    if (!isFinite(n) || n < 0) {
      hkState.drafts[idx] = "";
    } else if (n > 18) {
      hkState.drafts[idx] = "18";
      showToast("핸디는 최대 18까지 입력 가능합니다.", 1500);
    } else {
      hkState.drafts[idx] = String(n);
    }
  }
  syncHdcpDraftToInput(idx);
  renderHdcpKeypadModal();
}

function clearAllHdcpDrafts() {
  [0, 1, 2, 3].forEach(function (i) {
    hkState.drafts[i] = "";
    syncHdcpDraftToInput(i);
  });
  renderHdcpKeypadModal();
  showToast("🗑 모든 핸디 입력을 지웠습니다.", 1500);
}

function hdcpKeypadNextOrDone() {
  var slots = (Array.isArray(hkState.slots) && hkState.slots.length > 0) ? hkState.slots : [0, 1, 2, 3];
  var pos = slots.indexOf(hkState.activeIdx);
  if (pos >= 0 && pos < slots.length - 1) {
    hkState.activeIdx = slots[pos + 1];
    renderHdcpKeypadModal();
  } else {
    closeHdcpKeypadModal();
  }
}

function renderHdcpKeypadModal() {
  var rowEl = document.getElementById("hkPlayersRow");
  var slots = (Array.isArray(hkState.slots) && hkState.slots.length > 0) ? hkState.slots : [0, 1, 2, 3];
  var isEdit = (typeof landingScreenMode !== "undefined" && landingScreenMode === "edit");
  var names = {};
  var vals = {};
  for (var si = 0; si < slots.length; si++) {
    var i = slots[si];
    var nameInp = document.getElementById("rsPlayerInput_" + i);
    var typedName = nameInp ? nameInp.value.trim() : "";
    var existingP = (isEdit && roundState && Array.isArray(roundState.players) && roundState.players[i]) ? roundState.players[i] : null;
    names[i] = typedName || (existingP && existingP.name && existingP.name.trim()) || ("선수" + (i + 1));
    var d = hkState.drafts[i] || "";
    vals[i] = (d === "") ? 0 : Math.max(0, Math.min(18, parseInt(d, 10) || 0));
  }

  if (rowEl) {
    var html = "";
    for (var s = 0; s < slots.length; s++) {
      var p = slots[s];
      var dVal = hkState.drafts[p] || "";
      var displayVal = (dVal === "") ? "입력" : dVal;
      var valCls = (dVal === "") ? "bk-pc-val empty" : "bk-pc-val";
      var chipCls = "bk-player-chip" + (p === hkState.activeIdx ? " active" : "");
      html += '<button type="button" class="' + chipCls + '" onclick="selectHdcpKeypadPlayer(' + p + ')">' +
        '<span class="bk-pc-name">' + ((rsGameModeDraft !== "skins" && rsGameModeDraft !== "draw") ? getTeamDotHtml(rsTeamDrafts[p]) : "") + escapeHtmlText(names[p]) + '</span>' +
        '<span class="' + valCls + '">' + escapeHtmlText(displayVal) + '</span>' +
        '</button>';
    }
    rowEl.innerHTML = html;
  }

  var diffBar = document.getElementById("hkDiffBar");
  if (diffBar) {
    var maxH = 0;
    slots.forEach(function (gi) {
      if (vals[gi] > maxH) maxH = vals[gi];
    });
    if (slots.length >= 2 && maxH > 0) {
      var parts = slots.map(function (gi) {
        return escapeHtmlText(names[gi]) + " " + vals[gi] + "홀";
      });
      diffBar.innerHTML = "적용 핸디: " + parts.join(" / ");
      diffBar.style.display = "block";
    } else {
      diffBar.style.display = "none";
      diffBar.innerHTML = "";
    }
  }

  var nextBtn = document.getElementById("hkNextBtn");
  if (nextBtn) {
    var curPos = slots.indexOf(hkState.activeIdx);
    var isLast = (curPos < 0 || curPos >= slots.length - 1);
    nextBtn.textContent = isLast ? "완료 ✓" : "다음 사람 ▶";
    nextBtn.className = "bk-btn-next" + (isLast ? " is-done" : "");
  }
}

/* ============================================================================
 * 5-Field Dedicated Skins Prize & Count Keypad
 * ============================================================================ */
var SK_FIELDS = [
  { id: "rsSkinsUnitInput", label: "홀당 상금", unit: "불", isCount: false, spanFull: true, fallback: "1" },
  { id: "rsNearBonusInput", label: "🎯 니어 상금", unit: "불", isCount: false, spanFull: false, fallback: "1" },
  { id: "rsNearCountInput", label: "🎯 니어 갯수", unit: "개", isCount: true, spanFull: false, fallback: "1" },
  { id: "rsLongBonusInput", label: "🚀 롱기 상금", unit: "불", isCount: false, spanFull: false, fallback: "1" },
  { id: "rsLongCountInput", label: "🚀 롱기 갯수", unit: "개", isCount: true, spanFull: false, fallback: "1" }
];

var skState = {
  activeIdx: 0,
  drafts: ["1", "1", "1", "1", "1"],
  fresh: true
};

function openSkinsKeypadModal(startIdx) {
  if (isLiveViewerMode) return;
  skState.activeIdx = (typeof startIdx === "number" && startIdx >= 0 && startIdx < SK_FIELDS.length) ? startIdx : 0;
  skState.drafts = SK_FIELDS.map(function (f) {
    var inp = document.getElementById(f.id);
    var raw = inp ? String(inp.value || "").trim() : "";
    if (raw === "") return f.fallback;
    var n = Number(raw);
    if (!isFinite(n) || n < 0) return f.fallback;
    if (f.isCount) return String(Math.max(0, Math.min(18, Math.round(n))));
    return String(Math.min(10000, Math.round(n * 100) / 100));
  });
  skState.fresh = true;
  renderSkinsKeypadModal();
  var modal = document.getElementById("skinsKeypadModal");
  if (modal) modal.style.display = "flex";
}

function closeSkinsKeypadModal() {
  var modal = document.getElementById("skinsKeypadModal");
  if (modal) modal.style.display = "none";
}

function selectSkinsKeypadField(idx) {
  if (idx < 0 || idx >= SK_FIELDS.length) return;
  skState.activeIdx = idx;
  skState.fresh = true;
  renderSkinsKeypadModal();
}

function syncSkinsDraftToInput(idx) {
  var f = SK_FIELDS[idx];
  if (!f) return;
  var inp = document.getElementById(f.id);
  if (!inp) return;
  var d = skState.drafts[idx] || "";
  if (d === "" || d === ".") {
    inp.value = "0";
  } else {
    var n = Number(d);
    if (!isFinite(n) || n < 0) n = 0;
    if (f.isCount) {
      inp.value = String(Math.max(0, Math.min(18, Math.round(n))));
    } else {
      inp.value = String(Math.min(10000, Math.round(n * 100) / 100));
    }
  }
  updateSkinsTotalPreview();
}

function pressSkinsKey(key) {
  var idx = skState.activeIdx;
  var f = SK_FIELDS[idx];
  if (!f) return;

  if (key === "CLR") {
    skState.drafts[idx] = "";
    skState.fresh = false;
  } else if (key === ".") {
    if (f.isCount) return;
    if (skState.fresh) {
      skState.drafts[idx] = "0.";
      skState.fresh = false;
    } else {
      var curDot = skState.drafts[idx] || "";
      if (curDot.indexOf(".") === -1) {
        skState.drafts[idx] = (curDot === "") ? "0." : (curDot + ".");
      }
    }
  } else {
    var cur = skState.fresh ? "" : (skState.drafts[idx] || "");
    skState.fresh = false;
    if (f.isCount) {
      var nextCntStr = (cur === "0") ? String(key) : (cur + String(key));
      var cnt = parseInt(nextCntStr, 10);
      if (!isFinite(cnt) || cnt < 0) {
        skState.drafts[idx] = "";
      } else if (cnt > 18) {
        skState.drafts[idx] = "18";
        showToast("갯수는 최대 18개까지 입력 가능합니다.", 1500);
      } else {
        skState.drafts[idx] = String(cnt);
      }
    } else {
      var nextStr = (cur === "0") ? String(key) : (cur + String(key));
      var dotIdx = nextStr.indexOf(".");
      if (dotIdx !== -1 && nextStr.length - dotIdx - 1 > 2) return;
      var num = Number(nextStr);
      if (!isFinite(num) || num < 0) return;
      if (num > 10000) {
        skState.drafts[idx] = "10000";
        showToast("최대 10,000불까지 입력 가능합니다.", 1500);
      } else {
        skState.drafts[idx] = nextStr;
      }
    }
  }

  syncSkinsDraftToInput(idx);
  renderSkinsKeypadModal();
}

function skinsKeypadNextOrDone() {
  if (skState.activeIdx < SK_FIELDS.length - 1) {
    skState.activeIdx++;
    skState.fresh = true;
    renderSkinsKeypadModal();
  } else {
    closeSkinsKeypadModal();
  }
}

function renderSkinsKeypadModal() {
  var rowEl = document.getElementById("skFieldsRow");
  if (rowEl) {
    var html = "";
    SK_FIELDS.forEach(function (f, i) {
      var d = skState.drafts[i];
      var isEmpty = (d === "" || d === undefined || d === null);
      var displayVal = isEmpty ? "입력" : (d + f.unit);
      var valCls = isEmpty ? "bk-pc-val empty" : "bk-pc-val";
      var chipCls = "bk-player-chip" + (f.spanFull ? " sk-chip-full" : "") + (i === skState.activeIdx ? " active" : "");
      html += '<button type="button" class="' + chipCls + '" onclick="selectSkinsKeypadField(' + i + ')">' +
        '<span class="bk-pc-name">' + f.label + '</span>' +
        '<span class="' + valCls + '">' + escapeHtmlText(displayVal) + '</span>' +
        '</button>';
    });
    rowEl.innerHTML = html;
  }

  var curField = SK_FIELDS[skState.activeIdx] || SK_FIELDS[0];
  var dotKey = document.getElementById("skDotKey");
  if (dotKey) {
    dotKey.classList.toggle("is-disabled", !!curField.isCount);
  }

  var unitVal = Math.max(0, Number(skState.drafts[0]) || 0);
  var nearAmt = Math.max(0, Number(skState.drafts[1]) || 0);
  var nearCnt = Math.max(0, Math.min(18, Math.round(Number(skState.drafts[2]) || 0)));
  var longAmt = Math.max(0, Number(skState.drafts[3]) || 0);
  var longCnt = Math.max(0, Math.min(18, Math.round(Number(skState.drafts[4]) || 0)));
  var activePlayers = 0;
  for (var pi = 0; pi < 4; pi++) {
    var pInp = document.getElementById("rsPlayerInput_" + pi);
    if (pInp && pInp.value.trim() !== "") activePlayers++;
  }
  var N = activePlayers > 0 ? activePlayers : 4;
  var holesPot = Math.round(18 * unitVal * 100) / 100;
  var nearPot = Math.round(nearAmt * nearCnt * 100) / 100;
  var longPot = Math.round(longAmt * longCnt * 100) / 100;
  var totalPot = Math.round((holesPot + nearPot + longPot) * 100) / 100;
  var perPlayer = Math.round((totalPot / N) * 100) / 100;

  var badgeEl = document.getElementById("skTotalBadge");
  if (badgeEl) badgeEl.textContent = "총 " + formatPotNum(totalPot) + "불";

  var formulaEl = document.getElementById("skFormulaBar");
  if (formulaEl) {
    formulaEl.textContent =
      "18홀(" + formatPotNum(holesPot) + "불) + 니어(" + formatPotNum(nearAmt) + "불×" + nearCnt + ") + 롱기(" + formatPotNum(longAmt) + "불×" + longCnt + ") · 1인 " + formatPotNum(perPlayer) + "불 (" + N + "명)";
  }

  var nextBtn = document.getElementById("skNextBtn");
  if (nextBtn) {
    var isLast = (skState.activeIdx >= SK_FIELDS.length - 1);
    nextBtn.textContent = isLast ? "완료 ✓" : "다음 ▶";
    nextBtn.className = "bk-btn-next" + (isLast ? " is-done" : "");
  }
}

/* ============================================================================
 * 4-Player Continuous Bet / Side-Game Numeric Keypad
 * ============================================================================ */
var bkState = {
  hole: 1,
  activeIdx: 0,
  drafts: [],
  teamMode: false,
  teamDrafts: ["", ""],
  bonusOnly: false
};

function ensureNotesArray(state) {
  if (!state) return new Array(18).fill("");
  if (!Array.isArray(state.notes) || state.notes.length !== 18) {
    state.notes = new Array(18).fill("");
  }
  return state.notes;
}

function getFilledHoleMemos() {
  var list = [];
  if (!roundState) return list;
  var bonuses = ensureHoleBonuses(roundState);
  var memoCfg = ensureGameConfig(roundState);
  var isSkinsMemo = (memoCfg.mode === "skins");
  var showNearMemo = isSkinsMemo ? (memoCfg.nearBonus > 0 && memoCfg.nearCount > 0) : true;
  var showLongMemo = isSkinsMemo ? (memoCfg.longBonus > 0 && memoCfg.longCount > 0) : true;
  var players = Array.isArray(roundState.players) ? roundState.players : [];
  for (var h = 1; h <= 18; h++) {
    var parts = [];
    var hb = bonuses[h - 1];
    if (showNearMemo && hb && hb.near >= 0 && players[hb.near]) {
      parts.push("🎯니어:" + players[hb.near].name);
    }
    if (showLongMemo && hb && hb.long >= 0 && players[hb.long]) {
      parts.push("🚀롱기:" + players[hb.long].name);
    }
    var txt = (Array.isArray(roundState.notes) ? String(roundState.notes[h - 1] || "") : "").trim();
    if (txt !== "") parts.push(txt);
    if (parts.length > 0) list.push({ hole: h, text: parts.join(" · ") });
  }
  return list;
}

function onResultPopupMemoInput(val) {
  if (!roundState) return;
  ensureNotesArray(roundState);
  roundState.notes[brState.hole - 1] = String(val || "").slice(0, 80);
  saveActiveRoundToStorage();
  if (brState.hole === currentHole) {
    updateHoleBetBtn(currentHole);
  }
  renderMiniBetMemoBar();
}

function toggleHoleBonusWinner(kind, pIdx, holeNumOpt) {
  if (!roundState || isLiveViewerMode || !Array.isArray(roundState.players)) return;
  var N = roundState.players.length;
  if (N < 1 || pIdx < 0 || pIdx >= N) return;
  var cfg = ensureGameConfig(roundState);
  var isSkins = (cfg.mode === "skins");
  var label = (kind === "long") ? "🚀 롱기" : "🎯 니어";
  var amt = (kind === "long") ? cfg.longBonus : cfg.nearBonus;
  var maxCount = (kind === "long") ? cfg.longCount : cfg.nearCount;
  if (isSkins && (amt <= 0 || maxCount <= 0)) return;

  var targetHole = (typeof holeNumOpt === "number" && holeNumOpt >= 1 && holeNumOpt <= 18) ? holeNumOpt : bkState.hole;
  var h0 = targetHole - 1;
  var allBonuses = ensureHoleBonuses(roundState);
  var hb = allBonuses[h0];
  var prevWinner = hb[kind];
  var nextWinner = (prevWinner === pIdx) ? -1 : pIdx;
  if (isSkins && nextWinner >= 0 && prevWinner < 0) {
    var usedCount = 0;
    for (var bh = 0; bh < 18; bh++) {
      if (allBonuses[bh] && allBonuses[bh][kind] >= 0 && allBonuses[bh][kind] < N) usedCount++;
    }
    if (usedCount >= maxCount) {
      var usedList = [];
      for (var bh2 = 0; bh2 < 18; bh2++) {
        if (allBonuses[bh2] && allBonuses[bh2][kind] >= 0 && allBonuses[bh2][kind] < N) {
          var uName = roundState.players[allBonuses[bh2][kind]] ? roundState.players[allBonuses[bh2][kind]].name : "";
          usedList.push((bh2 + 1) + "H" + (uName ? (":" + uName) : ""));
        }
      }
      showToast("⚠️ " + label + " " + maxCount + "개를 모두 사용했습니다 (" + usedList.join(", ") + ").\n해당 홀에서 해제하거나 ⚙️ 경기수정에서 갯수를 늘려주세요.", 3400);
      return;
    }
  }
  hb[kind] = nextWinner;

  var bkModal = document.getElementById("betKeypadModal");
  var isBkOpenForHole = !!(bkModal && bkModal.style.display === "flex" && bkState.hole === targetHole);
  var skinsRes = null;
  if (isSkins) {
    var isAutoSkinsHole = !ensureBetManualHoles(roundState)[h0];
    if (isAutoSkinsHole) {
      skinsRes = recalcSkinsBets(roundState);
      if (isBkOpenForHole) {
        bkState.drafts = roundState.players.map(function (p) {
          var v = normalizeBetVal(p.bets[h0]);
          return v === "" ? "" : String(v);
        });
      }
    } else {
      if (prevWinner >= 0 && prevWinner < N) {
        var prevCur = normalizeBetVal(roundState.players[prevWinner].bets[h0]);
        if (prevCur !== "") {
          var prevNum = Math.round((prevCur - amt) * 100) / 100;
          if (prevNum < 0) prevNum = 0;
          if (Object.is(prevNum, -0)) prevNum = 0;
          roundState.players[prevWinner].bets[h0] = prevNum;
          if (isBkOpenForHole) bkState.drafts[prevWinner] = String(prevNum);
        }
      }
      if (nextWinner >= 0 && nextWinner < N) {
        var nextCur = normalizeBetVal(roundState.players[nextWinner].bets[h0]);
        var nextNum = Math.round((((nextCur === "") ? 0 : nextCur) + amt) * 100) / 100;
        if (Object.is(nextNum, -0)) nextNum = 0;
        roundState.players[nextWinner].bets[h0] = nextNum;
        if (isBkOpenForHole) bkState.drafts[nextWinner] = String(nextNum);
      }
      skinsRes = recalcSkinsBets(roundState);
    }
  }

  saveActiveRoundToStorage();
  renderHole(currentHole, false);
  if (isBkOpenForHole) renderBetKeypadModal();
  var brModal = document.getElementById("betResultPopup");
  if (brModal && brModal.style.display === "flex" && brState.hole === targetHole) {
    if (isSkins) {
      if (skinsRes && skinsRes[h0] && isFinalizedAutoResult(skinsRes[h0])) {
        openBetResultPopup(targetHole, skinsRes[h0]);
      }
    } else if (brState.lastRes && isFinalizedAutoResult(brState.lastRes)) {
      openBetResultPopup(targetHole, brState.lastRes);
    }
  }
  if (nextWinner >= 0 && roundState.players[nextWinner]) {
    showToast(label + " 우승: " + roundState.players[nextWinner].name + (isSkins ? (" (" + formatSignedBet(amt) + ")") : ""), 1800);
  } else {
    showToast(label + " 우승 선택을 취소했습니다.", 1400);
  }
}

function onBetHoleMemoInput(val) {
  if (!roundState) return;
  ensureNotesArray(roundState);
  roundState.notes[bkState.hole - 1] = String(val || "").slice(0, 80);
  saveActiveRoundToStorage();
  if (bkState.hole === currentHole) {
    updateHoleBetBtn(currentHole);
  }
  renderMiniBetMemoBar();
}

function openBetKeypadModal(startIdx) {
  if (isLiveViewerMode) return;
  if (!roundState || !Array.isArray(roundState.players) || roundState.players.length === 0) return;
  ensurePlayerArrays(roundState);
  ensureNotesArray(roundState);
  bkState.hole = currentHole;
  bkState.bonusOnly = (ensureGameConfig(roundState).mode === "none");
  var tGroupsOpen = getHoleTeamGroups(roundState, currentHole - 1);
  if (tGroupsOpen) {
    bkState.teamMode = true;
    bkState.teamDrafts = tGroupsOpen.map(function (tg) {
      return tg.holeVal === "" ? "" : String(tg.holeVal);
    });
    bkState.activeIdx = (typeof startIdx === "number" && tGroupsOpen[1].memberIndices.indexOf(startIdx) >= 0) ? 1 : 0;
  } else {
    bkState.teamMode = false;
    bkState.teamDrafts = ["", ""];
    bkState.activeIdx = (typeof startIdx === "number" && startIdx >= 0 && startIdx < roundState.players.length) ? startIdx : 0;
  }
  bkState.drafts = roundState.players.map(function (p) {
    var v = normalizeBetVal(p.bets[currentHole - 1]);
    return v === "" ? "" : String(v);
  });
  var memoInput = document.getElementById("bkHoleMemoInput");
  if (memoInput) memoInput.value = roundState.notes[bkState.hole - 1] || "";
  renderBetKeypadModal();
  var modal = document.getElementById("betKeypadModal");
  if (modal) modal.style.display = "flex";
}

function openBonusPickerModal() {
  if (isLiveViewerMode) return;
  if (!roundState || !Array.isArray(roundState.players) || roundState.players.length === 0) return;
  ensurePlayerArrays(roundState);
  ensureNotesArray(roundState);
  bkState.hole = currentHole;
  bkState.bonusOnly = true;
  var memoInput = document.getElementById("bkHoleMemoInput");
  if (memoInput) memoInput.value = roundState.notes[bkState.hole - 1] || "";
  renderBetKeypadModal();
  var modal = document.getElementById("betKeypadModal");
  if (modal) modal.style.display = "flex";
}

function closeBetKeypadModal() {
  var modal = document.getElementById("betKeypadModal");
  if (modal) modal.style.display = "none";
}

function commitBetDraftToState(idx) {
  if (!roundState) return;
  var cm = ensureGameConfig(roundState).mode;
  if (bkState.teamMode) {
    var tGroupsC = getHoleTeamGroups(roundState, bkState.hole - 1);
    if (!tGroupsC || !tGroupsC[idx]) return;
    if (cm === "skins" || cm === "team") {
      ensureBetManualHoles(roundState)[bkState.hole - 1] = true;
    }
    var rawT = bkState.teamDrafts[idx];
    var normT = normalizeBetVal(rawT);
    tGroupsC[idx].memberIndices.forEach(function (mIdx) {
      if (roundState.players[mIdx]) {
        roundState.players[mIdx].bets[bkState.hole - 1] = normT;
        bkState.drafts[mIdx] = (normT === "") ? "" : String(normT);
      }
    });
    recalcGameBetsIfAuto();
    saveActiveRoundToStorage();
    renderHole(currentHole, false);
    return;
  }
  if (!roundState.players[idx]) return;
  if (cm === "skins" || cm === "team") {
    ensureBetManualHoles(roundState)[bkState.hole - 1] = true;
  }
  var raw = bkState.drafts[idx];
  var norm = normalizeBetVal(raw);
  roundState.players[idx].bets[bkState.hole - 1] = norm;
  recalcGameBetsIfAuto();
  saveActiveRoundToStorage();
  renderHole(currentHole, false);
}

function selectBetKeypadPlayer(idx) {
  if (!roundState) return;
  var maxLen = bkState.teamMode ? 2 : roundState.players.length;
  if (idx < 0 || idx >= maxLen) return;
  bkState.activeIdx = idx;
  renderBetKeypadModal();
}

function pressBetKey(key) {
  var idx = bkState.activeIdx;
  if (!roundState) return;
  if (!bkState.teamMode && !roundState.players[idx]) return;
  if (bkState.teamMode && idx !== 0 && idx !== 1) return;
  var cur = bkState.teamMode ? (bkState.teamDrafts[idx] || "") : (bkState.drafts[idx] || "");

  if (key === "CLR") {
    cur = "";
  } else if (key === "BS") {
    cur = cur.slice(0, -1);
    if (cur === "-") cur = "";
  } else if (key === "SIGN") {
    if (cur === "" || cur === "0") {
      cur = "-";
    } else if (cur === "-") {
      cur = "";
    } else if (cur.charAt(0) === "-") {
      cur = cur.slice(1);
    } else {
      cur = "-" + cur;
    }
  } else if (key === ".") {
    if (cur.indexOf(".") === -1) {
      if (cur === "" || cur === "-") cur = cur + "0.";
      else cur = cur + ".";
    }
  } else {
    var rawDigits = cur.replace(/[^0-9]/g, "");
    if (rawDigits.length < 7) {
      if (cur === "0") cur = key;
      else if (cur === "-0") cur = "-" + key;
      else cur = cur + key;
    }
  }

  if (bkState.teamMode) bkState.teamDrafts[idx] = cur;
  else bkState.drafts[idx] = cur;
  commitBetDraftToState(idx);
  renderBetKeypadModal();
}

function clearAllBetPlayers() {
  if (!roundState || !Array.isArray(roundState.players)) return;
  var clm = ensureGameConfig(roundState).mode;
  if (clm === "skins" || clm === "team") {
    ensureBetManualHoles(roundState)[bkState.hole - 1] = true;
  }
  bkState.teamDrafts = ["", ""];
  for (var i = 0; i < roundState.players.length; i++) {
    bkState.drafts[i] = "";
    roundState.players[i].bets[bkState.hole - 1] = "";
  }
  var hbClear = ensureHoleBonuses(roundState);
  if (hbClear[bkState.hole - 1]) {
    hbClear[bkState.hole - 1].near = -1;
    hbClear[bkState.hole - 1].long = -1;
  }
  recalcGameBetsIfAuto();
  saveActiveRoundToStorage();
  renderHole(currentHole, false);
  renderBetKeypadModal();
  showToast("🗑 " + bkState.hole + "H " + getBetModeDisplayInfo(roundState).name + " 입력을 모두 지웠습니다.", 1500);
}

function resetHoleBetToAuto() {
  if (!roundState || !Array.isArray(roundState.players)) return;
  var cfg = ensureGameConfig(roundState);
  if (cfg.mode !== "skins" && cfg.mode !== "team") return;
  ensureBetManualHoles(roundState)[bkState.hole - 1] = false;
  recalcGameBetsIfAuto();
  bkState.drafts = roundState.players.map(function (p) {
    var v = normalizeBetVal(p.bets[bkState.hole - 1]);
    return v === "" ? "" : String(v);
  });
  var tGroupsR = getHoleTeamGroups(roundState, bkState.hole - 1);
  if (tGroupsR) {
    bkState.teamDrafts = tGroupsR.map(function (tg) {
      return tg.holeVal === "" ? "" : String(tg.holeVal);
    });
  }
  saveActiveRoundToStorage();
  renderHole(currentHole, false);
  renderBetKeypadModal();
  showToast("🔄 " + bkState.hole + "H 자동 계산으로 복원했습니다.", 1500);
}

function betKeypadNextOrDone() {
  if (!roundState) {
    closeBetKeypadModal();
    return;
  }
  var maxLen = bkState.teamMode ? 2 : roundState.players.length;
  if (bkState.activeIdx < maxLen - 1) {
    bkState.activeIdx++;
    renderBetKeypadModal();
  } else {
    closeBetKeypadModal();
  }
}

function nextHoleFromBetKeypad() {
  closeBetKeypadModal();
  saveAndNextHole();
}

function renderBetKeypadModal() {
  if (!roundState) return;
  var cfg = ensureGameConfig(roundState);
  var isAutoSkins = (cfg.mode === "skins");
  var isAutoMode = (cfg.mode === "skins" || cfg.mode === "team");
  var manualHoles = ensureBetManualHoles(roundState);
  var isHoleManual = isAutoMode && !!manualHoles[bkState.hole - 1];
  var autoResults = isAutoMode ? recalcGameBetsIfAuto() : null;
  if (isAutoMode && !isHoleManual) {
    bkState.drafts = roundState.players.map(function (p) {
      var v = normalizeBetVal(p.bets[bkState.hole - 1]);
      return v === "" ? "" : String(v);
    });
  }

  var isBonusOnly = !!bkState.bonusOnly || (cfg.mode === "none");
  var bkPars = (typeof getOfficialPars === "function") ? getOfficialPars() : [];
  var bkHPar = Number(bkPars[bkState.hole - 1]) || 4;
  var titleEl = document.getElementById("bkModalTitle");
  var memoLblEl = document.getElementById("bkHoleMemoLbl");
  var reasonEl = document.getElementById("bkReasonBox");
  var quickRowEl = document.getElementById("bkQuickRow");
  var keypadGridEl = document.getElementById("bkKeypadGrid");
  var nextBtn = document.getElementById("bkNextBtn");
  var nextHoleBtn = document.getElementById("bkNextHoleBtn");
  var closeBtn = document.getElementById("bkCloseBtn");
  var sumEl = document.getElementById("bkHoleSumBadge");
  var rowEl = document.getElementById("bkPlayersRow");
  var bkBonusEl = document.getElementById("bkBonusBar");

  if (memoLblEl) memoLblEl.textContent = "📝 " + bkState.hole + "H 메모";

  if (isBonusOnly) {
    renderBonusBarInto(bkBonusEl, bkState.hole);
    if (titleEl) titleEl.textContent = bkState.hole + "H (Par " + bkHPar + ") 니어 · 롱기";
    if (reasonEl) {
      reasonEl.style.display = "none";
      reasonEl.textContent = "";
    }
    if (sumEl) sumEl.style.display = "none";
    if (rowEl) rowEl.style.display = "none";
    if (quickRowEl) quickRowEl.style.display = "none";
    if (keypadGridEl) keypadGridEl.style.display = "none";
    if (nextBtn) nextBtn.style.display = "none";
    if (nextHoleBtn) nextHoleBtn.style.display = "none";
    if (closeBtn) {
      closeBtn.textContent = "확인";
      closeBtn.classList.add("is-confirm-only");
    }
    return;
  }

  if (bkBonusEl) {
    bkBonusEl.style.display = "none";
    bkBonusEl.innerHTML = "";
  }

  var tGroups = (!isBonusOnly && cfg.mode === "team") ? getHoleTeamGroups(roundState, bkState.hole - 1) : null;
  bkState.teamMode = !!tGroups;
  if (bkState.teamMode) {
    if (bkState.activeIdx !== 0 && bkState.activeIdx !== 1) bkState.activeIdx = 0;
    if (!isHoleManual) {
      bkState.teamDrafts = tGroups.map(function (tg) {
        return tg.holeVal === "" ? "" : String(tg.holeVal);
      });
    }
  }

  var scoreSummary = buildScoreSummaryResult(bkState.hole);

  var bmBk = getBetModeDisplayInfo(roundState);
  if (titleEl) {
    titleEl.innerHTML = bmBk.iconHtml + " " + bkState.hole + "H (Par " + bkHPar + ") " + bmBk.name + " 입력";
  }
  if (sumEl) sumEl.style.display = "";
  if (rowEl) rowEl.style.display = "";
  if (closeBtn) {
    closeBtn.textContent = "닫기";
    closeBtn.classList.remove("is-confirm-only");
  }

  if (reasonEl) {
    if (isAutoMode) {
      if (isHoleManual) {
        reasonEl.innerHTML =
          '<div class="bk-reason-row">' +
          '<span>✏️ 수동 수정됨</span>' +
          '<button type="button" class="bk-reason-reset-btn" onclick="resetHoleBetToAuto()">🔄 자동 복원</button>' +
          '</div>';
        reasonEl.className = "bk-reason-box is-manual";
        reasonEl.style.display = "block";
      } else {
        var hr = (autoResults && autoResults[bkState.hole - 1]) ? autoResults[bkState.hole - 1] : null;
        var reasonTxt = (hr && hr.reason) ? hr.reason : "";
        if (reasonTxt) {
          reasonEl.textContent = reasonTxt;
          reasonEl.className = "bk-reason-box" + (cfg.mode === "team" ? " is-team" : "");
          reasonEl.style.display = "block";
        } else {
          reasonEl.style.display = "none";
          reasonEl.textContent = "";
        }
      }
    } else {
      var manualSummaryTxt = "";
      if (scoreSummary.winners.length === 1) {
        manualSummaryTxt = "⛳ " + bkState.hole + "H (Par " + scoreSummary.par + ") · 단독 최저 " + scoreSummary.minGross + "타 (" + scoreSummary.winners[0].name + ")";
      } else if (scoreSummary.winners.length > 1) {
        manualSummaryTxt = "⛳ " + bkState.hole + "H (Par " + scoreSummary.par + ") · 공동 최저 " + scoreSummary.minGross + "타 (" + scoreSummary.winners.map(function (w) { return w.name; }).join(", ") + ")";
      } else {
        manualSummaryTxt = "⛳ " + bkState.hole + "H (Par " + scoreSummary.par + ") · 스코어 미입력";
      }
      reasonEl.textContent = manualSummaryTxt;
      reasonEl.className = "bk-reason-box is-score-summary";
      reasonEl.style.display = "block";
    }
  }

  if (quickRowEl) quickRowEl.style.display = "";
  if (keypadGridEl) keypadGridEl.style.display = "";
  if (nextBtn) nextBtn.style.display = "";

  var holeSum = 0;
  for (var s = 0; s < bkState.drafts.length; s++) {
    var nv = normalizeBetVal(bkState.drafts[s]);
    if (nv !== "") holeSum += nv;
  }
  holeSum = Math.round(holeSum * 100) / 100;
  if (Object.is(holeSum, -0)) holeSum = 0;

  if (sumEl) {
    if (cfg.mode === "team") {
      var isDrawTeam = (cfg.teamType === "draw");
      if (bkState.teamMode) {
        var aDraftNorm = normalizeBetVal(bkState.teamDrafts[0]);
        var bDraftNorm = normalizeBetVal(bkState.teamDrafts[1]);
        var aPtsDisp = (aDraftNorm === "") ? 0 : aDraftNorm;
        var bPtsDisp = (bDraftNorm === "") ? 0 : bDraftNorm;
        sumEl.textContent = isDrawTeam
          ? ("🔴 " + formatSignedBet(aPtsDisp) + " · 🟢 " + formatSignedBet(bPtsDisp) + "점")
          : ("A " + formatSignedBet(aPtsDisp) + " · B " + formatSignedBet(bPtsDisp) + "점");
      } else {
        sumEl.textContent = "합계: 0점";
      }
      sumEl.className = "bk-sum-badge balanced";
    } else if (cfg.mode === "skins") {
      sumEl.textContent = "합계: " + formatSignedBet(holeSum) + "불";
      sumEl.className = "bk-sum-badge balanced";
    } else {
      sumEl.textContent = "합계: " + formatSignedBet(holeSum);
      sumEl.className = "bk-sum-badge " + (holeSum === 0 ? "balanced" : "unbalanced");
    }
  }

  if (rowEl) {
    var html = "";
    if (bkState.teamMode && tGroups) {
      tGroups.forEach(function (tg, ti) {
        var dT = bkState.teamDrafts[ti] || "";
        var dispT = "입력";
        var valClsT = "bk-pc-val empty";
        if (dT === "-") {
          dispT = "-";
          valClsT = "bk-pc-val neg";
        } else if (dT !== "") {
          var nT = normalizeBetVal(dT);
          if (nT !== "") {
            dispT = ((dT.charAt(dT.length - 1) === ".") ? (nT > 0 ? ("+" + dT) : dT) : formatSignedBet(nT)) + "점";
            valClsT = "bk-pc-val";
            if (nT > 0) valClsT += " pos";
            else if (nT < 0) valClsT += " neg";
          }
        }
        var memTxt = tg.members.map(function (m) {
          var scTxt = "";
          if (m.gross !== null) {
            scTxt = m.isJoker ? ("(" + m.gross + "→<b>" + m.jokerGross + "</b>)") : ("(" + m.gross + ")");
          }
          return escapeHtmlText(m.name) + scTxt;
        }).join(" · ");
        var tChipCls = "bk-player-chip is-team-chip" + (ti === bkState.activeIdx ? " active" : "");
        html += '<button type="button" class="' + tChipCls + '" onclick="selectBetKeypadPlayer(' + ti + ')">' +
          '<div class="bk-tc-top">' +
          '<span class="bk-tc-title">' + tg.dot + ' ' + tg.label + '</span>' +
          '<span class="' + valClsT + '">' + escapeHtmlText(dispT) + '</span>' +
          '</div>' +
          '<div class="bk-tc-members">' + memTxt + '</div>' +
          '</button>';
      });
    } else {
      roundState.players.forEach(function (p, i) {
        var d = bkState.drafts[i] || "";
        var displayVal = "입력";
        var valCls = "bk-pc-val empty";
        if (d === "-") {
          displayVal = "-";
          valCls = "bk-pc-val neg";
        } else if (d !== "") {
          var n = normalizeBetVal(d);
          if (n !== "") {
            var unitSuffixBk = (cfg.mode === "skins") ? "불" : "";
            displayVal = ((d.charAt(d.length - 1) === ".") ? (n > 0 ? ("+" + d) : d) : formatSignedBet(n)) + unitSuffixBk;
            valCls = "bk-pc-val";
            if (n > 0) valCls += " pos";
            else if (n < 0) valCls += " neg";
          }
        }
        var sRow = (scoreSummary && Array.isArray(scoreSummary.rows)) ? scoreSummary.rows[i] : null;
        var pcScoreHtml = "";
        if (sRow && sRow.gross !== null) {
          var isLow = (sRow.gross === scoreSummary.minGross);
          pcScoreHtml = '<span class="bk-pc-score' + (isLow ? ' is-low' : '') + '">(' + sRow.gross + ')</span>';
        }
        var chipCls = "bk-player-chip" + (i === bkState.activeIdx ? " active" : "");
        html += '<button type="button" class="' + chipCls + '" onclick="selectBetKeypadPlayer(' + i + ')">' +
          '<span class="bk-pc-name-wrap"><span class="bk-pc-name">' + (isFixedTeamDisplayActive(roundState) ? getTeamDotHtml(p.team) : "") + escapeHtmlText(p.name) + '</span>' + pcScoreHtml + '</span>' +
          '<span class="' + valCls + '">' + escapeHtmlText(displayVal) + '</span>' +
          '</button>';
      });
    }
    rowEl.innerHTML = html;
  }

  if (nextBtn) {
    if (bkState.teamMode && tGroups) {
      var isLastT = (bkState.activeIdx >= 1);
      nextBtn.textContent = isLastT ? "완료 ✓" : (tGroups[1].dot + " " + tGroups[1].label + " ▶");
      nextBtn.className = "bk-btn-next" + (isLastT ? " is-done" : "");
    } else {
      var isLast = (bkState.activeIdx >= roundState.players.length - 1);
      nextBtn.textContent = isLast ? "완료 ✓" : "다음 사람 ▶";
      nextBtn.className = "bk-btn-next" + (isLast ? " is-done" : "");
    }
  }

  if (nextHoleBtn) {
    if (cfg.mode === "manual") {
      nextHoleBtn.textContent = (bkState.hole >= 18) ? "카드 보기" : "다음 홀 ▶";
      nextHoleBtn.style.display = "";
    } else {
      nextHoleBtn.style.display = "none";
    }
  }

  var signKeyEl = document.getElementById("bkSignKey");
  if (signKeyEl) {
    var activeDraft = bkState.teamMode
      ? String(bkState.teamDrafts[bkState.activeIdx] || "")
      : String(bkState.drafts[bkState.activeIdx] || "");
    signKeyEl.classList.toggle("active", activeDraft.charAt(0) === "-");
  }
}

/* ============================================================================
 * Full 1~18 Hole Scorecard & Bet Card Modal (2 Tabs + Crisp PNG Export)
 * ============================================================================ */
var scModalTab = "score"; // "score" | "bet"

function switchScorecardTab(tab) {
  scModalTab = (tab === "bet") ? "bet" : "score";
  var scoreBtn = document.getElementById("scTabScoreBtn");
  var betBtn = document.getElementById("scTabBetBtn");
  if (scoreBtn) scoreBtn.className = "sc-tab-btn" + (scModalTab === "score" ? " active" : "");
  if (betBtn) betBtn.className = "sc-tab-btn" + (scModalTab === "bet" ? " active" : "");
  renderScorecardModalBody();
}

function buildBetHalfTableHtml(startHole, endHole, sumLabel) {
  var useTeamBoard = isFixedTeamBetBoard(roundState);
  var html = '<table class="sc-table' + (useTeamBoard ? ' is-team-bet' : '') + '"><thead><tr><th class="sc-col-name">' + (useTeamBoard ? '팀' : '이름') + '</th>';
  for (var h = startHole; h <= endHole; h++) {
    html += '<th>' + h + '</th>';
  }
  html += '<th class="sc-col-sum">' + sumLabel + '</th></tr></thead><tbody>';

  if (useTeamBoard) {
    var teamRowsBh = getFixedTeamBetRows(roundState) || [];
    teamRowsBh.forEach(function (tr) {
      var halfSum = 0;
      var filled = 0;
      html += '<tr><td class="sc-col-name">' +
        '<div class="sc-team-lbl">' + tr.dot + ' ' + tr.label + '</div>' +
        '<div class="sc-team-members">' + escapeHtmlText(tr.memberNames.join("·")) + '</div>' +
        '</td>';
      for (var h2 = startHole; h2 <= endHole; h2++) {
        var val = tr.holeVals[h2 - 1];
        if (val !== "") {
          halfSum += val;
          filled++;
          var cls = val > 0 ? "sc-bet-pos" : (val < 0 ? "sc-bet-neg" : "");
          html += '<td class="' + cls + '">' + formatSignedBet(val) + '</td>';
        } else {
          html += '<td style="color:#adb5bd;">.</td>';
        }
      }
      var sumCls = "";
      var sumTxt = "-";
      if (filled > 0) {
        halfSum = Math.round(halfSum * 100) / 100;
        sumTxt = formatSignedBet(halfSum);
        sumCls = halfSum > 0 ? " sc-bet-pos" : (halfSum < 0 ? " sc-bet-neg" : "");
      }
      html += '<td class="sc-col-sum' + sumCls + '">' + sumTxt + '</td></tr>';
    });
  } else {
    var players = (roundState && roundState.players) ? roundState.players : [];
    var showFixedTeamBh = isFixedTeamDisplayActive(roundState);
    players.forEach(function (p) {
      var bets = Array.isArray(p.bets) ? p.bets : [];
      var halfSum = 0;
      var filled = 0;
      html += '<tr><td class="sc-col-name">' + (showFixedTeamBh ? getTeamDotHtml(p.team) : "") + escapeHtmlText(p.name) + '</td>';
      for (var h2 = startHole; h2 <= endHole; h2++) {
        var val = normalizeBetVal(bets[h2 - 1]);
        if (val !== "") {
          halfSum += val;
          filled++;
          var cls = val > 0 ? "sc-bet-pos" : (val < 0 ? "sc-bet-neg" : "");
          html += '<td class="' + cls + '">' + formatSignedBet(val) + '</td>';
        } else {
          html += '<td style="color:#adb5bd;">.</td>';
        }
      }
      var sumCls = "";
      var sumTxt = "-";
      if (filled > 0) {
        halfSum = Math.round(halfSum * 100) / 100;
        sumTxt = formatSignedBet(halfSum);
        sumCls = halfSum > 0 ? " sc-bet-pos" : (halfSum < 0 ? " sc-bet-neg" : "");
      }
      html += '<td class="sc-col-sum' + sumCls + '">' + sumTxt + '</td></tr>';
    });
  }

  html += '</tbody></table>';
  return html;
}

function buildHalfTableHtml(startHole, endHole, sumLabel) {
  var pars = getOfficialPars();
  var players = (roundState && roundState.players) ? roundState.players : [];

  var html = '<table class="sc-table"><thead><tr><th class="sc-col-name">홀</th>';
  for (var h = startHole; h <= endHole; h++) {
    html += '<th>' + h + '</th>';
  }
  html += '<th class="sc-col-sum">' + sumLabel + '</th></tr></thead><tbody>';

  var parSum = 0;
  html += '<tr class="sc-par-row"><td class="sc-col-name">Par</td>';
  for (var h2 = startHole; h2 <= endHole; h2++) {
    var pVal = Number(pars[h2 - 1]) || 4;
    parSum += pVal;
    html += '<td>' + pVal + '</td>';
  }
  html += '<td class="sc-col-sum">' + parSum + '</td></tr>';

  var showFixedTeamSh = isFixedTeamDisplayActive(roundState);
  players.forEach(function (p) {
    var diffSum = 0;
    var strokeSum = 0;
    var filledCount = 0;
    var totalHoles = endHole - startHole + 1;

    html += '<tr><td class="sc-col-name">' + (showFixedTeamSh ? getTeamDotHtml(p.team) : "") + escapeHtmlText(p.name) + '</td>';
    for (var h3 = startHole; h3 <= endHole; h3++) {
      var val = normalizeScoreVal(p.scores[h3 - 1]);
      if (val !== "") {
        var hPar = Number(pars[h3 - 1]) || 4;
        diffSum += val;
        strokeSum += (hPar + val);
        filledCount++;
        var cls = val < 0 ? 'sc-val-birdie' : (val === 0 ? 'sc-val-par' : '');
        var txt = val > 0 ? ('+' + val) : String(val);
        html += '<td class="' + cls + '">' + txt + '</td>';
      } else {
        html += '<td style="color:#adb5bd;">.</td>';
      }
    }

    var diffText = diffSum > 0 ? ('+' + diffSum) : (diffSum === 0 ? 'E' : String(diffSum));
    var sumCellText = '-';
    if (filledCount === totalHoles) {
      sumCellText = diffText + ' (' + strokeSum + ')';
    } else if (filledCount > 0) {
      sumCellText = diffText + ' (' + strokeSum + ')';
    }
    html += '<td class="sc-col-sum">' + sumCellText + '</td></tr>';
  });

  html += '</tbody></table>';
  return html;
}

function renderScorecardModalBody() {
  if (!roundState) return;
  var isBet = (scModalTab === "bet");
  var bmSc = getBetModeDisplayInfo(roundState);
  var betBtnElTop = document.getElementById("scTabBetBtn");
  if (betBtnElTop) betBtnElTop.innerHTML = bmSc.iconHtml + " " + bmSc.name + " 기록표";
  var titleEl = document.getElementById("scorecardModalTitle");
  if (titleEl) titleEl.innerHTML = isBet ? (bmSc.iconHtml + " " + bmSc.name + " 기록표") : "📋 전체 스코어카드";

  var metaEl = document.getElementById("scorecardCourseMeta");
  if (metaEl) {
    var pars = getOfficialPars();
    var parSum = pars.reduce(function (a, b) { return a + b; }, 0);
    var teeObj = getActiveTeeObj();
    var teeTxt = teeObj ? (teeObj.label + " Tee") : "";
    metaEl.innerHTML = '<span>⛳ ' + escapeHtmlText(roundState.courseName) + ' (Par ' + parSum + ')</span>' +
      '<span>' + escapeHtmlText(roundState.dateStr) + (teeTxt ? ' · ' + escapeHtmlText(teeTxt) : '') + '</span>';
  }

  var bodyHtml = "";
  if (isBet) {
    var isNoneMirrorSc = isNoneScoreBetMirror(roundState);
    bodyHtml =
      '<div class="sc-section-label">[전반 OUT (1H ~ 9H) ' + bmSc.name + ' 기록]</div>' +
      (isNoneMirrorSc ? buildHalfTableHtml(1, 9, "OUT") : buildBetHalfTableHtml(1, 9, "OUT")) +
      '<div class="sc-section-label">[후반 IN (10H ~ 18H) ' + bmSc.name + ' 기록]</div>' +
      (isNoneMirrorSc ? buildHalfTableHtml(10, 18, "IN") : buildBetHalfTableHtml(10, 18, "IN")) +
      '<div class="sc-section-label">[최종 누적 합계]</div>';
    var scCfg = ensureGameConfig(roundState);
    var potInfo = (scCfg.mode === "skins") ? calcSkinsPotSummary(roundState) : null;
    if (scCfg.mode === "skins" && potInfo) {
      bodyHtml += '<div class="sc-pot-summary">' +
        '<span>🏆 총 상금: <b>' + potInfo.totalPot + '불</b></span>' +
        '<span>1인 참가비: <b>' + potInfo.perPlayer + '불</b></span>' +
        (potInfo.totalAwarded > 0 ? '<span>배정: <b>' + potInfo.totalAwarded + '불</b></span>' : '') +
        '</div>';
    } else if (scCfg.mode === "team") {
      if (scCfg.teamType === "draw") {
        bodyHtml += '<div class="sc-pot-summary">' +
          '<span style="display:inline-flex;align-items:center;gap:4px;">' + buildMiniDrawTubeSvg(10, 17) + '뽑기: <b>' + (scCfg.drawCalc === "mul" ? "곱하기" : "더하기") + '</b></span>' +
          '<span>' + (scCfg.teamCarryOver ? '이월 ON' : '이월 OFF') + '</span>' +
          '<span>' + (scCfg.teamUseHdcp ? '핸디 ON' : '핸디 OFF') + '</span>' +
          '<span style="display:inline-flex;align-items:center;gap:4px;">' + buildMiniBlackStickSvg(28, 10) + '조커: <b>' + (JOKER_PRESETS[scCfg.jokerPreset] || JOKER_PRESETS.bogey).label + '</b></span>' +
          '</div>';
      } else {
        var scTeamLabel = TEAM_TYPE_LABELS[scCfg.teamType] || scCfg.teamType;
        bodyHtml += '<div class="sc-pot-summary">' +
          '<span>👥 팀전: <b>' + scTeamLabel + '</b></span>' +
          '<span>' + (scCfg.teamCarryOver ? '이월 ON' : '이월 OFF') + '</span>' +
          '<span>' + (scCfg.teamUseHdcp ? '핸디 ON' : '핸디 OFF') + '</span>' +
          '</div>';
      }
    }
    var showFixedTeamTot = isFixedTeamDisplayActive(roundState);
    var scUnit = getGameBetUnitSuffix(roundState);
    bodyHtml += '<div class="sc-bet-tot-list">';
    if (isFixedTeamBetBoard(roundState)) {
      var scTeamRows = getFixedTeamBetRows(roundState) || [];
      scTeamRows.forEach(function (tr) {
        var rowCls = (tr.key === "red") ? "red" : "blue";
        bodyHtml += '<div class="sc-bet-team-row ' + rowCls + '"><span>' + tr.dot + ' ' + tr.label + ' (' + escapeHtmlText(tr.memberNames.join(" · ")) + ')</span><span>' + (tr.filled > 0 ? (formatSignedBet(tr.totalSum) + scUnit) : "-") + '</span></div>';
      });
    } else {
      (roundState.players || []).forEach(function (p) {
        var totDot = showFixedTeamTot ? getTeamDotHtml(p.team) : "";
        if (isNoneMirrorSc) {
          var sSc = calcPlayerSummary(p);
          var dTxt = sSc.diffSum > 0 ? ("+" + sSc.diffSum) : (sSc.diffSum === 0 ? "E" : String(sSc.diffSum));
          var sValTxt = sSc.filled > 0 ? (dTxt + " (" + sSc.strokeSum + "타)") : "-";
          var sCls = sSc.filled > 0 ? (sSc.diffSum < 0 ? "sc-val-birdie" : (sSc.diffSum === 0 ? "sc-val-par" : "")) : "";
          bodyHtml += '<div class="sc-bet-tot-row"><span>' + totDot + escapeHtmlText(p.name) + '</span><span class="' + sCls + '">' + sValTxt + '</span></div>';
        } else {
          var bs = calcPlayerBetSummary(p);
          if (scCfg.mode === "skins" && potInfo && bs.filled > 0) {
            var netVal = Math.round((bs.sum - potInfo.perPlayer) * 100) / 100;
            if (Object.is(netVal, -0)) netVal = 0;
            var netCls = netVal > 0 ? "sc-bet-pos" : (netVal < 0 ? "sc-bet-neg" : "");
            bodyHtml += '<div class="sc-bet-tot-row"><span>' + totDot + escapeHtmlText(p.name) + '</span>' +
              '<span class="sc-bet-tot-vals"><span class="sc-bet-won">획득 ' + formatSignedBet(bs.sum) + '불</span>' +
              '<span class="sc-bet-net ' + netCls + '">순손익 ' + formatSignedBet(netVal) + '불</span></span></div>';
          } else {
            var valTxt = bs.filled > 0 ? (formatSignedBet(bs.sum) + scUnit) : "-";
            var cls = bs.filled > 0 ? (bs.sum > 0 ? "sc-bet-pos" : (bs.sum < 0 ? "sc-bet-neg" : "")) : "";
            bodyHtml += '<div class="sc-bet-tot-row"><span>' + totDot + escapeHtmlText(p.name) + '</span><span class="' + cls + '">' + valTxt + '</span></div>';
          }
        }
      });
      if (!isNoneMirrorSc) {
        var teamTot = calcTeamBetTotals(roundState.players || [], roundState);
        if (teamTot.hasTeams) {
          if (teamTot.redCount > 0) {
            bodyHtml += '<div class="sc-bet-team-row red"><span>🔴 A팀 (' + teamTot.redCount + '명)</span><span>' + formatSignedBet(teamTot.redSum) + scUnit + '</span></div>';
          }
          if (teamTot.blueCount > 0) {
            bodyHtml += '<div class="sc-bet-team-row blue"><span>🔵 B팀 (' + teamTot.blueCount + '명)</span><span>' + formatSignedBet(teamTot.blueSum) + scUnit + '</span></div>';
          }
        }
      }
    }
    bodyHtml += '</div>';
    var betMemos = getFilledHoleMemos();
    if (betMemos.length > 0) {
      bodyHtml += '<div class="sc-section-label">[홀별 메모]</div><div class="sc-memo-list">';
      betMemos.forEach(function (m) {
        bodyHtml += '<div class="sc-memo-row"><span class="sc-memo-hole">' + m.hole + 'H</span><span class="sc-memo-txt">' + escapeHtmlText(m.text) + '</span></div>';
      });
      bodyHtml += '</div>';
    }
  } else {
    bodyHtml =
      '<div class="sc-section-label">[전반 OUT (1H ~ 9H)]</div>' +
      buildHalfTableHtml(1, 9, "OUT") +
      '<div class="sc-section-label">[후반 IN (10H ~ 18H)]</div>' +
      buildHalfTableHtml(10, 18, "IN");
    var scoreMemos = getFilledHoleMemos();
    if (scoreMemos.length > 0) {
      bodyHtml += '<div class="sc-section-label">[홀별 메모]</div><div class="sc-memo-list">';
      scoreMemos.forEach(function (m) {
        bodyHtml += '<div class="sc-memo-row"><span class="sc-memo-hole">' + m.hole + 'H</span><span class="sc-memo-txt">' + escapeHtmlText(m.text) + '</span></div>';
      });
      bodyHtml += '</div>';
    }
  }

  document.getElementById("scorecardModalBody").innerHTML = bodyHtml;
}

function openScorecardModal(initialTab) {
  if (!roundState) return;
  scModalTab = (initialTab === "bet") ? "bet" : "score";
  var scoreBtn = document.getElementById("scTabScoreBtn");
  var betBtn = document.getElementById("scTabBetBtn");
  if (scoreBtn) scoreBtn.className = "sc-tab-btn" + (scModalTab === "score" ? " active" : "");
  if (betBtn) betBtn.className = "sc-tab-btn" + (scModalTab === "bet" ? " active" : "");
  renderScorecardModalBody();
  document.getElementById("scorecardModal").style.display = "flex";
}

function closeScorecardModal() {
  document.getElementById("scorecardModal").style.display = "none";
}

// Render high-resolution (1200px wide, 2x crisp) PNG Scorecard for KakaoTalk sharing
function generateScorecardCanvas() {
  var pars = getOfficialPars();
  var players = (roundState && roundState.players) ? roundState.players : [];
  var scoreMemos = getFilledHoleMemos();
  var teeObj = getActiveTeeObj();
  var parOut = pars.slice(0, 9).reduce(function (a, b) { return a + b; }, 0);
  var parIn = pars.slice(9, 18).reduce(function (a, b) { return a + b; }, 0);
  var parTot = parOut + parIn;

  var W = 1200;
  var pad = 36;
  var rowH = 54;
  var headerH = 126;
  var sectionTitleH = 40;
  var tableHeadH = 48;
  var tableParH = 46;
  var halfTableH = sectionTitleH + tableHeadH + tableParH + (players.length * rowH) + 22;
  var summaryH = 44 + (players.length * 56) + 26;
  var memoSectionH = scoreMemos.length > 0 ? (44 + scoreMemos.length * 46 + 16) : 0;
  var footerH = 44;
  var H = headerH + (halfTableH * 2) + summaryH + memoSectionH + footerH + pad;

  var canvas = document.createElement("canvas");
  canvas.width = W;
  canvas.height = H;
  var ctx = canvas.getContext("2d");

  // Background
  ctx.fillStyle = "#f4f6f8";
  ctx.fillRect(0, 0, W, H);

  // Top Banner
  var grad = ctx.createLinearGradient(0, 0, W, headerH);
  grad.addColorStop(0, "#14532d");
  grad.addColorStop(1, "#1b4332");
  ctx.fillStyle = grad;
  ctx.fillRect(0, 0, W, headerH);

  ctx.fillStyle = "#ffffff";
  ctx.font = "800 36px -apple-system, BlinkMacSystemFont, 'Malgun Gothic', sans-serif";
  ctx.textAlign = "left";
  ctx.textBaseline = "middle";
  ctx.fillText("⛳ " + (roundState.courseName || "Golf Mate"), pad, 48);

  var subInfo = roundState.dateStr + "  ·  Par " + parTot;
  if (teeObj && Array.isArray(teeObj.yds)) {
    var totYds = teeObj.yds.reduce(function (a, b) { return a + (Number(b) || 0); }, 0);
    subInfo += "  ·  " + teeObj.label + " Tee (" + totYds.toLocaleString() + " yds)";
  }
  ctx.fillStyle = "rgba(255,255,255,0.88)";
  ctx.font = "600 22px -apple-system, BlinkMacSystemFont, 'Malgun Gothic', sans-serif";
  ctx.fillText(subInfo, pad, 92);

  function drawHalfTable(startY, title, startHole, endHole, sumLabel) {
    var y = startY;
    ctx.fillStyle = "#1b4332";
    ctx.font = "800 22px -apple-system, BlinkMacSystemFont, 'Malgun Gothic', sans-serif";
    ctx.textAlign = "left";
    ctx.textBaseline = "middle";
    ctx.fillText(title, pad, y + 20);
    y += sectionTitleH;

    var tableW = W - pad * 2;
    var nameColW = 190;
    var sumColW = 148;
    var holeColW = (tableW - nameColW - sumColW) / 9;

    // White card shadow/container
    var bodyH = tableHeadH + tableParH + players.length * rowH;
    ctx.fillStyle = "#ffffff";
    ctx.fillRect(pad, y, tableW, bodyH);
    ctx.strokeStyle = "#ced4da";
    ctx.lineWidth = 2;
    ctx.strokeRect(pad, y, tableW, bodyH);

    // Header row
    ctx.fillStyle = "#212529";
    ctx.fillRect(pad, y, tableW, tableHeadH);
    ctx.fillStyle = "#ffffff";
    ctx.font = "800 21px -apple-system, BlinkMacSystemFont, 'Malgun Gothic', sans-serif";
    ctx.textAlign = "center";
    ctx.fillText("HOLE", pad + nameColW / 2, y + tableHeadH / 2);
    for (var i = 0; i < 9; i++) {
      var hx = pad + nameColW + i * holeColW + holeColW / 2;
      ctx.fillText(String(startHole + i), hx, y + tableHeadH / 2);
    }
    ctx.fillText(sumLabel, pad + nameColW + 9 * holeColW + sumColW / 2, y + tableHeadH / 2);
    y += tableHeadH;

    // Par row
    ctx.fillStyle = "#e9ecef";
    ctx.fillRect(pad, y, tableW, tableParH);
    ctx.fillStyle = "#495057";
    ctx.font = "800 21px -apple-system, BlinkMacSystemFont, 'Malgun Gothic', sans-serif";
    ctx.fillText("PAR", pad + nameColW / 2, y + tableParH / 2);
    var pSum = 0;
    for (var i2 = 0; i2 < 9; i2++) {
      var pVal = pars[startHole - 1 + i2] || 4;
      pSum += pVal;
      ctx.fillText(String(pVal), pad + nameColW + i2 * holeColW + holeColW / 2, y + tableParH / 2);
    }
    ctx.fillText(String(pSum), pad + nameColW + 9 * holeColW + sumColW / 2, y + tableParH / 2);
    y += tableParH;

    // Player rows
    players.forEach(function (pl, pIdx) {
      if (pIdx % 2 === 1) {
        ctx.fillStyle = "#f8f9fa";
        ctx.fillRect(pad, y, tableW, rowH);
      }
      ctx.strokeStyle = "#dee2e6";
      ctx.lineWidth = 1;
      ctx.beginPath();
      ctx.moveTo(pad, y);
      ctx.lineTo(pad + tableW, y);
      ctx.stroke();

      // Name
      ctx.fillStyle = "#212529";
      ctx.font = "800 22px -apple-system, BlinkMacSystemFont, 'Malgun Gothic', sans-serif";
      ctx.textAlign = "left";
      ctx.fillText((isFixedTeamDisplayActive(roundState) ? getTeamPrefixText(pl.team) : "") + pl.name.slice(0, 9), pad + 16, y + rowH / 2);

      var diffSum = 0;
      var strokeSum = 0;
      var filled = 0;
      ctx.textAlign = "center";

      for (var i3 = 0; i3 < 9; i3++) {
        var hIdx = startHole - 1 + i3;
        var val = normalizeScoreVal(pl.scores[hIdx]);
        var cx = pad + nameColW + i3 * holeColW + holeColW / 2;
        var cy = y + rowH / 2;
        if (val !== "") {
          var stroke = (pars[hIdx] || 4) + val;
          diffSum += val;
          strokeSum += stroke;
          filled++;
          if (val <= -2) {
            ctx.fillStyle = "#e03131";
            ctx.beginPath();
            ctx.arc(cx, cy, 18, 0, Math.PI * 2);
            ctx.fill();
            ctx.fillStyle = "#ffffff";
            ctx.font = "800 21px -apple-system, sans-serif";
            ctx.fillText(String(stroke), cx, cy);
          } else if (val === -1) {
            ctx.strokeStyle = "#e03131";
            ctx.lineWidth = 2.5;
            ctx.beginPath();
            ctx.arc(cx, cy, 17, 0, Math.PI * 2);
            ctx.stroke();
            ctx.fillStyle = "#c92a2a";
            ctx.font = "800 22px -apple-system, sans-serif";
            ctx.fillText(String(stroke), cx, cy);
          } else if (val === 0) {
            ctx.fillStyle = "#2b8a3e";
            ctx.font = "800 22px -apple-system, sans-serif";
            ctx.fillText(String(stroke), cx, cy);
          } else {
            ctx.fillStyle = "#343a40";
            ctx.font = "700 21px -apple-system, sans-serif";
            ctx.fillText(String(stroke), cx, cy);
          }
        } else {
          ctx.fillStyle = "#adb5bd";
          ctx.font = "600 20px -apple-system, sans-serif";
          ctx.fillText("-", cx, cy);
        }
      }

      // Sum column
      ctx.fillStyle = "#1b4332";
      ctx.font = "800 22px -apple-system, sans-serif";
      var sumX = pad + nameColW + 9 * holeColW + sumColW / 2;
      if (filled > 0) {
        var dTxt = diffSum > 0 ? ("+" + diffSum) : (diffSum === 0 ? "E" : String(diffSum));
        ctx.fillText(strokeSum + " (" + dTxt + ")", sumX, y + rowH / 2);
      } else {
        ctx.fillStyle = "#adb5bd";
        ctx.fillText("-", sumX, y + rowH / 2);
      }
      y += rowH;
    });

    // Vertical grid lines
    ctx.strokeStyle = "#e9ecef";
    ctx.lineWidth = 1;
    for (var v = 0; v <= 9; v++) {
      var vx = pad + nameColW + v * holeColW;
      ctx.beginPath();
      ctx.moveTo(vx, startY + sectionTitleH + tableHeadH);
      ctx.lineTo(vx, startY + sectionTitleH + bodyH);
      ctx.stroke();
    }

    return y + 22;
  }

  var curY = headerH + 20;
  curY = drawHalfTable(curY, "전반 OUT (1H ~ 9H)  ·  타수 기준 (버디 ○ / 이글 ●)", 1, 9, "OUT");
  curY = drawHalfTable(curY, "후반 IN (10H ~ 18H)", 10, 18, "IN");

  // Final Total Summary Card
  ctx.fillStyle = "#1b4332";
  ctx.font = "800 22px -apple-system, BlinkMacSystemFont, 'Malgun Gothic', sans-serif";
  ctx.textAlign = "left";
  ctx.fillText("최종 합계 (TOTAL)", pad, curY + 18);
  curY += 40;

  players.forEach(function (pl) {
    var s = calcPlayerSummary(pl);
    ctx.fillStyle = "#ffffff";
    ctx.fillRect(pad, curY, W - pad * 2, 48);
    ctx.strokeStyle = "#dee2e6";
    ctx.lineWidth = 1.5;
    ctx.strokeRect(pad, curY, W - pad * 2, 48);

    ctx.fillStyle = "#212529";
    ctx.font = "800 23px -apple-system, BlinkMacSystemFont, 'Malgun Gothic', sans-serif";
    ctx.textAlign = "left";
    ctx.fillText((isFixedTeamDisplayActive(roundState) ? getTeamPrefixText(pl.team) : "") + pl.name, pad + 20, curY + 24);

    ctx.textAlign = "right";
    if (s.filled > 0) {
      var dTxt = s.diffSum > 0 ? ("+" + s.diffSum) : (s.diffSum === 0 ? "E" : String(s.diffSum));
      ctx.fillStyle = s.diffSum < 0 ? "#c92a2a" : (s.diffSum === 0 ? "#2b8a3e" : "#1b4332");
      ctx.font = "800 25px -apple-system, BlinkMacSystemFont, 'Malgun Gothic', sans-serif";
      ctx.fillText(s.strokeSum + "타  (" + dTxt + " · " + s.filled + "H)", W - pad - 20, curY + 24);
    } else {
      ctx.fillStyle = "#868e96";
      ctx.font = "700 21px -apple-system, sans-serif";
      ctx.fillText("미입력", W - pad - 20, curY + 24);
    }
    curY += 56;
  });

  if (scoreMemos.length > 0) {
    curY += 16;
    ctx.fillStyle = "#1b4332";
    ctx.font = "800 22px -apple-system, BlinkMacSystemFont, 'Malgun Gothic', sans-serif";
    ctx.textAlign = "left";
    ctx.textBaseline = "middle";
    ctx.fillText("홀별 메모", pad, curY + 18);
    curY += 38;
    scoreMemos.forEach(function (m) {
      ctx.fillStyle = "#fffdf5";
      ctx.fillRect(pad, curY, W - pad * 2, 40);
      ctx.strokeStyle = "#ffe066";
      ctx.lineWidth = 1.5;
      ctx.strokeRect(pad, curY, W - pad * 2, 40);
      ctx.fillStyle = "#92400e";
      ctx.font = "900 19px -apple-system, BlinkMacSystemFont, 'Malgun Gothic', sans-serif";
      ctx.textAlign = "left";
      ctx.fillText(m.hole + "H", pad + 16, curY + 20);
      ctx.fillStyle = "#212529";
      ctx.font = "600 19px -apple-system, BlinkMacSystemFont, 'Malgun Gothic', sans-serif";
      var memoText = m.text;
      var maxMemoW = W - pad * 2 - 104;
      while (memoText.length > 1 && ctx.measureText(memoText).width > maxMemoW) {
        memoText = memoText.slice(0, -1);
      }
      if (memoText.length < m.text.length) memoText = memoText.slice(0, -1) + "…";
      ctx.fillText(memoText, pad + 78, curY + 20);
      curY += 46;
    });
  }

  // Subtle Footer
  ctx.fillStyle = "#868e96";
  ctx.font = "600 18px -apple-system, BlinkMacSystemFont, 'Malgun Gothic', sans-serif";
  ctx.textAlign = "center";
  ctx.fillText("Golf Mate Scorecard", W / 2, H - 24);

  return canvas;
}

function drawMiniDrawTubeOnCanvas(ctx, x, y, w, h) {
  ctx.save();
  ctx.translate(x, y);
  ctx.scale(w / 40, h / 70);
  ctx.fillStyle = "#ffb703";
  ctx.strokeStyle = "#c2410c";
  ctx.lineWidth = 1.6;
  ctx.beginPath();
  ctx.moveTo(11, 11);
  ctx.bezierCurveTo(11, 4.5, 29, 4.5, 29, 11);
  ctx.closePath();
  ctx.fill();
  ctx.stroke();

  ctx.fillStyle = "#ff922b";
  ctx.fillRect(6, 10, 28, 6.5);
  ctx.strokeRect(6, 10, 28, 6.5);

  ctx.fillStyle = "#ff7b00";
  ctx.beginPath();
  ctx.moveTo(8.5, 16.5);
  ctx.lineTo(31.5, 16.5);
  ctx.lineTo(30, 62.5);
  ctx.bezierCurveTo(30, 65.5, 10, 65.5, 10, 62.5);
  ctx.closePath();
  ctx.fill();
  ctx.stroke();

  ctx.fillStyle = "rgba(255,255,255,0.38)";
  ctx.fillRect(11.5, 17.5, 3.2, 44);

  ctx.strokeStyle = "#111111";
  ctx.lineWidth = 2.2;
  ctx.beginPath();
  ctx.moveTo(15.5, 31);
  ctx.lineTo(24.5, 31);
  ctx.lineTo(20, 41);
  ctx.closePath();
  ctx.stroke();

  ctx.fillStyle = "#111111";
  ctx.fillRect(9.6, 53.5, 20.8, 2.8);
  ctx.fillRect(9.9, 58, 20.2, 2.8);
  ctx.restore();
}

// Render high-resolution (1200px wide) PNG Bet / Side-Game Card for KakaoTalk sharing
function generateBetCardCanvas() {
  var players = (roundState && roundState.players) ? roundState.players : [];
  var isNoneMirror = isNoneScoreBetMirror(roundState);
  var parsCard = getOfficialPars();
  var useTeamBoard = isFixedTeamBetBoard(roundState);
  var teamRows = useTeamBoard ? (getFixedTeamBetRows(roundState) || []) : null;
  var teamTot = isNoneMirror
    ? { hasTeams: false, redSum: 0, redCount: 0, blueSum: 0, blueCount: 0 }
    : calcTeamBetTotals(players, roundState);
  var betMemos = getFilledHoleMemos();
  var teamRowsCount = (teamTot.redCount > 0 ? 1 : 0) + (teamTot.blueCount > 0 ? 1 : 0);
  var rowCount = useTeamBoard ? teamRows.length : players.length;
  var W = 1200;
  var pad = 36;
  var rowH = useTeamBoard ? 68 : 54;
  var headerH = 126;
  var sectionTitleH = 40;
  var tableHeadH = 48;
  var halfTableH = sectionTitleH + tableHeadH + (rowCount * rowH) + 22;
  var summaryH = useTeamBoard
    ? (44 + (teamRows.length * 60) + 26)
    : (44 + (players.length * 56) + (teamRowsCount > 0 ? (teamRowsCount * 56 + 10) : 0) + 26);
  var memoSectionH = betMemos.length > 0 ? (44 + betMemos.length * 46 + 16) : 0;
  var footerH = 44;
  var H = headerH + (halfTableH * 2) + summaryH + memoSectionH + footerH + pad;

  var canvas = document.createElement("canvas");
  canvas.width = W;
  canvas.height = H;
  var ctx = canvas.getContext("2d");

  ctx.fillStyle = "#f4f6f8";
  ctx.fillRect(0, 0, W, H);

  var grad = ctx.createLinearGradient(0, 0, W, headerH);
  grad.addColorStop(0, "#1e293b");
  grad.addColorStop(1, "#334155");
  ctx.fillStyle = grad;
  ctx.fillRect(0, 0, W, headerH);

  ctx.fillStyle = "#ffffff";
  ctx.font = "800 36px -apple-system, BlinkMacSystemFont, 'Malgun Gothic', sans-serif";
  ctx.textAlign = "left";
  ctx.textBaseline = "middle";
  var bmCard = getBetModeDisplayInfo(roundState);
  if (bmCard.isDraw) {
    drawMiniDrawTubeOnCanvas(ctx, pad, 30, 20, 35);
    ctx.fillStyle = "#ffffff";
    ctx.fillText((roundState.courseName || "Golf Mate") + " · " + bmCard.name + " 기록표", pad + 28, 48);
  } else {
    ctx.fillText(bmCard.icon + " " + (roundState.courseName || "Golf Mate") + " · " + bmCard.name + " 기록표", pad, 48);
  }

  ctx.fillStyle = "rgba(255,255,255,0.88)";
  ctx.font = "600 22px -apple-system, BlinkMacSystemFont, 'Malgun Gothic', sans-serif";
  var betSubLine = isNoneMirror
    ? (roundState.dateStr + "  ·  홀별 스코어 기록 및 최종 누적 합계")
    : (roundState.dateStr + "  ·  홀별 내기 기록 및 최종 누적 합계");
  var betCfgCard = ensureGameConfig(roundState);
  var potCard = (betCfgCard.mode === "skins") ? calcSkinsPotSummary(roundState) : null;
  if (betCfgCard.mode === "skins" && potCard) {
    betSubLine = roundState.dateStr + "  ·  스킨스 총 상금 " + potCard.totalPot + "불 (1인 참가비 " + potCard.perPlayer + "불)";
  } else if (betCfgCard.mode === "team") {
    if (betCfgCard.teamType === "draw") {
      betSubLine = roundState.dateStr + "  ·  뽑기(" + (betCfgCard.drawCalc === "mul" ? "곱하기" : "더하기") + " · " + (betCfgCard.teamCarryOver ? "이월 ON" : "이월 OFF") + ") · 조커 " + (JOKER_PRESETS[betCfgCard.jokerPreset] || JOKER_PRESETS.bogey).label;
    } else {
      var cardTeamLabel = TEAM_TYPE_LABELS[betCfgCard.teamType] || betCfgCard.teamType;
      betSubLine = roundState.dateStr + "  ·  팀전(" + cardTeamLabel + " · " + (betCfgCard.teamCarryOver ? "이월 ON" : "이월 OFF") + ")";
    }
  }
  ctx.fillText(betSubLine, pad, 92);

  function drawBetHalf(startY, title, startHole, sumLabel) {
    var y = startY;
    ctx.fillStyle = "#1e293b";
    ctx.font = "800 22px -apple-system, BlinkMacSystemFont, 'Malgun Gothic', sans-serif";
    ctx.textAlign = "left";
    ctx.textBaseline = "middle";
    ctx.fillText(title, pad, y + 20);
    y += sectionTitleH;

    var tableW = W - pad * 2;
    var nameColW = useTeamBoard ? 240 : 190;
    var sumColW = 148;
    var holeColW = (tableW - nameColW - sumColW) / 9;
    var bodyH = tableHeadH + rowCount * rowH;

    ctx.fillStyle = "#ffffff";
    ctx.fillRect(pad, y, tableW, bodyH);
    ctx.strokeStyle = "#ced4da";
    ctx.lineWidth = 2;
    ctx.strokeRect(pad, y, tableW, bodyH);

    ctx.fillStyle = "#2c3a4f";
    ctx.fillRect(pad, y, tableW, tableHeadH);
    ctx.fillStyle = "#ffffff";
    ctx.font = "800 21px -apple-system, BlinkMacSystemFont, 'Malgun Gothic', sans-serif";
    ctx.textAlign = "center";
    ctx.fillText(useTeamBoard ? "팀" : "이름", pad + nameColW / 2, y + tableHeadH / 2);
    for (var i = 0; i < 9; i++) {
      ctx.fillText(String(startHole + i), pad + nameColW + i * holeColW + holeColW / 2, y + tableHeadH / 2);
    }
    ctx.fillText(sumLabel, pad + nameColW + 9 * holeColW + sumColW / 2, y + tableHeadH / 2);
    y += tableHeadH;

    if (useTeamBoard) {
      teamRows.forEach(function (tr, tIdx) {
        if (tIdx % 2 === 1) {
          ctx.fillStyle = "#f8f9fa";
          ctx.fillRect(pad, y, tableW, rowH);
        }
        ctx.strokeStyle = "#dee2e6";
        ctx.lineWidth = 1;
        ctx.beginPath();
        ctx.moveTo(pad, y);
        ctx.lineTo(pad + tableW, y);
        ctx.stroke();

        ctx.fillStyle = (tr.key === "red") ? "#c92a2a" : "#1864ab";
        ctx.font = "800 22px -apple-system, BlinkMacSystemFont, 'Malgun Gothic', sans-serif";
        ctx.textAlign = "left";
        ctx.fillText(tr.dot + " " + tr.label, pad + 16, y + rowH * 0.34);
        ctx.fillStyle = "#495057";
        ctx.font = "700 17px -apple-system, BlinkMacSystemFont, 'Malgun Gothic', sans-serif";
        ctx.fillText(tr.memberNames.join(" · "), pad + 16, y + rowH * 0.72, nameColW - 28);

        var halfSum = 0;
        var filled = 0;
        ctx.textAlign = "center";
        for (var i2 = 0; i2 < 9; i2++) {
          var val = tr.holeVals[startHole - 1 + i2];
          var cx = pad + nameColW + i2 * holeColW + holeColW / 2;
          var cy = y + rowH / 2;
          if (val !== "") {
            halfSum += val;
            filled++;
            ctx.fillStyle = val > 0 ? "#1971c2" : (val < 0 ? "#c92a2a" : "#495057");
            ctx.font = "800 21px -apple-system, sans-serif";
            ctx.fillText(formatSignedBet(val), cx, cy);
          } else {
            ctx.fillStyle = "#adb5bd";
            ctx.font = "600 20px -apple-system, sans-serif";
            ctx.fillText("-", cx, cy);
          }
        }
        var sumX = pad + nameColW + 9 * holeColW + sumColW / 2;
        if (filled > 0) {
          halfSum = Math.round(halfSum * 100) / 100;
          ctx.fillStyle = halfSum > 0 ? "#1971c2" : (halfSum < 0 ? "#c92a2a" : "#343a40");
          ctx.font = "800 22px -apple-system, sans-serif";
          ctx.fillText(formatSignedBet(halfSum), sumX, y + rowH / 2);
        } else {
          ctx.fillStyle = "#adb5bd";
          ctx.font = "600 20px -apple-system, sans-serif";
          ctx.fillText("-", sumX, y + rowH / 2);
        }
        y += rowH;
      });
    } else {
      players.forEach(function (pl, pIdx) {
        if (pIdx % 2 === 1) {
          ctx.fillStyle = "#f8f9fa";
          ctx.fillRect(pad, y, tableW, rowH);
        }
        ctx.strokeStyle = "#dee2e6";
        ctx.lineWidth = 1;
        ctx.beginPath();
        ctx.moveTo(pad, y);
        ctx.lineTo(pad + tableW, y);
        ctx.stroke();

        ctx.fillStyle = "#212529";
        ctx.font = "800 22px -apple-system, BlinkMacSystemFont, 'Malgun Gothic', sans-serif";
        ctx.textAlign = "left";
        ctx.fillText((isFixedTeamDisplayActive(roundState) ? getTeamPrefixText(pl.team) : "") + pl.name.slice(0, 9), pad + 16, y + rowH / 2);

        var bets = Array.isArray(pl.bets) ? pl.bets : [];
        var halfSum = 0;
        var halfDiff = 0;
        var halfStroke = 0;
        var filled = 0;
        ctx.textAlign = "center";

        for (var i2 = 0; i2 < 9; i2++) {
          var cx = pad + nameColW + i2 * holeColW + holeColW / 2;
          var cy = y + rowH / 2;
          if (isNoneMirror) {
            var scVal = normalizeScoreVal(pl.scores[startHole - 1 + i2]);
            if (scVal !== "") {
              var hParC = Number(parsCard[startHole - 1 + i2]) || 4;
              halfDiff += scVal;
              halfStroke += (hParC + scVal);
              filled++;
              ctx.fillStyle = scVal < 0 ? "#e03131" : (scVal === 0 ? "#2b8a3e" : "#343a40");
              ctx.font = "800 21px -apple-system, sans-serif";
              ctx.fillText(scVal > 0 ? ("+" + scVal) : String(scVal), cx, cy);
            } else {
              ctx.fillStyle = "#adb5bd";
              ctx.font = "600 20px -apple-system, sans-serif";
              ctx.fillText("-", cx, cy);
            }
          } else {
            var val = normalizeBetVal(bets[startHole - 1 + i2]);
            if (val !== "") {
              halfSum += val;
              filled++;
              ctx.fillStyle = val > 0 ? "#1971c2" : (val < 0 ? "#c92a2a" : "#495057");
              ctx.font = "800 21px -apple-system, sans-serif";
              ctx.fillText(formatSignedBet(val), cx, cy);
            } else {
              ctx.fillStyle = "#adb5bd";
              ctx.font = "600 20px -apple-system, sans-serif";
              ctx.fillText("-", cx, cy);
            }
          }
        }

        var sumX = pad + nameColW + 9 * holeColW + sumColW / 2;
        if (filled > 0) {
          if (isNoneMirror) {
            var diffTxtC = halfDiff > 0 ? ("+" + halfDiff) : (halfDiff === 0 ? "E" : String(halfDiff));
            ctx.fillStyle = halfDiff < 0 ? "#e03131" : (halfDiff === 0 ? "#2b8a3e" : "#343a40");
            ctx.font = "800 21px -apple-system, sans-serif";
            ctx.fillText(diffTxtC + " (" + halfStroke + ")", sumX, y + rowH / 2);
          } else {
            halfSum = Math.round(halfSum * 100) / 100;
            ctx.fillStyle = halfSum > 0 ? "#1971c2" : (halfSum < 0 ? "#c92a2a" : "#343a40");
            ctx.font = "800 22px -apple-system, sans-serif";
            ctx.fillText(formatSignedBet(halfSum), sumX, y + rowH / 2);
          }
        } else {
          ctx.fillStyle = "#adb5bd";
          ctx.font = "600 20px -apple-system, sans-serif";
          ctx.fillText("-", sumX, y + rowH / 2);
        }
        y += rowH;
      });
    }

    ctx.strokeStyle = "#e9ecef";
    ctx.lineWidth = 1;
    for (var v = 0; v <= 9; v++) {
      var vx = pad + nameColW + v * holeColW;
      ctx.beginPath();
      ctx.moveTo(vx, startY + sectionTitleH + tableHeadH);
      ctx.lineTo(vx, startY + sectionTitleH + bodyH);
      ctx.stroke();
    }

    return y + 22;
  }

  var curY = headerH + 20;
  curY = drawBetHalf(curY, "전반 OUT (1H ~ 9H)", 1, "OUT");
  curY = drawBetHalf(curY, "후반 IN (10H ~ 18H)", 10, "IN");

  ctx.fillStyle = "#1e293b";
  ctx.font = "800 22px -apple-system, BlinkMacSystemFont, 'Malgun Gothic', sans-serif";
  ctx.textAlign = "left";
  ctx.fillText("최종 누적 합계 (TOTAL)", pad, curY + 18);
  curY += 40;

  var cardUnit = getGameBetUnitSuffix(roundState);
  if (useTeamBoard) {
    teamRows.forEach(function (tr) {
      var isRed = (tr.key === "red");
      ctx.fillStyle = isRed ? "#fff5f5" : "#e7f5ff";
      ctx.fillRect(pad, curY, W - pad * 2, 52);
      ctx.strokeStyle = isRed ? "#ffa8a8" : "#74c0fc";
      ctx.lineWidth = 2;
      ctx.strokeRect(pad, curY, W - pad * 2, 52);
      ctx.fillStyle = isRed ? "#c92a2a" : "#1864ab";
      ctx.font = "800 23px -apple-system, BlinkMacSystemFont, 'Malgun Gothic', sans-serif";
      ctx.textAlign = "left";
      ctx.fillText(tr.dot + " " + tr.label + " (" + tr.memberNames.join(" · ") + ")", pad + 20, curY + 26);
      ctx.textAlign = "right";
      ctx.fillText(tr.filled > 0 ? (formatSignedBet(tr.totalSum) + cardUnit + "  (" + tr.filled + "H)") : "미입력", W - pad - 20, curY + 26);
      curY += 60;
    });
  } else {
    players.forEach(function (pl) {
      var bs = calcPlayerBetSummary(pl);
      ctx.fillStyle = "#ffffff";
      ctx.fillRect(pad, curY, W - pad * 2, 48);
      ctx.strokeStyle = "#dee2e6";
      ctx.lineWidth = 1.5;
      ctx.strokeRect(pad, curY, W - pad * 2, 48);

      ctx.fillStyle = "#212529";
      ctx.font = "800 23px -apple-system, BlinkMacSystemFont, 'Malgun Gothic', sans-serif";
      ctx.textAlign = "left";
      ctx.fillText((isFixedTeamDisplayActive(roundState) ? getTeamPrefixText(pl.team) : "") + pl.name, pad + 20, curY + 24);

      ctx.textAlign = "right";
      if (isNoneMirror) {
        var sPl = calcPlayerSummary(pl);
        if (sPl.filled > 0) {
          var dTxtPl = sPl.diffSum > 0 ? ("+" + sPl.diffSum) : (sPl.diffSum === 0 ? "E" : String(sPl.diffSum));
          ctx.fillStyle = sPl.diffSum < 0 ? "#e03131" : (sPl.diffSum === 0 ? "#2b8a3e" : "#343a40");
          ctx.font = "800 24px -apple-system, sans-serif";
          ctx.fillText(dTxtPl + " (" + sPl.strokeSum + "타 · " + sPl.filled + "H)", W - pad - 20, curY + 24);
        } else {
          ctx.fillStyle = "#868e96";
          ctx.font = "700 21px -apple-system, sans-serif";
          ctx.fillText("미입력", W - pad - 20, curY + 24);
        }
      } else if (bs.filled > 0) {
        if (betCfgCard.mode === "skins" && potCard) {
          var netP = Math.round((bs.sum - potCard.perPlayer) * 100) / 100;
          if (Object.is(netP, -0)) netP = 0;
          ctx.fillStyle = netP > 0 ? "#1971c2" : (netP < 0 ? "#c92a2a" : "#343a40");
          ctx.font = "800 22px -apple-system, BlinkMacSystemFont, 'Malgun Gothic', sans-serif";
          ctx.fillText("획득 " + formatSignedBet(bs.sum) + "불  ·  순손익 " + formatSignedBet(netP) + "불", W - pad - 20, curY + 24);
        } else {
          ctx.fillStyle = bs.sum > 0 ? "#1971c2" : (bs.sum < 0 ? "#c92a2a" : "#343a40");
          ctx.font = "800 25px -apple-system, sans-serif";
          ctx.fillText(formatSignedBet(bs.sum) + cardUnit + "  (" + bs.filled + "H)", W - pad - 20, curY + 24);
        }
      } else {
        ctx.fillStyle = "#868e96";
        ctx.font = "700 21px -apple-system, sans-serif";
        ctx.fillText("미입력", W - pad - 20, curY + 24);
      }
      curY += 56;
    });

    if (teamTot.hasTeams) {
      curY += 10;
      if (teamTot.redCount > 0) {
        ctx.fillStyle = "#fff5f5";
        ctx.fillRect(pad, curY, W - pad * 2, 48);
        ctx.strokeStyle = "#ffa8a8";
        ctx.lineWidth = 2;
        ctx.strokeRect(pad, curY, W - pad * 2, 48);
        ctx.fillStyle = "#c92a2a";
        ctx.font = "800 23px -apple-system, BlinkMacSystemFont, 'Malgun Gothic', sans-serif";
        ctx.textAlign = "left";
        ctx.fillText("🔴 A팀 합계 (" + teamTot.redCount + "명)", pad + 20, curY + 24);
        ctx.textAlign = "right";
        ctx.fillText(formatSignedBet(teamTot.redSum) + cardUnit, W - pad - 20, curY + 24);
        curY += 56;
      }
      if (teamTot.blueCount > 0) {
        ctx.fillStyle = "#e7f5ff";
        ctx.fillRect(pad, curY, W - pad * 2, 48);
        ctx.strokeStyle = "#74c0fc";
        ctx.lineWidth = 2;
        ctx.strokeRect(pad, curY, W - pad * 2, 48);
        ctx.fillStyle = "#1864ab";
        ctx.font = "800 23px -apple-system, BlinkMacSystemFont, 'Malgun Gothic', sans-serif";
        ctx.textAlign = "left";
        ctx.fillText("🔵 B팀 합계 (" + teamTot.blueCount + "명)", pad + 20, curY + 24);
        ctx.textAlign = "right";
        ctx.fillText(formatSignedBet(teamTot.blueSum) + cardUnit, W - pad - 20, curY + 24);
        curY += 56;
      }
    }
  }

  if (betMemos.length > 0) {
    curY += 16;
    ctx.fillStyle = "#1e293b";
    ctx.font = "800 22px -apple-system, BlinkMacSystemFont, 'Malgun Gothic', sans-serif";
    ctx.textAlign = "left";
    ctx.textBaseline = "middle";
    ctx.fillText("홀별 메모", pad, curY + 18);
    curY += 38;
    betMemos.forEach(function (m) {
      ctx.fillStyle = "#fffdf5";
      ctx.fillRect(pad, curY, W - pad * 2, 40);
      ctx.strokeStyle = "#ffe066";
      ctx.lineWidth = 1.5;
      ctx.strokeRect(pad, curY, W - pad * 2, 40);
      ctx.fillStyle = "#92400e";
      ctx.font = "900 19px -apple-system, BlinkMacSystemFont, 'Malgun Gothic', sans-serif";
      ctx.textAlign = "left";
      ctx.fillText(m.hole + "H", pad + 16, curY + 20);
      ctx.fillStyle = "#212529";
      ctx.font = "600 19px -apple-system, BlinkMacSystemFont, 'Malgun Gothic', sans-serif";
      var memoText = m.text;
      var maxMemoW = W - pad * 2 - 104;
      while (memoText.length > 1 && ctx.measureText(memoText).width > maxMemoW) {
        memoText = memoText.slice(0, -1);
      }
      if (memoText.length < m.text.length) memoText = memoText.slice(0, -1) + "…";
      ctx.fillText(memoText, pad + 78, curY + 20);
      curY += 46;
    });
  }

  ctx.fillStyle = "#868e96";
  ctx.font = "600 18px -apple-system, BlinkMacSystemFont, 'Malgun Gothic', sans-serif";
  ctx.textAlign = "center";
  ctx.fillText("Golf Mate Bet Record", W / 2, H - 24);

  return canvas;
}

function getActiveExportCanvas() {
  return (scModalTab === "bet") ? generateBetCardCanvas() : generateScorecardCanvas();
}

function getScorecardPngFilename() {
  var cSlug = (roundState && roundState.courseKey ? roundState.courseKey : "golf_round").replace(/[^a-z0-9_-]/gi, "_");
  var dStr = (roundState && roundState.dateStr) ? roundState.dateStr : getTodayDateStr();
  var prefix = (scModalTab === "bet") ? "betcard_" : "scorecard_";
  return prefix + cSlug + "_" + dStr + ".png";
}

function downloadScorecardImage() {
  try {
    var canvas = getActiveExportCanvas();
    var link = document.createElement("a");
    link.download = getScorecardPngFilename();
    link.href = canvas.toDataURL("image/png");
    document.body.appendChild(link);
    link.click();
    document.body.removeChild(link);
    var label = (scModalTab === "bet") ? (getBetModeDisplayInfo(roundState).name + " 기록표") : "스코어카드";
    showToast("💾 " + label + " 이미지(PNG)가 저장되었습니다!", 2600);
  } catch (e) {
    showToast("⚠️ 이미지 저장 중 오류가 발생했습니다.", 2600);
  }
}

function shareScorecardImage() {
  try {
    var canvas = getActiveExportCanvas();
    if (!canvas.toBlob) {
      downloadScorecardImage();
      return;
    }
    canvas.toBlob(function (blob) {
      if (!blob) {
        downloadScorecardImage();
        return;
      }
      var filename = getScorecardPngFilename();
      var file = new File([blob], filename, { type: "image/png" });
      var label = (scModalTab === "bet") ? (getBetModeDisplayInfo(roundState).name + " 기록표") : "스코어카드";
      if (navigator.canShare && navigator.canShare({ files: [file] }) && navigator.share) {
        navigator.share({
          title: (roundState.courseName || "Golf Mate") + " " + label,
          text: (roundState.courseName || "Golf Mate") + " (" + roundState.dateStr + ")",
          files: [file]
        }).catch(function (err) {
          if (err && err.name !== "AbortError") {
            downloadScorecardImage();
          }
        });
      } else {
        downloadScorecardImage();
        showToast("💾 이미지를 저장했습니다! 카톡에서 앨범 사진으로 공유해 주세요.", 3200);
      }
    }, "image/png");
  } catch (e) {
    downloadScorecardImage();
  }
}

/* ============================================================================
 * Real-Time Firebase Room Sharing (Host Sync & Teammate View-Only Mode)
 * ============================================================================ */
function generateRandomCode(len, alphabet) {
  var out = "";
  try {
    if (window.crypto && window.crypto.getRandomValues) {
      var arr = new Uint8Array(len);
      window.crypto.getRandomValues(arr);
      for (var i = 0; i < len; i++) {
        out += alphabet.charAt(arr[i] % alphabet.length);
      }
      return out;
    }
  } catch (e) { }
  for (var j = 0; j < len; j++) {
    out += alphabet.charAt(Math.floor(Math.random() * alphabet.length));
  }
  return out;
}

function getLiveShareUrl(roomId) {
  var cleanPath = window.location.origin + window.location.pathname;
  return cleanPath + "?room=" + encodeURIComponent(roomId);
}

function parseRoomIdFromUrl() {
  try {
    var params = new URLSearchParams(window.location.search || "");
    var raw = String(params.get("room") || "").trim().toUpperCase();
    return /^[A-Z0-9]{4,12}$/.test(raw) ? raw : "";
  } catch (e) {
    return "";
  }
}

function formatClockTime(d, withSeconds) {
  var dt = d || new Date();
  var hh = ("0" + dt.getHours()).slice(-2);
  var mm = ("0" + dt.getMinutes()).slice(-2);
  if (!withSeconds) return hh + ":" + mm;
  var ss = ("0" + dt.getSeconds()).slice(-2);
  return hh + ":" + mm + ":" + ss;
}

function updateLiveShareButtonUi() {
  var btn = document.getElementById("liveShareBtn");
  var iconEl = document.getElementById("liveShareBtnIcon");
  var txtEl = document.getElementById("liveShareBtnText");
  var isLive = !!(roundState && roundState.liveRoomId && roundState.liveHostKey && !isLiveViewerMode);
  if (btn) btn.classList.toggle("is-live", isLive);
  if (iconEl) iconEl.textContent = isLive ? "🟢" : "🔗";
  if (txtEl) txtEl.textContent = isLive ? "공유중" : "공유";
}

function buildLiveRoomPayload() {
  ensurePlayerArrays(roundState);
  ensureNotesArray(roundState);
  var cleanPlayers = roundState.players.map(function (p) {
    var scores = [];
    var bets = [];
    for (var i = 0; i < 18; i++) {
      scores.push(normalizeScoreVal(p.scores[i]));
      bets.push(normalizeBetVal(p.bets[i]));
    }
    return {
      name: String(p.name || "").slice(0, 16) || "A",
      team: (p.team === "red" || p.team === "blue") ? p.team : "",
      hdcp: Math.max(0, Math.min(18, Math.round(Number(p.hdcp) || 0))),
      scores: scores,
      bets: bets
    };
  });
  var cleanNotes = [];
  for (var n = 0; n < 18; n++) {
    cleanNotes.push(String(roundState.notes[n] || "").slice(0, 80));
  }
  return {
    hostKey: roundState.liveHostKey,
    dateStr: roundState.dateStr || getTodayDateStr(),
    courseKey: roundState.courseKey || DEFAULT_FALLBACK_COURSE_KEY,
    courseName: roundState.courseName || "Golf Mate",
    city: roundState.city || "",
    teeKey: roundState.teeKey || "white",
    hostHole: currentHole,
    players: cleanPlayers,
    notes: cleanNotes,
    betManualHoles: ensureBetManualHoles(roundState).slice(),
    holeBonuses: ensureHoleBonuses(roundState).slice(),
    holeDraws: ensureHoleDraws(roundState).slice(),
    holeMultipliers: ensureHoleMultipliers(roundState).slice(),
    gameConfig: ensureGameConfig(roundState),
    updatedAt: Date.now()
  };
}

function pushLiveRoomNow(onDone) {
  if (isLiveViewerMode || !roundState || !roundState.liveRoomId || !roundState.liveHostKey) {
    if (typeof onDone === "function") onDone(false, "not_live");
    return;
  }
  if (livePushTimer) {
    clearTimeout(livePushTimer);
    livePushTimer = null;
  }
  var url = FIREBASE_RTDB_URL + "/rooms/" + encodeURIComponent(roundState.liveRoomId) + ".json";
  var payload = buildLiveRoomPayload();
  var syncEl = document.getElementById("lsSyncStatus");
  if (syncEl) syncEl.textContent = "동기화 중...";

  fetch(url, {
    method: "PUT",
    headers: { "Content-Type": "application/json" },
    body: JSON.stringify(payload)
  })
    .then(function (resp) {
      if (!resp.ok) throw new Error("HTTP " + resp.status);
      if (syncEl) syncEl.textContent = "방금 동기화됨 (" + formatClockTime(new Date(), true) + ")";
      if (typeof onDone === "function") onDone(true, "");
    })
    .catch(function (err) {
      if (syncEl) syncEl.textContent = "동기화 재시도 대기 중";
      if (typeof onDone === "function") onDone(false, err && err.message ? err.message : "network");
    });
}

function scheduleLiveRoomPush(immediate) {
  if (isLiveViewerMode || !roundState || !roundState.liveRoomId || !roundState.liveHostKey) return;
  if (livePushTimer) {
    clearTimeout(livePushTimer);
    livePushTimer = null;
  }
  if (immediate) {
    pushLiveRoomNow();
    return;
  }
  livePushTimer = setTimeout(function () {
    livePushTimer = null;
    pushLiveRoomNow();
  }, 350);
}

function renderLiveShareModal() {
  var startBox = document.getElementById("lsStartBox");
  var activeBox = document.getElementById("lsActiveBox");
  var urlInput = document.getElementById("lsShareUrlInput");
  var isLive = !!(roundState && roundState.liveRoomId && roundState.liveHostKey);
  if (startBox) startBox.style.display = isLive ? "none" : "block";
  if (activeBox) activeBox.style.display = isLive ? "block" : "none";
  if (urlInput && isLive) {
    urlInput.value = getLiveShareUrl(roundState.liveRoomId);
  }
}

function openLiveShareModal() {
  if (isLiveViewerMode) return;
  renderLiveShareModal();
  var modal = document.getElementById("liveShareModal");
  if (modal) modal.style.display = "flex";
}

function closeLiveShareModal() {
  var modal = document.getElementById("liveShareModal");
  if (modal) modal.style.display = "none";
}

function startLiveRoomShare() {
  if (isLiveViewerMode || !roundState) return;
  var startBtn = document.getElementById("lsStartBtn");
  if (startBtn) {
    startBtn.disabled = true;
    startBtn.textContent = "연결 중...";
  }
  var createdNew = false;
  if (!roundState.liveRoomId || !roundState.liveHostKey) {
    roundState.liveRoomId = generateRandomCode(6, "ABCDEFGHJKMNPQRSTUVWXYZ23456789");
    roundState.liveHostKey = generateRandomCode(16, "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789");
    createdNew = true;
  }
  try { localStorage.setItem(ROUND_STORAGE_KEY, JSON.stringify(roundState)); } catch (e) { }

  pushLiveRoomNow(function (ok, errMsg) {
    if (startBtn) {
      startBtn.disabled = false;
      startBtn.textContent = "🚀 공유 시작 · 링크 보내기";
    }
    if (!ok) {
      if (createdNew) {
        roundState.liveRoomId = "";
        roundState.liveHostKey = "";
        try { localStorage.setItem(ROUND_STORAGE_KEY, JSON.stringify(roundState)); } catch (e) { }
      }
      updateLiveShareButtonUi();
      showToast("⚠️ 공유 서버 연결에 실패했습니다 (" + (errMsg || "네트워크 확인") + ")", 3200);
      return;
    }
    updateLiveShareButtonUi();
    renderLiveShareModal();
    showToast("🟢 실시간 공유가 시작되었습니다!", 2000);
    shareLiveRoomLink();
  });
}

function shareLiveRoomLink() {
  if (!roundState || !roundState.liveRoomId) return;
  var url = getLiveShareUrl(roundState.liveRoomId);
  if (navigator.share) {
    navigator.share({
      title: (roundState.courseName || "Golf Mate") + " 실시간 스코어",
      text: "⛳ 실시간 스코어 · 내기 · Range Finder 보기",
      url: url
    }).catch(function (err) {
      if (err && err.name !== "AbortError") {
        copyLiveRoomLink();
      }
    });
  } else {
    copyLiveRoomLink();
  }
}

function copyLiveRoomLink() {
  if (!roundState || !roundState.liveRoomId) return;
  var url = getLiveShareUrl(roundState.liveRoomId);
  var done = function () {
    showToast("📋 공유 링크를 복사했습니다! 카톡에 붙여넣어 보내세요.", 2800);
  };
  if (navigator.clipboard && navigator.clipboard.writeText) {
    navigator.clipboard.writeText(url).then(done).catch(function () {
      fallbackCopyText(url, done);
    });
  } else {
    fallbackCopyText(url, done);
  }
}

function fallbackCopyText(text, onDone) {
  try {
    var ta = document.createElement("textarea");
    ta.value = text;
    ta.style.position = "fixed";
    ta.style.left = "-9999px";
    document.body.appendChild(ta);
    ta.focus();
    ta.select();
    document.execCommand("copy");
    document.body.removeChild(ta);
    if (typeof onDone === "function") onDone();
  } catch (e) {
    showToast("링크를 길게 눌러 복사해 주세요.", 2400);
  }
}

function stopLiveRoomShare() {
  if (!roundState || !roundState.liveRoomId) return;
  if (!confirm("실시간 공유를 종료할까요?\n(팀원 화면에 더 이상 새 점수가 업데이트되지 않습니다.)")) {
    return;
  }
  if (livePushTimer) {
    clearTimeout(livePushTimer);
    livePushTimer = null;
  }
  roundState.liveRoomId = "";
  roundState.liveHostKey = "";
  try { localStorage.setItem(ROUND_STORAGE_KEY, JSON.stringify(roundState)); } catch (e) { }
  updateLiveShareButtonUi();
  closeLiveShareModal();
  showToast("⏹ 실시간 공유를 종료했습니다.", 2200);
}

function normalizeFixed18(arrOrObj, mapper) {
  var out = [];
  for (var i = 0; i < 18; i++) {
    var raw = "";
    if (Array.isArray(arrOrObj)) {
      raw = (i < arrOrObj.length) ? arrOrObj[i] : "";
    } else if (arrOrObj && typeof arrOrObj === "object" && Object.prototype.hasOwnProperty.call(arrOrObj, String(i))) {
      raw = arrOrObj[String(i)];
    }
    out.push(mapper(raw));
  }
  return out;
}

function applyLiveViewerUiChrome(active) {
  var appBox = document.querySelector(".app-container");
  if (appBox) appBox.classList.toggle("is-live-viewer", !!active);
  var liveShareBtn = document.getElementById("liveShareBtn");
  var setupBtn = document.getElementById("setupPlayersBtn");
  var betBtn = document.getElementById("holeBetBtn");
  var bonusBtn = document.getElementById("holeBonusBtn");
  var multBtn = document.getElementById("holeMultBtn");
  var exitBtn = document.getElementById("exitViewerBtn");
  var banner = document.getElementById("liveViewerBanner");
  if (liveShareBtn) liveShareBtn.style.display = active ? "none" : "";
  if (setupBtn) setupBtn.style.display = active ? "none" : "";
  if (betBtn) betBtn.style.display = active ? "none" : "";
  if (bonusBtn) bonusBtn.style.display = active ? "none" : "";
  if (multBtn) multBtn.style.display = active ? "none" : "";
  if (exitBtn) exitBtn.style.display = active ? "" : "none";
  if (banner) banner.style.display = active ? "flex" : "none";
}

function setLiveViewerStatus(text, isWarning) {
  var el = document.getElementById("liveViewerStatusText");
  if (el) el.textContent = text;
  var dot = document.getElementById("liveViewerDot");
  if (dot) {
    dot.style.background = isWarning ? "#f59f00" : "#16a34a";
    dot.style.animation = isWarning ? "none" : "";
  }
}

function applyRemoteRoomData(data) {
  if (!isLiveViewerMode) return;
  if (!data || typeof data !== "object") {
    setLiveViewerStatus("종료되었거나 없는 링크입니다", true);
    return;
  }

  var rawPlayers = Array.isArray(data.players)
    ? data.players
    : (data.players && typeof data.players === "object" ? Object.keys(data.players).sort().map(function (k) { return data.players[k]; }) : []);

  var players = rawPlayers.filter(Boolean).slice(0, 4).map(function (p, idx) {
    return {
      name: String(p.name || ["선수1", "선수2", "선수3", "선수4"][idx] || "선수1"),
      team: (p.team === "red" || p.team === "blue") ? p.team : "",
      hdcp: Math.max(0, Math.min(18, Math.round(Number(p.hdcp) || 0))),
      scores: normalizeFixed18(p.scores, normalizeScoreVal),
      bets: normalizeFixed18(p.bets, normalizeBetVal)
    };
  });
  if (players.length === 0) {
    players = [{ name: "선수1", team: "", hdcp: 0, scores: new Array(18).fill(""), bets: new Array(18).fill("") }];
  }

  var notes = normalizeFixed18(data.notes, function (v) {
    return (v === null || v === undefined) ? "" : String(v);
  });
  var betManualHoles = normalizeFixed18(data.betManualHoles, function (v) { return !!v; });
  var holeBonuses = normalizeFixed18(data.holeBonuses, function (v) {
    if (!v || typeof v !== "object") return { near: -1, long: -1 };
    var nIdx = (v.near !== undefined && v.near !== null && v.near !== "") ? Math.round(Number(v.near)) : -1;
    var lIdx = (v.long !== undefined && v.long !== null && v.long !== "") ? Math.round(Number(v.long)) : -1;
    return {
      near: (isFinite(nIdx) && nIdx >= 0 && nIdx < players.length) ? nIdx : -1,
      long: (isFinite(lIdx) && lIdx >= 0 && lIdx < players.length) ? lIdx : -1
    };
  });

  var targetCourseKey = String(data.courseKey || DEFAULT_FALLBACK_COURSE_KEY);
  var prevTee = (roundState && roundState.teeKey) ? roundState.teeKey : "white";
  var keepLocalTee = liveViewerLocalTeeSet && prevTee;

  roundState = {
    roundId: liveViewerRoomId,
    courseKey: targetCourseKey,
    courseName: String(data.courseName || "Golf Mate"),
    city: String(data.city || ""),
    dateStr: String(data.dateStr || getTodayDateStr()),
    teeKey: keepLocalTee ? prevTee : String(data.teeKey || "white"),
    currentHole: currentHole,
    players: players,
    notes: notes,
    betManualHoles: betManualHoles,
    holeBonuses: holeBonuses,
    holeDraws: data.holeDraws ? normalizeFixed18(data.holeDraws, function (v) { return Array.isArray(v) ? v : null; }) : createEmptyHoleDraws(),
    holeMultipliers: data.holeMultipliers ? normalizeFixed18(data.holeMultipliers, function (v) {
      var n = Math.round(Number(v));
      if (!isFinite(n) || n < 1) return 1;
      return n > 10 ? 10 : n;
    }) : createEmptyHoleMultipliers(),
    gameConfig: (data.gameConfig && typeof data.gameConfig === "object")
      ? data.gameConfig
      : { mode: "none", skinsUnit: 1, skinsCarryOver: true, skinsUseHdcp: true, nearBonus: 1, nearCount: 1, longBonus: 1, longCount: 1, teamType: "mul", jokerPreset: "bogey", drawCalc: "add", teamCarryOver: true, teamUseHdcp: false }
  };
  ensureGameConfig(roundState);

  if (!liveViewerHasLoadedOnce) {
    var hostH = Math.max(1, Math.min(18, Number(data.hostHole) || 1));
    currentHole = hostH;
    liveViewerHasLoadedOnce = true;
  }

  if (SELECTED_COURSE_KEY !== targetCourseKey) {
    selectCourse(targetCourseKey, false);
  } else {
    updateTopCourseHeader();
    renderHole(currentHole, false);
    var scModal = document.getElementById("scorecardModal");
    if (scModal && scModal.style.display === "flex") {
      renderScorecardModalBody();
    }
  }

  var isYesterday = (data.dateStr && String(data.dateStr) !== getTodayDateStr());
  if (isYesterday) {
    setLiveViewerStatus("이전 날짜(" + data.dateStr + ") 기록", true);
  } else {
    setLiveViewerStatus("방금 갱신 (" + formatClockTime(new Date(), false) + ")", false);
  }
}

function fetchLiveRoomOnce() {
  if (!isLiveViewerMode || !liveViewerRoomId) return;
  var url = FIREBASE_RTDB_URL + "/rooms/" + encodeURIComponent(liveViewerRoomId) + ".json";
  fetch(url, { cache: "no-store" })
    .then(function (resp) {
      if (!resp.ok) throw new Error("HTTP " + resp.status);
      return resp.json();
    })
    .then(function (data) {
      applyRemoteRoomData(data);
    })
    .catch(function () {
      setLiveViewerStatus("연결 확인 중...", true);
    });
}

function startFallbackPolling() {
  if (livePollTimer) return;
  livePollTimer = setInterval(function () {
    if (isLiveViewerMode && document.visibilityState === "visible") {
      fetchLiveRoomOnce();
    }
  }, 12000);
}

function stopFallbackPolling() {
  if (livePollTimer) {
    clearInterval(livePollTimer);
    livePollTimer = null;
  }
}

function connectLiveEventSource() {
  if (!isLiveViewerMode || !liveViewerRoomId) return;
  if (typeof EventSource === "undefined") {
    startFallbackPolling();
    return;
  }
  if (liveEventSource) {
    try { liveEventSource.close(); } catch (e) { }
    liveEventSource = null;
  }
  var url = FIREBASE_RTDB_URL + "/rooms/" + encodeURIComponent(liveViewerRoomId) + ".json";
  try {
    var es = new EventSource(url);
    liveEventSource = es;

    es.onopen = function () {
      liveReconnectDelay = 3000;
      stopFallbackPolling();
    };

    es.addEventListener("put", function (ev) {
      if (!isLiveViewerMode) return;
      try {
        var msg = JSON.parse(ev.data);
        if (msg && msg.path === "/") {
          applyRemoteRoomData(msg.data);
        } else {
          fetchLiveRoomOnce();
        }
      } catch (e) {
        fetchLiveRoomOnce();
      }
    });

    es.addEventListener("patch", function () {
      if (!isLiveViewerMode) return;
      fetchLiveRoomOnce();
    });

    es.onerror = function () {
      try { es.close(); } catch (e) { }
      if (liveEventSource === es) liveEventSource = null;
      if (!isLiveViewerMode) return;
      startFallbackPolling();
      if (liveReconnectTimer) clearTimeout(liveReconnectTimer);
      var delay = liveReconnectDelay;
      liveReconnectDelay = Math.min(10000, Math.round(liveReconnectDelay * 1.6));
      liveReconnectTimer = setTimeout(function () {
        liveReconnectTimer = null;
        if (isLiveViewerMode && document.visibilityState === "visible") {
          connectLiveEventSource();
        }
      }, delay);
    };
  } catch (e) {
    startFallbackPolling();
  }
}

function disconnectLiveViewer() {
  stopFallbackPolling();
  if (liveReconnectTimer) {
    clearTimeout(liveReconnectTimer);
    liveReconnectTimer = null;
  }
  if (liveEventSource) {
    try { liveEventSource.close(); } catch (e) { }
    liveEventSource = null;
  }
}

function refreshLiveViewerNow() {
  if (!isLiveViewerMode) return;
  setLiveViewerStatus("새로고침 중...", false);
  fetchLiveRoomOnce();
  if (!liveEventSource || liveEventSource.readyState === 2) {
    connectLiveEventSource();
  }
  showToast("🔄 최신 점수를 불러왔습니다.", 1400);
}

function enterLiveViewerMode(roomId) {
  isLiveViewerMode = true;
  liveViewerRoomId = roomId;
  liveViewerHasLoadedOnce = false;
  liveViewerLocalTeeSet = false;
  if (typeof closeDrawRemindModal === "function") closeDrawRemindModal();
  applyLiveViewerUiChrome(true);
  showScorecardScreen();
  setLiveViewerStatus("연결 중...", false);
  roundState = createDefaultRoundState(DEFAULT_FALLBACK_COURSE_KEY);
  currentHole = 1;
  selectCourse(DEFAULT_FALLBACK_COURSE_KEY, false);
  fetchLiveRoomOnce();
  connectLiveEventSource();
}

function exitLiveViewerMode() {
  disconnectLiveViewer();
  isLiveViewerMode = false;
  liveViewerRoomId = "";
  liveViewerHasLoadedOnce = false;
  liveViewerLocalTeeSet = false;
  try {
    window.history.replaceState({}, "", window.location.pathname);
  } catch (e) { }
  applyLiveViewerUiChrome(false);
  var saved = loadActiveRoundFromStorage();
  bootNormalRound(saved);
  updateLiveShareButtonUi();
  showToast("⛳ 내 라운드 모드로 전환했습니다.", 1800);
}

/* ============================================================================
 * App Boot Initialization
 * ============================================================================ */
function isRoundFromAnotherDay(rs) {
  if (!rs || !rs.dateStr) return true;
  return String(rs.dateStr) !== getTodayDateStr();
}

function resetToFreshDayRound(showNotice) {
  if (livePushTimer) {
    clearTimeout(livePushTimer);
    livePushTimer = null;
  }
  if (typeof closeBuddyPickerModal === "function") closeBuddyPickerModal();
  try { localStorage.removeItem(ROUND_STORAGE_KEY); } catch (e) { }
  if (typeof closeBetResultPopup === "function") closeBetResultPopup();
  if (typeof closeBetKeypadModal === "function") closeBetKeypadModal();
  if (typeof closeHdcpKeypadModal === "function") closeHdcpKeypadModal();
  if (typeof closeSkinsKeypadModal === "function") closeSkinsKeypadModal();
  if (typeof closeNewRoundConfirmModal === "function") closeNewRoundConfirmModal();
  if (typeof closeRoundSetupModal === "function") closeRoundSetupModal(true);
  if (typeof closeScorecardModal === "function") closeScorecardModal();
  if (typeof closeDrawTubeModal === "function") closeDrawTubeModal();
  if (typeof closeMultPickerModal === "function") closeMultPickerModal();
  if (typeof closeDrawRemindModal === "function") closeDrawRemindModal();
  if (typeof closeCoursePickerModal === "function") closeCoursePickerModal();
  if (typeof closeLiveShareModal === "function") closeLiveShareModal();
  miniBoardMode = "score";
  var scoreBtn = document.getElementById("miniModeScoreBtn");
  var betBtn = document.getElementById("miniModeBetBtn");
  if (scoreBtn) scoreBtn.className = "mini-sc-mode-btn active";
  if (betBtn) betBtn.className = "mini-sc-mode-btn";

  roundState = createDefaultRoundState(DEFAULT_FALLBACK_COURSE_KEY);
  currentHole = 1;
  saveActiveRoundToStorage();
  updateLiveShareButtonUi();
  selectCourse(roundState.courseKey, false);
  showLandingScreen("start");
  detectNearestCourseByGps(false);
  if (showNotice) {
    showToast("🌅 날짜가 바뀌어 새 라운드로 초기화했습니다.", 2600);
  }
}

function checkAndResetIfNewDay() {
  if (isLiveViewerMode || !roundState) return false;
  if (isRoundFromAnotherDay(roundState)) {
    resetToFreshDayRound(true);
    return true;
  }
  return false;
}

function bootNormalRound(saved) {
  if (saved && !isRoundFromAnotherDay(saved)) {
    roundState = saved;
    ensureGameConfig(roundState);
    var resumingActive = hasAnyRoundInput(roundState);
    currentHole = resumingActive
      ? Math.max(1, Math.min(18, Number(roundState.currentHole) || 1))
      : 1;
    selectCourse(roundState.courseKey || DEFAULT_FALLBACK_COURSE_KEY, false);
    if (resumingActive) {
      showScorecardScreen();
      renderHole(currentHole, true);
    } else {
      showLandingScreen("start");
    }
    // Quietly fetch GPS in background so course picker can sort by distance
    if (navigator.geolocation) {
      navigator.geolocation.getCurrentPosition(
        function (pos) {
          userGpsPos = { lat: pos.coords.latitude, lon: pos.coords.longitude };
          updateTopCourseHeader();
        },
        function () { },
        { enableHighAccuracy: false, timeout: 6000, maximumAge: 300000 }
      );
    }
  } else {
    resetToFreshDayRound(!!saved);
  }
  updateLiveShareButtonUi();
}

function initRoundApp() {
  var urlRoomId = parseRoomIdFromUrl();
  var saved = loadActiveRoundFromStorage();
  var isOwnHostRoom = !!(urlRoomId && saved && !isRoundFromAnotherDay(saved) && saved.liveRoomId === urlRoomId && saved.liveHostKey);

  if (urlRoomId && !isOwnHostRoom) {
    enterLiveViewerMode(urlRoomId);
  } else {
    applyLiveViewerUiChrome(false);
    bootNormalRound(saved);
  }
  window.addEventListener("pageshow", function () {
    if (isLiveViewerMode) {
      fetchLiveRoomOnce();
      if (!liveEventSource || liveEventSource.readyState === 2) {
        connectLiveEventSource();
      }
    } else {
      checkAndResetIfNewDay();
    }
  });
  initPwaInstallSupport();
}

/* ============================================================================
 * One-Tap PWA Install Guide (Icon Preview + Location Tip) & Auto-Update Check
 * ============================================================================ */
var deferredPwaPrompt = null;
var lastUpdateCheckAt = 0;

function checkForAppUpdate() {
  if (typeof navigator !== "undefined" && navigator.onLine === false) return;
  if (typeof fetch !== "function") return;
  var now = Date.now();
  if (now - lastUpdateCheckAt < 30000) return;
  lastUpdateCheckAt = now;

  fetch("./index.html?_ts=" + now, { cache: "no-store" })
    .then(function (res) {
      if (!res || !res.ok) return null;
      return res.text();
    })
    .then(function (html) {
      if (!html) return;
      var m = html.match(/<meta\s+name=["']app-version["']\s+content=["']([^"']+)["']/i);
      if (!m || !m[1]) return;
      var serverVer = m[1].trim();
      if (serverVer && serverVer !== APP_BUILD_VERSION) {
        try {
          if (sessionStorage.getItem("golf_round_reloaded_ver") === serverVer) return;
          sessionStorage.setItem("golf_round_reloaded_ver", serverVer);
        } catch (e) { }
        showToast("🔄 새 버전으로 자동 업데이트합니다...", 1800);
        setTimeout(function () {
          window.location.reload();
        }, 500);
      }
    })
    .catch(function () { });
}

function isRunningStandalonePwa() {
  try {
    if (window.navigator && window.navigator.standalone === true) return true;
    if (window.matchMedia && window.matchMedia("(display-mode: standalone)").matches) return true;
  } catch (e) { }
  return false;
}

function isIosSafariBrowser() {
  var ua = (navigator.userAgent || "").toLowerCase();
  var isIos = /iphone|ipad|ipod/.test(ua);
  var isSafari = /safari/.test(ua) && !/crios|fxios|edgios|kakaotalk/.test(ua);
  return isIos && isSafari;
}

function showPwaInstallBar(labelText) {
  if (isRunningStandalonePwa()) return;
  var btn = document.getElementById("pwaInstallBtn");
  var txt = document.getElementById("pwaInstallBtnText");
  if (txt && labelText) txt.textContent = labelText;
  if (btn) btn.style.display = "inline-flex";
  var lBtn = document.getElementById("landingPwaInstallBtn");
  if (lBtn) lBtn.style.display = "inline-flex";
}

function dismissPwaInstallBar() {
  var btn = document.getElementById("pwaInstallBtn");
  if (btn) btn.style.display = "none";
  var lBtn = document.getElementById("landingPwaInstallBtn");
  if (lBtn) lBtn.style.display = "none";
}

function handlePwaInstallClick() {
  var modal = document.getElementById("pwaInstallGuideModal");
  var androidBox = document.getElementById("pwaGuideAndroidBox");
  var iosBox = document.getElementById("pwaGuideIosBox");
  var actionBtn = document.getElementById("pwaAndroidInstallActionBtn");
  var fallbackNote = document.getElementById("pwaAndroidFallbackNote");

  if (isIosSafariBrowser()) {
    if (androidBox) androidBox.style.display = "none";
    if (iosBox) iosBox.style.display = "block";
  } else {
    if (iosBox) iosBox.style.display = "none";
    if (androidBox) androidBox.style.display = "block";
    if (deferredPwaPrompt) {
      if (actionBtn) actionBtn.style.display = "block";
      if (fallbackNote) fallbackNote.style.display = "none";
    } else {
      if (actionBtn) actionBtn.style.display = "none";
      if (fallbackNote) fallbackNote.style.display = "block";
    }
  }
  if (modal) modal.style.display = "flex";
}

function triggerDeferredPwaInstall() {
  if (!deferredPwaPrompt) {
    handlePwaInstallClick();
    return;
  }
  deferredPwaPrompt.prompt();
  deferredPwaPrompt.userChoice.then(function (choice) {
    if (choice && choice.outcome === "accepted") {
      closePwaInstallModal();
      showToast("✅ 설치 완료! 앱 목록에서 Golf Mate 아이콘을 찾아보세요.", 4200);
    }
    deferredPwaPrompt = null;
  }).catch(function () {
    deferredPwaPrompt = null;
  });
}

function closePwaInstallModal() {
  var m = document.getElementById("pwaInstallGuideModal");
  if (m) m.style.display = "none";
}

function initPwaInstallSupport() {
  var swReg = null;
  if ("serviceWorker" in navigator) {
    navigator.serviceWorker.register("sw.js?v=" + APP_BUILD_VERSION, { updateViaCache: "none" })
      .then(function (reg) {
        swReg = reg;
        if (reg && typeof reg.update === "function") {
          reg.update().catch(function () { });
        }
      })
      .catch(function () { });
  }

  setTimeout(checkForAppUpdate, 1500);
  document.addEventListener("visibilitychange", function () {
    if (document.visibilityState === "visible") {
      if (isLiveViewerMode) {
        fetchLiveRoomOnce();
        if (!liveEventSource || liveEventSource.readyState === 2) {
          connectLiveEventSource();
        }
      } else {
        checkAndResetIfNewDay();
      }
      checkForAppUpdate();
      if (swReg && typeof swReg.update === "function") {
        swReg.update().catch(function () { });
      }
    } else if (!isLiveViewerMode && livePushTimer) {
      pushLiveRoomNow();
    }
  });

  if (isRunningStandalonePwa()) return;

  window.addEventListener("beforeinstallprompt", function (e) {
    e.preventDefault();
    deferredPwaPrompt = e;
    showPwaInstallBar("설치");
  });

  window.addEventListener("appinstalled", function () {
    deferredPwaPrompt = null;
    closePwaInstallModal();
  });

  showPwaInstallBar("설치");
}

/* ============================================================================
 * Golf Draw Tube ("뽑기통") — 5-Stick Draw (2 Red, 2 Green, 1 Black) & Order Draw
 * ============================================================================ */
var DT_SOUND_STORAGE_KEY = "golf_round_dt_sound_v1";
var dtAudioCtx = null;

function loadDrawTubeSoundPref() {
  try {
    var v = localStorage.getItem(DT_SOUND_STORAGE_KEY);
    if (v === "0") return false;
  } catch (e) { }
  return true;
}

var dtState = {
  timer: null,
  shaking: false,
  soundOn: loadDrawTubeSoundPref(),
  pendingResultHole: 0,
  pendingResult: null
};

function getDrawAudioCtx() {
  try {
    var AC = window.AudioContext || window.webkitAudioContext;
    if (!AC) return null;
    if (!dtAudioCtx) {
      dtAudioCtx = new AC();
    }
    if (dtAudioCtx.state === "suspended" && typeof dtAudioCtx.resume === "function") {
      dtAudioCtx.resume().catch(function () { });
    }
    return dtAudioCtx;
  } catch (e) {
    return null;
  }
}

function syncDrawTubeSoundBtn() {
  var btn = document.getElementById("dtSoundBtn");
  if (!btn) return;
  btn.textContent = dtState.soundOn ? "🔊" : "🔇";
  btn.title = dtState.soundOn ? "소리 끄기" : "소리 켜기";
}

function toggleDrawTubeSound() {
  dtState.soundOn = !dtState.soundOn;
  try {
    localStorage.setItem(DT_SOUND_STORAGE_KEY, dtState.soundOn ? "1" : "0");
  } catch (e) { }
  syncDrawTubeSoundBtn();
  if (dtState.soundOn) {
    playDrawRevealChime();
  }
}

// Synthesize plastic draw-stick clacking inside a hollow plastic cylinder
function playDrawTubeShakeSound() {
  if (!dtState.soundOn) return;
  var ctx = getDrawAudioCtx();
  if (!ctx) return;

  try {
    var sr = ctx.sampleRate;
    var bufLen = Math.floor(sr * 0.028);
    var noiseBuf = ctx.createBuffer(1, bufLen, sr);
    var data = noiseBuf.getChannelData(0);
    for (var k = 0; k < bufLen; k++) {
      var env = 1 - (k / bufLen);
      data[k] = (Math.random() * 2 - 1) * env * env;
    }

    // Cadence synchronized with left/right shake peaks across ~0.88s
    var offsets = [
      0.03, 0.075, 0.115,
      0.175, 0.21, 0.255,
      0.32, 0.365, 0.405,
      0.47, 0.515, 0.555,
      0.625, 0.67, 0.715,
      0.775, 0.82, 0.865
    ];
    var now = ctx.currentTime;

    offsets.forEach(function (off, idx) {
      var t = now + off + (Math.random() * 0.012);
      var intensity = idx < 13 ? (0.85 + Math.random() * 0.25) : (0.55 + Math.random() * 0.2);

      // 1) Crisp plastic tap (bandpass filtered noise burst)
      var src = ctx.createBufferSource();
      src.buffer = noiseBuf;
      var filter = ctx.createBiquadFilter();
      filter.type = "bandpass";
      filter.frequency.setValueAtTime(1800 + Math.random() * 1700, t);
      filter.Q.setValueAtTime(4.5, t);
      var ng = ctx.createGain();
      ng.gain.setValueAtTime(0.001, t);
      ng.gain.linearRampToValueAtTime(0.24 * intensity, t + 0.002);
      ng.gain.exponentialRampToValueAtTime(0.001, t + 0.025);
      src.connect(filter);
      filter.connect(ng);
      ng.connect(ctx.destination);
      src.start(t);
      src.stop(t + 0.028);

      // 2) Hollow plastic cylinder resonance ping
      var osc = ctx.createOscillator();
      osc.type = "triangle";
      var baseFreq = 860 + Math.random() * 780;
      osc.frequency.setValueAtTime(baseFreq, t);
      osc.frequency.exponentialRampToValueAtTime(baseFreq * 0.72, t + 0.026);
      var og = ctx.createGain();
      og.gain.setValueAtTime(0.001, t);
      og.gain.linearRampToValueAtTime(0.11 * intensity, t + 0.0015);
      og.gain.exponentialRampToValueAtTime(0.001, t + 0.026);
      osc.connect(og);
      og.connect(ctx.destination);
      osc.start(t);
      osc.stop(t + 0.029);
    });
  } catch (e) { }
}

function playDrawRevealChime() {
  if (!dtState.soundOn) return;
  var ctx = getDrawAudioCtx();
  if (!ctx) return;

  try {
    var now = ctx.currentTime;
    var notes = [
      { freq: 784.0, start: 0.0, dur: 0.14, vol: 0.13 },   // G5
      { freq: 1046.5, start: 0.09, dur: 0.22, vol: 0.15 }  // C6
    ];
    notes.forEach(function (n) {
      var osc = ctx.createOscillator();
      osc.type = "triangle";
      osc.frequency.setValueAtTime(n.freq, now + n.start);
      var g = ctx.createGain();
      g.gain.setValueAtTime(0.001, now + n.start);
      g.gain.linearRampToValueAtTime(n.vol, now + n.start + 0.012);
      g.gain.exponentialRampToValueAtTime(0.001, now + n.start + n.dur);
      osc.connect(g);
      g.connect(ctx.destination);
      osc.start(now + n.start);
      osc.stop(now + n.start + n.dur + 0.02);
    });
  } catch (e) { }
}

var DT_STICK_META = {
  red: { label: "빨강", dot: "🔴", fill: "#e03131" },
  green: { label: "녹색", dot: "🟢", fill: "#2f9e44" },
  black: { label: "검정", dot: "⚫", fill: "#1c1e21" }
};

function buildOrangeStickSvg(tipType, compact) {
  var meta = DT_STICK_META[tipType] || DT_STICK_META.red;
  var cls = compact ? "dt-stick-svg compact" : "dt-stick-svg";
  var w = compact ? 58 : 136;
  var h = compact ? 14 : 24;
  return '<svg class="' + cls + '" width="' + w + '" height="' + h + '" viewBox="0 0 136 24" fill="none" xmlns="http://www.w3.org/2000/svg" aria-hidden="true">' +
    // Rounded cylindrical orange body
    '<path d="M12 2.5 H127 C131.5 2.5, 134 6.5, 134 12 C134 17.5, 131.5 21.5, 127 21.5 H12 Z" fill="#ff7b00" stroke="#c2410c" stroke-width="1.2"/>' +
    // Top glossy highlight band along the orange shaft
    '<path d="M16 4.8 H126 C128.5 4.8, 130 6.2, 130.5 8 H16 Z" fill="#ffb347" opacity="0.72"/>' +
    // Bottom shading band along the orange shaft
    '<path d="M16 16.5 H130.5 C130 18.4, 128.5 19.7, 126 19.7 H16 Z" fill="#d9480f" opacity="0.65"/>' +
    // 3 subtle grip grooves near tip (matching the reference photo)
    '<line x1="25" y1="3.4" x2="25" y2="20.6" stroke="#c2410c" stroke-width="1.3" opacity="0.55"/>' +
    '<line x1="30" y1="3.4" x2="30" y2="20.6" stroke="#c2410c" stroke-width="1.3" opacity="0.55"/>' +
    '<line x1="35" y1="3.4" x2="35" y2="20.6" stroke="#c2410c" stroke-width="1.3" opacity="0.55"/>' +
    // Circular left end cap with orange rim
    '<ellipse cx="11.5" cy="12" rx="9" ry="9.5" fill="#ff922b" stroke="#c2410c" stroke-width="1.3"/>' +
    // Colored tip dot (red / green / black)
    '<ellipse cx="11.5" cy="12" rx="5.8" ry="6.2" fill="' + meta.fill + '"/>' +
    '<ellipse cx="9.8" cy="10" rx="1.6" ry="1.8" fill="rgba(255,255,255,0.28)"/>' +
    '</svg>';
}

function shuffleDrawArray(arr) {
  var copy = arr.slice();
  for (var i = copy.length - 1; i > 0; i--) {
    var j = Math.floor(Math.random() * (i + 1));
    var tmp = copy[i];
    copy[i] = copy[j];
    copy[j] = tmp;
  }
  return copy;
}

function getCurrentHoleSavedDraw() {
  if (!roundState) return null;
  var d = ensureHoleDraws(roundState)[currentHole - 1];
  return (Array.isArray(d) && d.length > 0) ? d : null;
}

function renderDrawTubeMarkup(names, drawnSticks) {
  var box = document.getElementById("dtResultBox");
  if (!box) return;

  var drawnCount = Math.min(names.length, drawnSticks.length);
  var groups = { red: [], green: [], black: [] };
  var remain = { red: 2, green: 2, black: 1 };
  for (var g0 = 0; g0 < drawnCount; g0++) {
    var t0 = drawnSticks[g0];
    if (!DT_STICK_META[t0]) continue;
    groups[t0].push(names[g0]);
    if (remain[t0] > 0) remain[t0]--;
  }
  var hasOtherColors = (groups.red.length + groups.green.length > 0);
  var jokerTeamColor = getDrawJokerTeamColor(drawnSticks.slice(0, drawnCount));
  var jokerJoinDot = (jokerTeamColor === "red") ? "🔴" : "🟢";

  var items = [];
  for (var i = 0; i < drawnCount; i++) {
    var tip = drawnSticks[i];
    if (!DT_STICK_META[tip]) continue;
    var effectiveTeam = (tip === "black") ? (hasOtherColors ? jokerTeamColor : "black") : tip;
    items.push({ idx: i, name: names[i], tip: tip, effectiveTeam: effectiveTeam });
  }

  var teamOrder = (items.length > 0 && items[0].effectiveTeam === "green")
    ? ["green", "red", "black"]
    : ["red", "green", "black"];

  var groupedByTeam = { red: [], green: [], black: [] };
  items.forEach(function (it) {
    if (groupedByTeam[it.effectiveTeam]) groupedByTeam[it.effectiveTeam].push(it);
  });

  var pars = (typeof getOfficialPars === "function") ? getOfficialPars() : [];
  var hIdx = Math.max(0, (Number(currentHole) || 1) - 1);
  var hPar = Number(pars[hIdx]) || 4;
  var cfg = (typeof ensureGameConfig === "function" && roundState) ? ensureGameConfig(roundState) : null;
  var jokerInfo = (cfg && JOKER_PRESETS[cfg.jokerPreset]) ? JOKER_PRESETS[cfg.jokerPreset] : JOKER_PRESETS.bogey;
  var jokerGross = Math.max(1, hPar + jokerInfo.diff);

  var rowsHtml = '<div class="dt-stick-list">';
  var prevTeam = "";
  teamOrder.forEach(function (teamKey) {
    var teamItems = groupedByTeam[teamKey];
    for (var ti = 0; ti < teamItems.length; ti++) {
      var item = teamItems[ti];
      var meta = DT_STICK_META[item.tip];
      var badgeTxt = meta.label;
      var rowCls = "dt-stick-row tip-" + item.tip;
      if (item.tip === "black" && hasOtherColors) {
        rowCls += " join-" + jokerTeamColor;
      }
      if (prevTeam && prevTeam !== item.effectiveTeam) {
        rowCls += " is-team-break";
      }
      prevTeam = item.effectiveTeam;
      var scoreHtml = "";
      if (roundState && Array.isArray(roundState.players) && roundState.players[item.idx] && Array.isArray(roundState.players[item.idx].scores)) {
        var rawSc = normalizeScoreVal(roundState.players[item.idx].scores[hIdx]);
        if (rawSc !== "") {
          if (item.tip === "black") {
            scoreHtml = '<span class="dt-stick-score">(' + (hPar + rawSc) + '→<b>' + jokerGross + '</b>)</span>';
          } else {
            scoreHtml = '<span class="dt-stick-score">(' + (hPar + rawSc) + ')</span>';
          }
        }
      }
      rowsHtml += '<div class="' + rowCls + '">' +
        '<span class="dt-stick-name-wrap"><span class="dt-stick-name">' + escapeHtmlText(item.name) + '</span>' + scoreHtml + '</span>' +
        buildOrangeStickSvg(item.tip, false) +
        '<span class="dt-stick-badge tip-' + item.tip + '">' + badgeTxt + '</span>' +
        '</div>';
    }
  });
  rowsHtml += '</div>';

  var summaryParts = [];
  teamOrder.forEach(function (teamKey) {
    var teamItems = groupedByTeam[teamKey];
    if (teamItems.length === 0) return;
    var memberLabels = teamItems.map(function (it) {
      return escapeHtmlText(it.name) + (it.tip === "black" ? "⚫" : "");
    });
    if (teamKey === "black") {
      summaryParts.push(DT_STICK_META.black.dot + " 검정(" + memberLabels.join(", ") + ")");
    } else {
      summaryParts.push(DT_STICK_META[teamKey].dot + " " + DT_STICK_META[teamKey].label + "(" + memberLabels.join(", ") + ")");
    }
  });
  var summaryHtml = '<div class="dt-stick-summary">' + summaryParts.join("  vs  ") + '</div>';

  var leftovers = [];
  ["red", "green", "black"].forEach(function (k) {
    for (var c = 0; c < remain[k]; c++) leftovers.push(k);
  });
  var leftoverHtml = "";
  if (leftovers.length > 0) {
    leftoverHtml = '<div class="dt-stick-leftover"><span>통에 남은 작대기:</span>' +
      leftovers.map(function (tipKey) {
        var lm = DT_STICK_META[tipKey];
        return '<span class="dt-leftover-item">' + buildOrangeStickSvg(tipKey, true) + '<span>' + lm.dot + ' ' + lm.label + '</span></span>';
      }).join("") +
      '</div>';
  }

  box.innerHTML = summaryHtml + rowsHtml + leftoverHtml;
}

function onDrawTubeTrigger() {
  if (!roundState || !Array.isArray(roundState.players) || roundState.players.length === 0) return;
  if (!isDrawTubeAllowed(roundState)) return;
  if (getEffectiveHoleDrawInfo(roundState, currentHole - 1).carried) return;
  if (dtState.shaking) return;
  if (getCurrentHoleSavedDraw()) {
    if (!confirm("이미 " + currentHole + "H 뽑기 결과가 있습니다. 다시 뽑을까요?")) return;
  }
  runDrawTubeShake();
}

function openDrawTubeModal() {
  if (!roundState || !Array.isArray(roundState.players) || roundState.players.length === 0) return;
  if (!isDrawTubeAllowed(roundState)) return;
  if (getEffectiveHoleDrawInfo(roundState, currentHole - 1).carried) return;
  if (dtState.timer) {
    clearTimeout(dtState.timer);
    dtState.timer = null;
  }
  dtState.shaking = false;
  var tube = document.getElementById("dtTubeSvg");
  if (tube) tube.classList.remove("shaking");

  var modal = document.getElementById("drawTubeModal");
  if (modal) modal.style.display = "flex";
  syncDrawTubeSoundBtn();

  var savedDraw = getCurrentHoleSavedDraw();
  var statusEl = document.getElementById("dtStatusText");
  var redrawBtn = document.getElementById("dtRedrawBtn");
  var box = document.getElementById("dtResultBox");
  if (savedDraw) {
    var names = roundState.players.map(function (p) { return p.name; });
    renderDrawTubeMarkup(names, savedDraw);
    var dtParSaved = Number(((typeof getOfficialPars === "function") ? getOfficialPars() : [])[currentHole - 1]) || 4;
    if (statusEl) statusEl.textContent = currentHole + "H (Par " + dtParSaved + ") 저장된 뽑기 결과입니다.";
    if (redrawBtn) redrawBtn.textContent = "🔄 다시 뽑기";
  } else {
    if (statusEl) statusEl.textContent = "뽑기통을 누르거나 아래 [뽑기] 버튼을 눌러 시작하세요";
    if (box) box.innerHTML = '<div class="dt-empty-msg">아직 ' + currentHole + 'H 뽑기를 하지 않았습니다.</div>';
    if (redrawBtn) redrawBtn.textContent = "뽑기";
  }
}

function closeDrawTubeModal() {
  if (dtState.timer) {
    clearTimeout(dtState.timer);
    dtState.timer = null;
  }
  dtState.shaking = false;
  var tube = document.getElementById("dtTubeSvg");
  if (tube) tube.classList.remove("shaking");
  var modal = document.getElementById("drawTubeModal");
  if (modal) modal.style.display = "none";
  if (dtState.pendingResultHole === currentHole && dtState.pendingResult) {
    var pendingRes = dtState.pendingResult;
    dtState.pendingResultHole = 0;
    dtState.pendingResult = null;
    openBetResultPopup(currentHole, pendingRes);
  }
}

function renderDrawTubeResults(names) {
  // Exact 5-stick pool: 2 red, 2 green, 1 black
  var stickPool = shuffleDrawArray(["red", "red", "green", "green", "black"]);
  var drawn = stickPool.slice(0, Math.min(names.length, stickPool.length));
  renderDrawTubeMarkup(names, drawn);

  if (!isLiveViewerMode && roundState) {
    ensureHoleDraws(roundState)[currentHole - 1] = drawn;
    var dCfg = ensureGameConfig(roundState);
    if (dCfg.mode === "team" && dCfg.teamType === "draw") {
      var drawRes = recalcGameBetsIfAuto();
      saveActiveRoundToStorage();
      renderHole(currentHole, false);
      if (drawRes && drawRes[currentHole - 1] && isFinalizedAutoResult(drawRes[currentHole - 1])) {
        dtState.pendingResultHole = currentHole;
        dtState.pendingResult = drawRes[currentHole - 1];
      } else {
        dtState.pendingResultHole = 0;
        dtState.pendingResult = null;
      }
    } else {
      saveActiveRoundToStorage();
    }
  }
}

function runDrawTubeShake() {
  if (!roundState || !Array.isArray(roundState.players)) return;
  if (dtState.timer) {
    clearTimeout(dtState.timer);
    dtState.timer = null;
  }
  dtState.shaking = true;
  dtState.pendingResultHole = 0;
  dtState.pendingResult = null;

  var tube = document.getElementById("dtTubeSvg");
  if (tube) {
    tube.classList.remove("shaking");
    void tube.offsetWidth; // Force reflow so repeated shakes replay animation
    tube.classList.add("shaking");
  }

  playDrawTubeShakeSound();

  try {
    if (navigator && typeof navigator.vibrate === "function") {
      navigator.vibrate([40, 40, 40, 40, 60]);
    }
  } catch (e) { }

  var statusEl = document.getElementById("dtStatusText");
  if (statusEl) statusEl.textContent = "뽑기통을 흔드는 중...";

  var box = document.getElementById("dtResultBox");
  if (box) box.innerHTML = '<div class="dt-empty-msg">잠시만요...</div>';

  dtState.timer = setTimeout(function () {
    dtState.timer = null;
    dtState.shaking = false;
    if (tube) tube.classList.remove("shaking");
    var names = roundState.players.map(function (p) { return p.name; });
    renderDrawTubeResults(names);
    playDrawRevealChime();
    var redrawBtn = document.getElementById("dtRedrawBtn");
    if (redrawBtn) redrawBtn.textContent = "🔄 다시 뽑기";
    var dtParReveal = Number(((typeof getOfficialPars === "function") ? getOfficialPars() : [])[currentHole - 1]) || 4;
    if (statusEl) statusEl.textContent = currentHole + "H (Par " + dtParReveal + ") 결과 공개! (다시 뽑으려면 통이나 [다시 뽑기]를 누르세요)";
  }, 950);
}

document.addEventListener("DOMContentLoaded", initRoundApp);
