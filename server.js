var express = require('express');
var http = require('http');
var WebSocket = require('ws');
var path = require('path');

var app = express();
app.use(express.static(path.join(__dirname, 'public')));

var server = http.createServer(app);
var wss = new WebSocket.Server({ server: server });

// ── AYARLAR ──────────────────────────────────────────
var MAP_W = 1400, MAP_H = 1000;
var HQ = { x: 450, y: 260, w: 500, h: 400 };
var ROOMS = [
  { label: 'A', x: HQ.x + 40, y: HQ.y + 60, w: 130, h: 120 },
  { label: 'B', x: HQ.x + HQ.w / 2 - 65, y: HQ.y + 60, w: 130, h: 120 },
  { label: 'C', x: HQ.x + HQ.w - 170, y: HQ.y + 60, w: 130, h: 120 },
];
var MAX_DEFENDERS = 7, MAX_ATTACKERS = 5;
var TICK_RATE = 20;
var TICK_MS = 1000 / TICK_RATE;
var ROUND_SECONDS = 150;
var PLANT_TICKS = 4 * TICK_RATE;
var DEFUSE_TICKS = 6 * TICK_RATE;
var BOMB_TICKS = 40 * TICK_RATE;

var players = {};
var nextId = 1;

var game = {
  tick: 0,
  phase: 'waiting',
  mode: 'c4',
  roundTimer: ROUND_SECONDS * TICK_RATE,
  bomb: { planted: false, site: null, timer: 0 },
  planting: null,
  defusing: null,
  hackState: {},
  winner: null,
  winReason: null,
};

function findRoom(label) {
  for (var i = 0; i < ROOMS.length; i++) { if (ROOMS[i].label === label) return ROOMS[i]; }
  return null;
}

function freshHackState() {
  var s = {};
  for (var i = 0; i < ROOMS.length; i++) {
    s[ROOMS[i].label] = { hacked: false, workerId: null, workType: null, progress: 0 };
  }
  return s;
}
game.hackState = freshHackState();

function clamp(v, a, b) { return Math.max(a, Math.min(b, v)); }

function teamCounts() {
  var d = 0, a = 0;
  for (var id in players) {
    if (players[id].team === 'defender') d++;
    else if (players[id].team === 'attacker') a++;
  }
  return { d: d, a: a };
}

function spawnPos(team) {
  var defSpots = [
    [HQ.x + 80, HQ.y + 220], [HQ.x + 180, HQ.y + 220], [HQ.x + 280, HQ.y + 220],
    [HQ.x + 380, HQ.y + 220], [HQ.x + 130, HQ.y + 320], [HQ.x + 330, HQ.y + 320], [HQ.x + 230, HQ.y + 350]
  ];
  var attSpots = [
    [HQ.x - 100, HQ.y - 80], [HQ.x - 60, HQ.y - 120], [HQ.x - 140, HQ.y - 40],
    [HQ.x - 40, HQ.y - 160], [HQ.x - 180, HQ.y - 100]
  ];
  var arr = team === 'defender' ? defSpots : attSpots;
  var i = Math.floor(Math.random() * arr.length);
  return { x: arr[i][0], y: arr[i][1] };
}

function createPlayer(ws, name, team) {
  var id = 'p' + (nextId++);
  var pos = spawnPos(team);
  players[id] = {
    id: id, ws: ws, name: (name || 'Oyuncu').toString().slice(0, 14), team: team,
    x: pos.x, y: pos.y, angle: 0, hp: 100, alive: true,
    lastShotTick: -999, kills: 0,
  };
  return players[id];
}

function inRoom(x, y, room) {
  return x > room.x && x < room.x + room.w && y > room.y && y < room.y + room.h;
}

function handleShoot(shooter, angle) {
  if (game.tick - shooter.lastShotTick < 6) return;
  shooter.lastShotTick = game.tick;

  var bestTarget = null, bestDist = 320;
  for (var id in players) {
    var t = players[id];
    if (t === shooter || !t.alive || t.team === shooter.team) continue;
    var dx = t.x - shooter.x, dy = t.y - shooter.y;
    var dist = Math.sqrt(dx * dx + dy * dy);
    if (dist > 320) continue;
    var targetAngle = Math.atan2(dy, dx);
    var diff = Math.abs(((targetAngle - angle) + Math.PI * 3) % (Math.PI * 2) - Math.PI);
    if (diff < 0.24 && dist < bestDist) { bestDist = dist; bestTarget = t; }
  }
  if (bestTarget) {
    bestTarget.hp -= 26;
    if (bestTarget.hp <= 0) {
      bestTarget.hp = 0; bestTarget.alive = false; shooter.kills++;
      broadcastEvent({ t: 'kill', shooterId: shooter.id, targetId: bestTarget.id });
      checkRoundEnd();
    } else {
      broadcastEvent({ t: 'hit', targetId: bestTarget.id, hp: bestTarget.hp });
    }
  }
}

function handleKnife(attacker) {
  for (var id in players) {
    var t = players[id];
    if (t === attacker || !t.alive || t.team === attacker.team) continue;
    var d = Math.sqrt((t.x - attacker.x) * (t.x - attacker.x) + (t.y - attacker.y) * (t.y - attacker.y));
    if (d < 50) {
      t.hp = 0; t.alive = false; attacker.kills++;
      broadcastEvent({ t: 'kill', shooterId: attacker.id, targetId: t.id, melee: true });
      checkRoundEnd();
      break;
    }
  }
}

function handlePlant(attacker, siteLabel) {
  if (game.bomb.planted) return;
  var room = null;
  for (var i = 0; i < ROOMS.length; i++) { if (ROOMS[i].label === siteLabel) { room = ROOMS[i]; break; } }
  if (!room || !inRoom(attacker.x, attacker.y, room)) { game.planting = null; return; }

  if (game.planting && game.planting.id === attacker.id && game.planting.site === siteLabel) {
    game.planting.progress++;
    if (game.planting.progress >= PLANT_TICKS) {
      game.bomb.planted = true;
      game.bomb.site = siteLabel;
      game.bomb.timer = BOMB_TICKS;
      game.planting = null;
      broadcastEvent({ t: 'planted', site: siteLabel, by: attacker.name });
    }
  } else {
    game.planting = { id: attacker.id, site: siteLabel, progress: 1 };
  }
}

function handleDefuse(defender) {
  if (!game.bomb.planted) return;
  var room = null;
  for (var i = 0; i < ROOMS.length; i++) { if (ROOMS[i].label === game.bomb.site) { room = ROOMS[i]; break; } }
  if (!room || !inRoom(defender.x, defender.y, room)) { game.defusing = null; return; }

  if (game.defusing && game.defusing.id === defender.id) {
    game.defusing.progress++;
    if (game.defusing.progress >= DEFUSE_TICKS) {
      game.bomb.planted = false;
      game.defusing = null;
      endRound('defender', 'defuse');
    }
  } else {
    game.defusing = { id: defender.id, progress: 1 };
  }
}

function handleHack(attacker, siteLabel) {
  var room = findRoom(siteLabel);
  if (!room || !inRoom(attacker.x, attacker.y, room)) return;
  var hs = game.hackState[siteLabel];
  if (!hs || hs.hacked) return;

  if (hs.workerId === attacker.id && hs.workType === 'hack') {
    hs.progress++;
    if (hs.progress >= PLANT_TICKS) {
      hs.hacked = true;
      hs.workerId = null; hs.workType = null; hs.progress = 0;
      broadcastEvent({ t: 'hacked', site: siteLabel, by: attacker.name });
      checkHackWin();
    }
  } else {
    hs.workerId = attacker.id; hs.workType = 'hack'; hs.progress = 1;
  }
}

function handleRepair(defender, siteLabel) {
  var room = findRoom(siteLabel);
  if (!room || !inRoom(defender.x, defender.y, room)) return;
  var hs = game.hackState[siteLabel];
  if (!hs || !hs.hacked) return;

  if (hs.workerId === defender.id && hs.workType === 'repair') {
    hs.progress++;
    if (hs.progress >= DEFUSE_TICKS) {
      hs.hacked = false;
      hs.workerId = null; hs.workType = null; hs.progress = 0;
      broadcastEvent({ t: 'repaired', site: siteLabel, by: defender.name });
    }
  } else {
    hs.workerId = defender.id; hs.workType = 'repair'; hs.progress = 1;
  }
}

function checkHackWin() {
  var all = true;
  for (var i = 0; i < ROOMS.length; i++) {
    if (!game.hackState[ROOMS[i].label].hacked) { all = false; break; }
  }
  if (all) endRound('attacker', 'hacked');
}

function mapHackStateForClient() {
  var out = {};
  for (var label in game.hackState) {
    var hs = game.hackState[label];
    var maxTicks = hs.workType === 'repair' ? DEFUSE_TICKS : PLANT_TICKS;
    out[label] = {
      hacked: hs.hacked,
      workerId: hs.workerId,
      workType: hs.workType,
      progress01: hs.workerId ? Math.min(1, hs.progress / maxTicks) : 0
    };
  }
  return out;
}

function startRound() {
  game.phase = 'active';
  game.roundTimer = ROUND_SECONDS * TICK_RATE;
  game.bomb = { planted: false, site: null, timer: 0 };
  game.planting = null; game.defusing = null;
  game.hackState = freshHackState();
  game.winner = null; game.winReason = null;
  for (var id in players) {
    var p = players[id];
    var pos = spawnPos(p.team);
    p.x = pos.x; p.y = pos.y; p.hp = 100; p.alive = true;
  }
  broadcastEvent({ t: 'roundstart' });
}

function maybeStartRound() {
  if (game.phase !== 'waiting') return;
  var c = teamCounts();
  if (c.d >= 1 && c.a >= 1) startRound();
}

function endRound(winner, reason) {
  if (game.phase !== 'active') return;
  game.phase = 'roundend';
  game.winner = winner; game.winReason = reason;
  broadcastEvent({ t: 'roundend', winner: winner, reason: reason });
  setTimeout(function () {
    game.phase = 'waiting';
    maybeStartRound();
  }, 6000);
}

function checkRoundEnd() {
  if (game.phase !== 'active') return;
  var c = { d: 0, a: 0, dAlive: 0, aAlive: 0 };
  for (var id in players) {
    var p = players[id];
    if (p.team === 'defender') { c.d++; if (p.alive) c.dAlive++; }
    else if (p.team === 'attacker') { c.a++; if (p.alive) c.aAlive++; }
  }
  var bombBlocksEnd = game.mode === 'c4' && game.bomb.planted;
  if (c.a > 0 && c.aAlive === 0 && !bombBlocksEnd) { endRound('defender', 'eliminated'); return; }
  if (c.d > 0 && c.dAlive === 0) { endRound('attacker', 'eliminated'); return; }
}

function broadcastState() {
  var snapshot = {
    t: 'state',
    phase: game.phase,
    mode: game.mode,
    roundTimer: Math.max(0, Math.ceil(game.roundTimer / TICK_RATE)),
    bomb: { planted: game.bomb.planted, site: game.bomb.site, timer: game.bomb.planted ? Math.max(0, Math.ceil(game.bomb.timer / TICK_RATE)) : 0 },
    planting: game.planting ? { progress: Math.min(1, game.planting.progress / PLANT_TICKS), site: game.planting.site } : null,
    defusing: game.defusing ? { progress: Math.min(1, game.defusing.progress / DEFUSE_TICKS) } : null,
    hackState: game.mode === 'hack' ? mapHackStateForClient() : null,
    players: Object.keys(players).map(function (id) {
      var p = players[id];
      return { id: p.id, name: p.name, team: p.team, x: p.x, y: p.y, angle: p.angle, hp: p.hp, alive: p.alive, kills: p.kills };
    }),
    winner: game.winner, winReason: game.winReason,
  };
  var data = JSON.stringify(snapshot);
  for (var id in players) {
    if (players[id].ws.readyState === WebSocket.OPEN) players[id].ws.send(data);
  }
}

function broadcastEvent(ev) {
  var data = JSON.stringify(ev);
  for (var id in players) {
    if (players[id].ws.readyState === WebSocket.OPEN) players[id].ws.send(data);
  }
}

var allSockets = [];
function broadcastToAll(ev) {
  var data = JSON.stringify(ev);
  for (var i = 0; i < allSockets.length; i++) {
    if (allSockets[i].readyState === WebSocket.OPEN) allSockets[i].send(data);
  }
}

function broadcastLobby() {
  var c = teamCounts();
  broadcastEvent({ t: 'lobby', defenders: c.d, attackers: c.a, maxD: MAX_DEFENDERS, maxA: MAX_ATTACKERS });
}

wss.on('connection', function (ws) {
  var player = null;
  allSockets.push(ws);
  ws.send(JSON.stringify({ t: 'hello', mode: game.mode }));

  ws.on('message', function (raw) {
    var msg;
    try { msg = JSON.parse(raw); } catch (e) { return; }

    if (msg.t === 'setmode') {
      if (game.phase === 'waiting' && (msg.mode === 'c4' || msg.mode === 'hack')) {
        game.mode = msg.mode;
        broadcastToAll({ t: 'modeset', mode: game.mode });
      }
      return;
    }

    if (msg.t === 'join') {
      if (player) return;
      var c = teamCounts();
      var team = msg.team;
      if (team === 'defender' && c.d >= MAX_DEFENDERS) team = 'attacker';
      if (team === 'attacker' && c.a >= MAX_ATTACKERS) team = 'defender';
      if (!team) team = (c.d <= c.a) ? 'defender' : 'attacker';
      var c2 = teamCounts();
      if ((team === 'defender' && c2.d >= MAX_DEFENDERS) || (team === 'attacker' && c2.a >= MAX_ATTACKERS)) {
        ws.send(JSON.stringify({ t: 'full' }));
        return;
      }
      player = createPlayer(ws, msg.name, team);
      ws.send(JSON.stringify({
        t: 'joined', id: player.id, team: player.team, mode: game.mode,
        map: { w: MAP_W, h: MAP_H, hq: HQ, rooms: ROOMS.map(function (r) { return { label: r.label, x: r.x, y: r.y, w: r.w, h: r.h }; }) }
      }));
      broadcastLobby();
      maybeStartRound();
      return;
    }

    if (!player) return;

    if (msg.t === 'move') {
      if (!player.alive) return;
      player.x = clamp(Number(msg.x) || player.x, 0, MAP_W);
      player.y = clamp(Number(msg.y) || player.y, 0, MAP_H);
      player.angle = Number(msg.angle) || 0;
    } else if (msg.t === 'shoot') {
      if (!player.alive || game.phase !== 'active') return;
      handleShoot(player, Number(msg.angle) || 0);
    } else if (msg.t === 'plant') {
      if (!player.alive || player.team !== 'attacker' || game.phase !== 'active' || game.mode !== 'c4') return;
      handlePlant(player, msg.site);
    } else if (msg.t === 'defuse') {
      if (!player.alive || player.team !== 'defender' || game.phase !== 'active' || game.mode !== 'c4') return;
      handleDefuse(player);
    } else if (msg.t === 'hack') {
      if (!player.alive || player.team !== 'attacker' || game.phase !== 'active' || game.mode !== 'hack') return;
      handleHack(player, msg.site);
    } else if (msg.t === 'repair') {
      if (!player.alive || player.team !== 'defender' || game.phase !== 'active' || game.mode !== 'hack') return;
      handleRepair(player, msg.site);
    } else if (msg.t === 'knife') {
      if (!player.alive || game.phase !== 'active') return;
      handleKnife(player);
    }
  });

  ws.on('close', function () {
    var idx = allSockets.indexOf(ws);
    if (idx >= 0) allSockets.splice(idx, 1);
    if (player) {
      delete players[player.id];
      broadcastLobby();
      checkRoundEnd();
    }
  });
});

setInterval(function () {
  game.tick++;
  if (game.phase === 'active') {
    game.roundTimer--;
    if (game.roundTimer <= 0 && !game.bomb.planted) endRound('defender', 'time');
    if (game.bomb.planted) {
      game.bomb.timer--;
      if (game.bomb.timer <= 0) endRound('attacker', 'explode');
    }
  }
  broadcastState();
}, TICK_MS);

var PORT = process.env.PORT || 3000;
server.listen(PORT, function () {
  console.log('Stealth Mission multiplayer sunucusu ' + PORT + ' portunda calisiyor');
});
