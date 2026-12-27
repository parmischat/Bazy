const path = require('path');
const http = require('http');
const express = require('express');
const { Server } = require('socket.io');

const app = express();
const server = http.createServer(app);
const io = new Server(server, {
  cors: { origin: '*' },
  pingInterval: 10000,
  pingTimeout: 20000
});

const PORT = process.env.PORT || 3000;
app.use(express.static(path.join(__dirname, 'public')));

app.get('/health', (_req, res) => {
  res.json({ ok: true, rooms: rooms.size });
});

// Exact same level definitions as original game
const LV = [
  ['بیشه', 15, 2, 1.55],
  ['مه‌آباد', 19, 3, 1.75],
  ['مرداب', 23, 4, 1.95],
  ['قلب جنگل', 25, 5, 2.15],
  ['کابوس', 27, 6, 2.4]
];

const PLAYER_COLORS = [
  '#4fd8d0', '#f6c453', '#e07a9a', '#8ce99a',
  '#74c0fc', '#ffa94d', '#d0bfff', '#ff8787'
];

const ROOM_CHARS = 'ABCDEFGHJKLMNPQRSTUVWXYZ23456789';
const MAX_PLAYERS = 6;
const TICK_MS = 50; // 20 Hz simulation loop
const rooms = new Map();

function rnd(n) {
  return (Math.random() * n) | 0;
}

function makeCode() {
  let code = '';
  do {
    code = '';
    for (let i = 0; i < 4; i++) code += ROOM_CHARS[rnd(ROOM_CHARS.length)];
  } while (rooms.has(code));
  return code;
}

function sanitizeName(name) {
  const s = String(name || '').trim().replace(/\s+/g, ' ').slice(0, 16);
  return s || 'بازیکن';
}

function bfs(M, N, sx, sy) {
  const d = new Array(N * N).fill(-1);
  const start = sy * N + sx;
  if (start < 0 || start >= N * N) return d;
  d[start] = 0;
  const q = [start];
  for (let i = 0; i < q.length; i++) {
    const c = q[i];
    const x = c % N;
    const y = (c / N) | 0;
    const nexts = [];
    if (x + 1 < N) nexts.push(c + 1);
    if (x - 1 >= 0) nexts.push(c - 1);
    if (y + 1 < N) nexts.push(c + N);
    if (y - 1 >= 0) nexts.push(c - N);
    for (const n of nexts) {
      if (d[n] < 0 && M[n] !== 1 && M[n] !== 5 && M[n] !== 3) {
        d[n] = d[c] + 1;
        q.push(n);
      }
    }
  }
  return d;
}

function generateLevel(lv) {
  const N = LV[lv][1];
  const need = LV[lv][2];
  const M = new Array(N * N).fill(1);
  const s = [[1, 1]];
  M[N + 1] = 0;

  while (s.length) {
    const [x, y] = s[s.length - 1];
    const o = [[2, 0], [-2, 0], [0, 2], [0, -2]].filter(
      ([a, b]) => x + a > 0 && x + a < N - 1 && y + b > 0 && y + b < N - 1 && M[(y + b) * N + x + a] === 1
    );
    if (!o.length) {
      s.pop();
      continue;
    }
    const [a, b] = o[rnd(o.length)];
    M[(y + b / 2) * N + x + a / 2] = 0;
    M[(y + b) * N + x + a] = 0;
    s.push([x + a, y + b]);
  }

  for (let y = 1; y < N - 1; y++) {
    for (let x = 1; x < N - 1; x++) {
      if ((x + y) % 2 && Math.random() < 0.17) M[y * N + x] = 0;
    }
  }

  let doorCount = 0;
  for (let t = 0; t < 2000 && doorCount < N - 4; t++) {
    const i = (1 + rnd(N - 2)) * N + 1 + rnd(N - 2);
    if (M[i] || i < N * 4) continue;
    const h = M[i - 1] === 1 && M[i + 1] === 1;
    const v = M[i - N] === 1 && M[i + N] === 1;
    if (h !== v) {
      M[i] = 2;
      doorCount++;
    }
  }

  const d = bfs(M, N, 1, 1);
  const far = [];
  for (let i = 0; i < d.length; i++) {
    if (d[i] > 10 && M[i] === 0) far.push(i);
  }
  // Fallback if maze is small
  if (far.length < need + 1) {
    for (let i = 0; i < d.length; i++) {
      if (d[i] > 5 && M[i] === 0 && !far.includes(i)) far.push(i);
    }
  }

  const K = [];
  let keyId = 0;
  while (K.length < need && K.length < far.length) {
    const i = far[rnd(far.length)];
    if (!K.some((k) => k.i === i)) {
      K.push({ id: keyId++, i, x: (i % N) + 0.5, y: ((i / N) | 0) + 0.5, taken: false });
    }
  }

  for (let i = 0; i < N * N; i++) {
    if (M[i] === 1 && Math.random() < 0.1) M[i] = 5;
  }
  M[(N - 2) * N + N - 1] = 3;

  const eIdx = far.reduce((a, b) => (d[b] > d[a] ? b : a), far[0] || (N - 2) * N + N - 2);
  const E = {
    x: (eIdx % N) + 0.5,
    y: ((eIdx / N) | 0) + 0.5,
    a: 0,
    bash: 0,
    frozen: false,
    rage: 0,
    far_t: 0,
    next: 12,
    grace: 5
  };

  return { N, need, M, K, E, startAngle: M[N + 2] === 0 ? 0 : Math.PI / 2 };
}

function isOpenCell(room, x, y) {
  const ix = x | 0;
  const iy = y | 0;
  if (ix < 0 || iy < 0 || ix >= room.N || iy >= room.N) return false;
  const v = room.M[iy * room.N + ix];
  return v === 0 || v === 4;
}

function isFreePos(room, x, y) {
  return (
    isOpenCell(room, x - 0.2, y - 0.2) &&
    isOpenCell(room, x + 0.2, y - 0.2) &&
    isOpenCell(room, x - 0.2, y + 0.2) &&
    isOpenCell(room, x + 0.2, y + 0.2)
  );
}

function hasLineOfSight(room, ax, ay, bx, by) {
  const dx = bx - ax;
  const dy = by - ay;
  const n = Math.max(1, (Math.hypot(dx, dy) * 5) | 0);
  for (let i = 1; i < n; i++) {
    const ix = (ax + (dx * i) / n) | 0;
    const iy = (ay + (dy * i) / n) | 0;
    if (ix < 0 || iy < 0 || ix >= room.N || iy >= room.N) return false;
    const v = room.M[iy * room.N + ix];
    if (v && v !== 4) return false;
  }
  return true;
}

function serializeLobby(room) {
  const players = [];
  for (const p of room.players.values()) {
    players.push({
      id: p.id,
      name: p.name,
      color: p.color,
      role: p.role,
      isHost: p.id === room.hostId
    });
  }
  return {
    code: room.code,
    hostId: room.hostId,
    mode: room.mode,
    lv: room.lv,
    status: room.status,
    monsterPickId: room.monsterPickId,
    players
  };
}

function emitLobby(room) {
  io.to(room.code).emit('lobby', serializeLobby(room));
}

function emitState(room) {
  const players = [];
  for (const p of room.players.values()) {
    players.push({
      id: p.id,
      name: p.name,
      color: p.color,
      role: p.role,
      x: +p.x.toFixed(3),
      y: +p.y.toFixed(3),
      a: +p.a.toFixed(3),
      alive: p.alive,
      escaped: p.escaped,
      looking: p.looking
    });
  }
  io.to(room.code).emit('state', {
    t: Date.now(),
    keysFound: room.keysFound,
    need: room.need,
    E: {
      x: +room.E.x.toFixed(3),
      y: +room.E.y.toFixed(3),
      a: +room.E.a.toFixed(3),
      bash: +room.E.bash.toFixed(2),
      frozen: room.E.frozen,
      rage: +Math.max(0, room.E.rage).toFixed(2),
      grace: +Math.max(0, room.E.grace).toFixed(2)
    },
    monsterId: room.monsterId,
    players
  });
}

function stopLoop(room) {
  if (room.tickTimer) {
    clearInterval(room.tickTimer);
    room.tickTimer = null;
  }
}

function endMatch(room, winner, reason) {
  if (room.status !== 'playing') return;
  room.status = 'ended';
  stopLoop(room);

  const summary = [];
  for (const p of room.players.values()) {
    summary.push({
      id: p.id,
      name: p.name,
      role: p.role,
      alive: p.alive,
      escaped: p.escaped
    });
  }

  io.to(room.code).emit('matchEnd', {
    winner,
    reason,
    lv: room.lv,
    mode: room.mode,
    summary
  });
  emitLobby(room);
}

function checkEndConditions(room) {
  if (room.status !== 'playing') return;
  const survivors = [...room.players.values()].filter((p) => p.role === 'survivor');
  if (!survivors.length) {
    endMatch(room, 'monster', 'همه‌ی فراری‌ها از بازی خارج شدن.');
    return;
  }
  const aliveNotEscaped = survivors.filter((p) => p.alive && !p.escaped);
  const escapedCount = survivors.filter((p) => p.escaped).length;

  if (aliveNotEscaped.length === 0) {
    if (escapedCount > 0) {
      endMatch(room, 'survivors', `${escapedCount} نفر زنده فرار کردن!`);
    } else {
      endMatch(room, 'monster', 'هیولا همه‌ی فراری‌ها رو شکار کرد!');
    }
  }
}

function startMatch(room) {
  stopLoop(room);
  const gen = generateLevel(room.lv);
  room.N = gen.N;
  room.need = gen.need;
  room.M = gen.M;
  room.K = gen.K;
  room.E = gen.E;
  room.keysFound = 0;
  room.status = 'playing';
  room.lastTick = Date.now();

  const allPlayers = [...room.players.values()];
  // Assign monster in PvP mode (only if >= 2 players)
  if (room.mode === 'pvp' && allPlayers.length >= 2) {
    let chosen = null;
    if (room.monsterPickId && room.players.has(room.monsterPickId)) {
      chosen = room.monsterPickId;
    } else {
      chosen = allPlayers[rnd(allPlayers.length)].id;
    }
    room.monsterId = chosen;
  } else {
    room.monsterId = null;
  }

  let sIdx = 0;
  const offsets = [
    [0, 0], [0.16, 0.16], [-0.16, 0.16], [0.16, -0.16], [-0.16, -0.16], [0, 0.2]
  ];
  for (const p of allPlayers) {
    if (p.id === room.monsterId) {
      p.role = 'monster';
      p.x = room.E.x;
      p.y = room.E.y;
      p.a = 0;
    } else {
      p.role = 'survivor';
      const [ox, oy] = offsets[sIdx % offsets.length];
      p.x = isFreePos(room, 1.5 + ox, 1.5 + oy) ? 1.5 + ox : 1.5;
      p.y = isFreePos(room, 1.5 + ox, 1.5 + oy) ? 1.5 + oy : 1.5;
      p.a = gen.startAngle;
      sIdx++;
    }
    p.alive = true;
    p.escaped = false;
    p.looking = false;
  }

  // Send initial level snapshot to everyone
  for (const p of allPlayers) {
    io.to(p.id).emit('matchStart', {
      code: room.code,
      mode: room.mode,
      lv: room.lv,
      lvName: LV[room.lv][0],
      N: room.N,
      need: room.need,
      M: room.M,
      K: room.K.map((k) => ({ id: k.id, i: k.i, x: k.x, y: k.y, taken: k.taken })),
      E: { x: room.E.x, y: room.E.y, a: room.E.a, grace: room.E.grace },
      role: p.role,
      monsterId: room.monsterId,
      spawn: { x: p.x, y: p.y, a: p.a },
      players: allPlayers.map((q) => ({
        id: q.id,
        name: q.name,
        color: q.color,
        role: q.role,
        x: q.x,
        y: q.y,
        a: q.a,
        alive: q.alive,
        escaped: q.escaped
      }))
    });
  }

  room.tickTimer = setInterval(() => tickRoom(room), TICK_MS);
}

function tickRoom(room) {
  if (room.status !== 'playing') return;
  const now = Date.now();
  const dt = Math.min(0.1, (now - room.lastTick) / 1000);
  room.lastTick = now;

  const E = room.E;
  E.grace -= dt;
  E.rage = Math.max(0, E.rage - dt);

  const survivors = [...room.players.values()].filter(
    (p) => p.role === 'survivor' && p.alive && !p.escaped
  );

  // Check if ANY alive survivor is looking at the monster with line of sight
  let anyLooking = false;
  if (E.grace < 0) {
    for (const p of survivors) {
      if (!p.looking) continue;
      const dist = Math.hypot(E.x - p.x, E.y - p.y);
      if (dist < 8.5 && hasLineOfSight(room, p.x, p.y, E.x, E.y)) {
        anyLooking = true;
        break;
      }
    }
  }
  E.frozen = anyLooking;

  // Periodic scream in Co-op mode (or atmospheric cue in PvP)
  if (E.grace < 0 && !room.monsterId) {
    E.next -= dt;
    if (E.next < 0) {
      E.next = 11 + rnd(8) - room.lv;
      E.rage = 2.5;
      io.to(room.code).emit('event', { type: 'scream', x: E.x, y: E.y });
    }
  }

  // AI Monster logic (Co-op or fallback if PvP monster disconnected)
  if (E.grace < 0 && !room.monsterId && survivors.length > 0) {
    let target = survivors[0];
    let bestD = Infinity;
    for (const s of survivors) {
      const dd = Math.hypot(s.x - E.x, s.y - E.y);
      if (dd < bestD) {
        bestD = dd;
        target = s;
      }
    }

    const d = bfs(room.M, room.N, target.x | 0, target.y | 0);
    const i = ((E.y | 0) * room.N) + (E.x | 0);
    let n = i;
    const tx = i % room.N;
    const ty = (i / room.N) | 0;
    const neigh = [];
    if (tx + 1 < room.N) neigh.push(i + 1);
    if (tx - 1 >= 0) neigh.push(i - 1);
    if (ty + 1 < room.N) neigh.push(i + room.N);
    if (ty - 1 >= 0) neigh.push(i - room.N);
    for (const j of neigh) {
      if (d[j] >= 0 && (d[n] < 0 || d[j] < d[n])) n = j;
    }

    E.far_t = d[i] > 12 ? E.far_t + dt : 0;
    if (E.far_t > 6) {
      const c2 = [];
      for (let j = 0; j < d.length; j++) {
        if (d[j] >= 7 && d[j] <= 9 && room.M[j] === 0) c2.push(j);
      }
      if (c2.length) {
        const j = c2[rnd(c2.length)];
        E.x = (j % room.N) + 0.5;
        E.y = ((j / room.N) | 0) + 0.5;
        E.far_t = 0;
        io.to(room.code).emit('event', { type: 'teleport' });
      }
    } else {
      let X = (n % room.N) + 0.5;
      let Y = ((n / room.N) | 0) + 0.5;
      if (n === i) {
        X = target.x;
        Y = target.y;
      }

      if (!E.frozen) {
        if (room.M[n] === 2) {
          E.bash += dt;
          if (((E.bash * 3) | 0) !== (((E.bash - dt) * 3) | 0)) {
            io.to(room.code).emit('event', { type: 'doorBash', i: n, x: X, y: Y });
          }
          if (E.bash > 2.2 - room.lv * 0.3) {
            room.M[n] = 4;
            E.bash = 0;
            io.to(room.code).emit('door', { i: n, v: 4, broken: true });
          }
        } else {
          const dx = X - E.x;
          const dy = Y - E.y;
          const l = Math.hypot(dx, dy);
          const sp = (LV[room.lv][3] + room.keysFound * 0.1) * (E.rage > 0 ? 1.45 : 1) * 1.25;
          const st = Math.min(l, sp * dt);
          if (l > 0.001) {
            E.x += (dx / l) * st;
            E.y += (dy / l) * st;
            E.a = Math.atan2(dx, dy);
          }
        }
      }
    }
  }

  // Catch check (both AI and PvP monster)
  if (E.grace < 0) {
    const catchDist = room.monsterId ? 0.65 : 0.55;
    for (const s of survivors) {
      if (Math.hypot(E.x - s.x, E.y - s.y) < catchDist) {
        s.alive = false;
        s.looking = false;
        io.to(room.code).emit('playerCaught', { id: s.id, name: s.name });
      }
    }
    checkEndConditions(room);
  }

  if (room.status === 'playing') {
    emitState(room);
  }
}

io.on('connection', (socket) => {
  let currentRoomCode = null;

  function leaveCurrentRoom() {
    if (!currentRoomCode) return;
    const room = rooms.get(currentRoomCode);
    socket.leave(currentRoomCode);
    currentRoomCode = null;
    if (!room) return;

    const departing = room.players.get(socket.id);
    room.players.delete(socket.id);

    if (room.players.size === 0) {
      stopLoop(room);
      rooms.delete(room.code);
      return;
    }

    if (room.hostId === socket.id) {
      room.hostId = room.players.keys().next().value;
    }
    if (room.monsterPickId === socket.id) {
      room.monsterPickId = null;
    }
    if (room.monsterId === socket.id && room.status === 'playing') {
      // Seamless fallback to AI monster so the round continues
      room.monsterId = null;
      io.to(room.code).emit('event', { type: 'monsterLeft' });
    }
    if (departing && room.status === 'playing') {
      io.to(room.code).emit('event', { type: 'playerLeft', name: departing.name });
      checkEndConditions(room);
    }
    emitLobby(room);
  }

  socket.on('createRoom', ({ name }) => {
    leaveCurrentRoom();
    const code = makeCode();
    const room = {
      code,
      hostId: socket.id,
      mode: 'coop',
      lv: 0,
      status: 'lobby',
      monsterPickId: null,
      monsterId: null,
      players: new Map(),
      tickTimer: null,
      N: 15,
      need: 2,
      M: [],
      K: [],
      keysFound: 0,
      E: { x: 1, y: 1, a: 0, bash: 0, frozen: false, rage: 0, far_t: 0, next: 12, grace: 5 }
    };
    room.players.set(socket.id, {
      id: socket.id,
      name: sanitizeName(name),
      color: PLAYER_COLORS[0],
      role: 'survivor',
      x: 1.5,
      y: 1.5,
      a: 0,
      alive: true,
      escaped: false,
      looking: false
    });
    rooms.set(code, room);
    currentRoomCode = code;
    socket.join(code);
    socket.emit('joined', { code, selfId: socket.id });
    emitLobby(room);
  });

  socket.on('joinRoom', ({ code, name }) => {
    const cleanCode = String(code || '').trim().toUpperCase();
    const room = rooms.get(cleanCode);
    if (!room) {
      socket.emit('errMsg', 'اتاقی با این کد پیدا نشد.');
      return;
    }
    if (room.status === 'playing') {
      socket.emit('errMsg', 'این بازی در حال اجراست. صبر کن تموم بشه.');
      return;
    }
    if (room.players.size >= MAX_PLAYERS) {
      socket.emit('errMsg', 'ظرفیت این اتاق پر شده.');
      return;
    }
    leaveCurrentRoom();
    const color = PLAYER_COLORS[room.players.size % PLAYER_COLORS.length];
    room.players.set(socket.id, {
      id: socket.id,
      name: sanitizeName(name),
      color,
      role: 'survivor',
      x: 1.5,
      y: 1.5,
      a: 0,
      alive: true,
      escaped: false,
      looking: false
    });
    currentRoomCode = cleanCode;
    socket.join(cleanCode);
    socket.emit('joined', { code: cleanCode, selfId: socket.id });
    emitLobby(room);
  });

  socket.on('setSettings', ({ mode, lv, monsterPickId }) => {
    const room = rooms.get(currentRoomCode);
    if (!room || room.hostId !== socket.id || room.status === 'playing') return;
    if (mode === 'coop' || mode === 'pvp') room.mode = mode;
    if (typeof lv === 'number' && lv >= 0 && lv < LV.length) room.lv = lv | 0;
    if (monsterPickId !== undefined) {
      room.monsterPickId = monsterPickId && room.players.has(monsterPickId) ? monsterPickId : null;
    }
    emitLobby(room);
  });

  socket.on('startGame', () => {
    const room = rooms.get(currentRoomCode);
    if (!room || room.hostId !== socket.id || room.status === 'playing') return;
    if (room.mode === 'pvp' && room.players.size < 2) {
      socket.emit('errMsg', 'برای حالت «یک نفر هیولا» حداقل ۲ بازیکن لازمه.');
      return;
    }
    startMatch(room);
  });

  socket.on('backToLobby', () => {
    const room = rooms.get(currentRoomCode);
    if (!room || room.hostId !== socket.id) return;
    stopLoop(room);
    room.status = 'lobby';
    room.monsterId = null;
    for (const p of room.players.values()) {
      p.role = 'survivor';
      p.alive = true;
      p.escaped = false;
      p.looking = false;
    }
    io.to(room.code).emit('lobbyReturn');
    emitLobby(room);
  });

  socket.on('nextLevel', () => {
    const room = rooms.get(currentRoomCode);
    if (!room || room.hostId !== socket.id) return;
    if (room.lv < LV.length - 1) room.lv++;
    if (room.mode === 'pvp' && room.players.size < 2) {
      room.mode = 'coop';
    }
    startMatch(room);
  });

  socket.on('input', (data) => {
    const room = rooms.get(currentRoomCode);
    if (!room || room.status !== 'playing') return;
    const p = room.players.get(socket.id);
    if (!p || !p.alive || p.escaped) return;

    const x = Number(data.x);
    const y = Number(data.y);
    const a = Number(data.a);
    if (!Number.isFinite(x) || !Number.isFinite(y) || !Number.isFinite(a)) return;

    if (p.role === 'monster' && room.monsterId === socket.id) {
      // Allow rotation even when frozen, block position when frozen or during grace
      p.a = a;
      if (!room.E.frozen && room.E.grace < 0 && isFreePos(room, x, y)) {
        const step = Math.hypot(x - room.E.x, y - room.E.y);
        if (step < 1.2) {
          room.E.x = x;
          room.E.y = y;
          p.x = x;
          p.y = y;
          room.E.a = a;
        }
      }
      return;
    }

    // Survivor input
    if (isFreePos(room, x, y)) {
      const step = Math.hypot(x - p.x, y - p.y);
      if (step < 1.5) {
        p.x = x;
        p.y = y;
      }
    }
    p.a = a;
    p.looking = Boolean(data.looking);

    // Check key pickup
    for (const k of room.K) {
      if (!k.taken && Math.hypot(k.x - p.x, k.y - p.y) < 0.55) {
        k.taken = true;
        room.keysFound++;
        room.E.rage = 3;
        io.to(room.code).emit('keyTaken', {
          id: k.id,
          by: p.name,
          keysFound: room.keysFound,
          need: room.need
        });
      }
    }
  });

  socket.on('doorAction', ({ x, y }) => {
    const room = rooms.get(currentRoomCode);
    if (!room || room.status !== 'playing') return;
    const p = room.players.get(socket.id);
    if (!p || !p.alive || p.escaped) return;
    const ix = x | 0;
    const iy = y | 0;
    if (ix < 0 || iy < 0 || ix >= room.N || iy >= room.N) return;
    if (Math.hypot(ix + 0.5 - p.x, iy + 0.5 - p.y) > 2.2) return;

    const i = iy * room.N + ix;
    const v = room.M[i];

    // Monster player bashes closed doors open
    if (p.role === 'monster') {
      if (v === 2) {
        room.M[i] = 4;
        io.to(room.code).emit('door', { i, v: 4, broken: true });
      }
      return;
    }

    if (v === 2) {
      room.M[i] = 4;
      io.to(room.code).emit('door', { i, v: 4, broken: false });
    } else if (v === 4) {
      const blockedByPlayer = [...room.players.values()].some(
        (q) => q.alive && !q.escaped && (q.x | 0) === ix && (q.y | 0) === iy
      );
      const blockedByMonster = (room.E.x | 0) === ix && (room.E.y | 0) === iy;
      if (!blockedByPlayer && !blockedByMonster) {
        room.M[i] = 2;
        io.to(room.code).emit('door', { i, v: 2, broken: false });
      }
    } else if (v === 3) {
      if (room.keysFound >= room.need) {
        p.escaped = true;
        p.looking = false;
        io.to(room.code).emit('playerEscaped', { id: p.id, name: p.name });
        checkEndConditions(room);
      } else {
        socket.emit('hint', 'قفله! ' + (room.need - room.keysFound) + ' کلید دیگه لازمه');
      }
    }
  });

  socket.on('monsterScream', () => {
    const room = rooms.get(currentRoomCode);
    if (!room || room.status !== 'playing' || room.monsterId !== socket.id) return;
    if (room.E.grace >= 0 || room.E.rage > 0) return;
    room.E.rage = 2.5;
    io.to(room.code).emit('event', { type: 'scream', x: room.E.x, y: room.E.y });
  });

  socket.on('leaveRoom', leaveCurrentRoom);
  socket.on('disconnect', leaveCurrentRoom);
});

server.listen(PORT, () => {
  console.log(`Dalan Siah multiplayer server listening on http://localhost:${PORT}`);
});
