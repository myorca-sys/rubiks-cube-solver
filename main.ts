// A two-phase Rubik's Cube solver for make.fun's "Build the best Rubik's Cube solver" bounty.
//
// The cube is read as Kociemba's 54-letter facelet string, turned into cubie coordinates
// (corner/edge permutation and orientation), and solved by Herbert Kociemba's two-phase
// algorithm: phase 1 brings the cube into the subgroup <U, D, R2, F2, L2, B2> with an
// iterative-deepening A* over the twist, flip and slice coordinates, phase 2 finishes the
// cube inside that subgroup over the corner, U/D-edge and slice permutations. Both searches
// prune with breadth-first distance tables built once at start-up.
//
// The driver deepens phase 1 one move at a time and keeps every solution it lands, lowering
// the length cap as it goes, so the answer gets shorter the longer the search runs.
//
// Everything is deterministic: searches stop on a node count, never on the clock, and the
// program reads nothing but /input and writes nothing but /output, so two runs of the same
// set produce byte-identical answers.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const IN = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

/** Search work per cube, in nodes. 10 cubes stay well inside the set's 60 s wall. */
const NODES_PER_CUBE = 20000000;
/** One retry at twice the work, in case a cube needs the fallback. */
const FALLBACK_FACTOR = 3;

// ---------------------------------------------------------------- geometry
// Each facelet is a unit point on the cube surface plus its outward normal, both in
// {-1,0,1}^3. A clockwise quarter turn of a face is the rotation of that point, so the
// six turns can be derived instead of typed out.
const PT = new Int8Array(54 * 3);
const NM = new Int8Array(54 * 3);
const put = (f, r, c, x, y, z, nx, ny, nz) => {
  const i = f * 9 + r * 3 + c;
  PT[i * 3] = x; PT[i * 3 + 1] = y; PT[i * 3 + 2] = z;
  NM[i * 3] = nx; NM[i * 3 + 1] = ny; NM[i * 3 + 2] = nz;
};
for (let r = 0; r < 3; r++) for (let c = 0; c < 3; c++) {
  put(0, r, c, c - 1, 1, r - 1, 0, 1, 0);      // U
  put(1, r, c, 1, 1 - r, 1 - c, 1, 0, 0);      // R
  put(2, r, c, c - 1, 1 - r, 1, 0, 0, 1);      // F
  put(3, r, c, c - 1, -1, 1 - r, 0, -1, 0);    // D
  put(4, r, c, -1, 1 - r, c - 1, -1, 0, 0);    // L
  put(5, r, c, 1 - c, 1 - r, -1, 0, 0, -1);    // B
}
const key = (x, y, z) => ((x + 1) * 3 + (y + 1)) * 3 + (z + 1);
const slot = new Int16Array(54 * 54).fill(-1);
for (let i = 0; i < 54; i++) {
  slot[key(PT[i * 3], PT[i * 3 + 1], PT[i * 3 + 2]) * 27 +
       key(NM[i * 3], NM[i * 3 + 1], NM[i * 3 + 2])] = i;
}

// Clockwise quarter turn of each face, seen from outside.
const ROT = [
  (x, y, z) => [-z, y, x],   // U
  (x, y, z) => [x, z, -y],   // R
  (x, y, z) => [y, -x, z],   // F
  (x, y, z) => [z, y, -x],   // D
  (x, y, z) => [x, -z, y],   // L
  (x, y, z) => [-y, x, z],   // B
];
const FACE_AXIS = [1, 0, 2, 1, 0, 2];   // U, R, F, D, L, B
const FACE_SIDE = [1, 1, 1, -1, -1, -1];
const TURN = [];
for (let f = 0; f < 6; f++) {
  const p = new Uint8Array(54);
  const ax = FACE_AXIS[f], side = FACE_SIDE[f];
  for (let i = 0; i < 54; i++) {
    if (PT[i * 3 + ax] !== side) { p[i] = i; continue; }   // not on this layer
    const [x, y, z] = ROT[f](PT[i * 3], PT[i * 3 + 1], PT[i * 3 + 2]);
    const [nx, ny, nz] = ROT[f](NM[i * 3], NM[i * 3 + 1], NM[i * 3 + 2]);
    const j = slot[key(x, y, z) * 27 + key(nx, ny, nz)];
    if (j < 0) throw new Error('bad rotation');
    p[i] = j;
  }
  TURN.push(p);
}
const turn = (fl, f) => {
  const p = TURN[f], o = new Uint8Array(54);
  for (let i = 0; i < 54; i++) o[p[i]] = fl[i];
  return o;
};

// ---------------------------------------------------------------- cubies
// Facelets of each corner (URF, UFL, ULB, UBR, DFR, DLF, DBL, DRB) and edge (UR, UF, UL,
// UB, DR, DF, DL, DB, FR, FL, BL, BR), in the order the checker reads them.
const C8 = [[8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
            [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51]];
const E12 = [[5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25],
             [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14]];
const faceOf = (i) => (i / 9) | 0;
const CC = C8.map((t) => t.map(faceOf));
const EC = E12.map((t) => t.map(faceOf));

const fromFacelets = (fl) => {
  const s = { cp: new Uint8Array(8), co: new Uint8Array(8), ep: new Uint8Array(12), eo: new Uint8Array(12) };
  const seenC = new Uint8Array(8), seenE = new Uint8Array(12);
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    for (; ori < 3; ori++) {
      const c = fl[C8[i][ori]];
      if (c === 0 || c === 3) break;          // a corner shows one U or D sticker
    }
    if (ori === 3) throw new Error('corner has no U/D sticker');
    const c1 = fl[C8[i][(ori + 1) % 3]];
    const c2 = fl[C8[i][(ori + 2) % 3]];
    let j = -1;
    for (let k = 0; k < 8; k++) if (CC[k][1] === c1 && CC[k][2] === c2) { j = k; break; }
    if (j < 0) throw new Error('unknown corner');
    if (seenC[j]++) throw new Error('corner twice');
    s.cp[i] = j; s.co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = fl[E12[i][0]], b = fl[E12[i][1]];
    let j = -1, o = 0;
    for (let k = 0; k < 12; k++) {
      if (EC[k][0] === a && EC[k][1] === b) { j = k; o = 0; break; }
      if (EC[k][1] === a && EC[k][0] === b) { j = k; o = 1; break; }
    }
    if (j < 0) throw new Error('unknown edge');
    if (seenE[j]++) throw new Error('edge twice');
    s.ep[i] = j; s.eo[i] = o;
  }
  return s;
};

// The 18 moves as cubie sources plus orientation increments: MOV[m] says, for each
// destination slot, which source slot it takes and how much orientation it adds.
const baseMove = (f) => fromFacelets(turn(
  Uint8Array.from({ length: 54 }, (_, i) => faceOf(i)), f));
const composeEff = (a, b) => ({
  sc: Uint8Array.from(a.sc, (v, i) => a.sc[b.sc[i]]),
  ac: Uint8Array.from(a.ac, (v, i) => (a.ac[b.sc[i]] + b.ac[i]) % 3),
  se: Uint8Array.from(a.se, (v, i) => a.se[b.se[i]]),
  ae: Uint8Array.from(a.ae, (v, i) => (a.ae[b.se[i]] + b.ae[i]) % 2),
});
const MOV = [];
for (let f = 0; f < 6; f++) {
  const b = baseMove(f);
  const e1 = { sc: b.cp, ac: b.co, se: b.ep, ae: b.eo };
  let cur = e1;
  for (let p = 1; p <= 3; p++) {
    MOV[f * 3 + p - 1] = p === 1 ? e1 : cur;
    cur = p === 3 ? cur : composeEff(e1, cur);   // e1, then e1 twice, then e1 three times
  }
}

const applyMove = (s, m) => {
  const e = MOV[m];
  const n = { cp: new Uint8Array(8), co: new Uint8Array(8), ep: new Uint8Array(12), eo: new Uint8Array(12) };
  for (let i = 0; i < 8; i++) { n.cp[i] = s.cp[e.sc[i]]; n.co[i] = (s.co[e.sc[i]] + e.ac[i]) % 3; }
  for (let i = 0; i < 12; i++) { n.ep[i] = s.ep[e.se[i]]; n.eo[i] = (s.eo[e.se[i]] + e.ae[i]) % 2; }
  return n;
};
const isSolved = (s) => {
  for (let i = 0; i < 8; i++) if (s.cp[i] !== i || s.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (s.ep[i] !== i || s.eo[i] !== 0) return false;
  return true;
};

// ---------------------------------------------------------------- coordinates
const C = (n, k) => {
  if (n < k || k < 0) return 0;
  if (k > n - k) k = n - k;
  let r = 1;
  for (let i = 1; i <= k; i++) r = (r * (n - k + i)) / i;
  return r;
};
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const twistOf = (co) => { let t = 0; for (let i = 6; i >= 0; i--) t = t * 3 + co[i]; return t; };
const flipOf = (eo) => { let f = 0; for (let i = 10; i >= 0; i--) f = f * 2 + eo[i]; return f; };
const sliceOf = (ep) => {
  let a = 0, x = 0;
  for (let j = 11; j >= 0; j--) if (ep[j] >= 8) { a += C(11 - j, x + 1); x++; }
  return a;
};
const rankOf = (p) => {
  let r = 0;
  for (let i = 0; i < p.length; i++) {
    let c = 0;
    for (let j = i + 1; j < p.length; j++) if (p[j] < p[i]) c++;
    r += c * FACT[p.length - 1 - i];
  }
  return r;
};
const unrankOf = (r, n) => {
  const p = new Uint8Array(n), av = Array.from({ length: n }, (_, i) => i);
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i], k = Math.floor(r / f);
    r %= f;
    p[i] = av.splice(k, 1)[0];
  }
  return p;
};
const udepOf = (ep) => rankOf(ep.subarray(0, 8));
const spOf = (ep) => rankOf(Uint8Array.from([0, 1, 2, 3], (_, i) => ep[8 + i] - 8));

const TW_N = 2187, FL_N = 2048, SL_N = 495, CP_N = 40320, SP_N = 24;
/** The ten phase-2 moves, in the order the phase-2 tables index them. */
const P2M = [0, 1, 2, 9, 10, 11, 4, 7, 13, 16];

const twMove = new Uint16Array(TW_N * 18);
const flMove = new Uint16Array(FL_N * 18);
const slMove = new Uint16Array(SL_N * 18);
const cpMove = new Uint16Array(CP_N * P2M.length);
const udMove = new Uint16Array(CP_N * P2M.length);
const spMove = new Uint8Array(SP_N * P2M.length);

const coFromTwist = (t) => {
  const co = new Uint8Array(8);
  let s = 0;
  for (let i = 0; i < 7; i++) { co[i] = t % 3; s += co[i]; t = (t / 3) | 0; }
  co[7] = (3 - (s % 3)) % 3;
  return co;
};
const eoFromFlip = (f) => {
  const eo = new Uint8Array(12);
  let s = 0;
  for (let i = 0; i < 11; i++) { eo[i] = f % 2; s += eo[i]; f >>= 1; }
  eo[11] = s % 2;
  return eo;
};

const initTwist = () => {
  for (let t = 0; t < TW_N; t++) {
    const co = coFromTwist(t);
    for (let m = 0; m < 18; m++) {
      const e = MOV[m], n = new Uint8Array(8);
      for (let i = 0; i < 8; i++) n[i] = (co[e.sc[i]] + e.ac[i]) % 3;
      twMove[t * 18 + m] = twistOf(n);
    }
  }
};
const initFlip = () => {
  for (let f = 0; f < FL_N; f++) {
    const eo = eoFromFlip(f);
    for (let m = 0; m < 18; m++) {
      const e = MOV[m], n = new Uint8Array(12);
      for (let i = 0; i < 12; i++) n[i] = (eo[e.se[i]] + e.ae[i]) & 1;
      flMove[f * 18 + m] = flipOf(n);
    }
  }
};
const initSlice = () => {
  // Every 4-subset of the 12 edge positions, whatever its order, is one slice coordinate.
  for (let m0 = 0; m0 < 12; m0++) for (let m1 = m0 + 1; m1 < 12; m1++)
  for (let m2 = m1 + 1; m2 < 12; m2++) for (let m3 = m2 + 1; m3 < 12; m3++) {
    const ep = new Uint8Array(12);
    const used = new Uint8Array(12);
    [m0, m1, m2, m3].forEach((p, i) => { ep[p] = 8 + i; used[p] = 1; });
    let nx = 0;
    for (let p = 0; p < 12; p++) if (!used[p]) ep[p] = nx++;
    const a = sliceOf(ep);
    for (let m = 0; m < 18; m++) {
      const e = MOV[m], n = new Uint8Array(12);
      for (let i = 0; i < 12; i++) n[i] = ep[e.se[i]];
      slMove[a * 18 + m] = sliceOf(n);
    }
  }
};
const initPerm = () => {
  for (let r = 0; r < CP_N; r++) {
    const p = unrankOf(r, 8);
    for (let m = 0; m < P2M.length; m++) {
      const e = MOV[P2M[m]], q = new Uint8Array(8), ne = new Uint8Array(8);
      for (let i = 0; i < 8; i++) { q[i] = p[e.sc[i]]; ne[i] = p[e.se[i]]; }
      cpMove[r * P2M.length + m] = rankOf(q);
      udMove[r * P2M.length + m] = rankOf(ne);
    }
  }
  for (let s = 0; s < SP_N; s++) {
    const p = unrankOf(s, 4);
    for (let m = 0; m < P2M.length; m++) {
      const e = MOV[P2M[m]], q = new Uint8Array(4);
      for (let i = 0; i < 4; i++) q[i] = p[e.se[8 + i] - 8];
      spMove[s * P2M.length + m] = rankOf(q);
    }
  }
};

// ---------------------------------------------------------------- pruning tables
// Breadth-first distance from solved over a product of two coordinates, for a given move set.
const bfs = (sizeA, sizeB, aMove, bMove, nMoves, stride) => {
  const d = new Uint8Array(sizeA * sizeB).fill(255);
  const q = new Int32Array(sizeA * sizeB);
  let head = 0, tail = 0;
  d[0] = 0; q[tail++] = 0;
  while (head < tail) {
    const cur = q[head++], a = (cur / sizeB) | 0, b = cur % sizeB, nd = d[cur] + 1;
    for (let i = 0; i < nMoves; i++) {
      // Both tables are stored move by move, so a move's own index is its column:
      // 18 columns in phase 1, P2M.length in phase 2.
      const na = aMove[a * stride + i];
      const nb = bMove[b * stride + i];
      const nxt = na * sizeB + nb;
      if (d[nxt] === 255) { d[nxt] = nd; q[tail++] = nxt; }
    }
  }
  return d;
};

let TWS, FLS, CPS, EPS;
const initTables = () => {
  initTwist(); initFlip(); initSlice(); initPerm();
  TWS = bfs(TW_N, SL_N, twMove, slMove, 18, 18);
  FLS = bfs(FL_N, SL_N, flMove, slMove, 18, 18);
  CPS = bfs(CP_N, SP_N, cpMove, spMove, P2M.length, P2M.length);
  EPS = bfs(CP_N, SP_N, udMove, spMove, P2M.length, P2M.length);
};

// ---------------------------------------------------------------- search
const MOVE_NAMES = ['U', 'R', 'F', 'D', 'L', 'B'];
const moveName = (m) => MOVE_NAMES[(m / 3) | 0] + ['', '2', "'"][m % 3];
const faceOfMove = (m) => (m / 3) | 0;

const IN2 = new Uint8Array(18);
for (const m of P2M) IN2[m] = 1;
const P2IDX = new Int8Array(18).fill(-1);
P2M.forEach((m, i) => { P2IDX[m] = i; });

// Move restrictions: never the same face twice, and commuting opposite faces in one order only.
const NEXT1 = [], NEXT2 = [];
for (let last = 0; last < 7; last++) {
  const out = [];
  for (let f = 0; f < 6; f++) {
    if (last !== 6 && (f === last || f === last - 3)) continue;
    for (let p = 0; p < 3; p++) out.push(f * 3 + p);
  }
  NEXT1.push(Int8Array.from(out));
  NEXT2.push(Int8Array.from(P2M.filter((m) =>
    last === 6 || (faceOfMove(m) !== last && faceOfMove(m) !== last - 3))));
}

/**
 * The shortest solution the search finds inside `maxNodes`.
 * Phase 1 deepens by one move while `bestLen` holds the best total so far; every phase-2
 * call is capped by what that total leaves, so the answer only ever gets shorter.
 */
const solveCube = (start, maxNodes) => {
  const tw0 = twistOf(start.co), fl0 = flipOf(start.eo), sl0 = sliceOf(start.ep);
  const path = new Int8Array(64);
  const stFromPath = (len) => {
    let s = start;
    for (let i = 0; i < len; i++) s = applyMove(s, path[i]);
    return s;
  };

  let nodes = 0, bestLen = 30, best = null;

  // Phase 2: exactly `togo` more moves inside <U, D, R2, F2, L2, B2>.
  const phase2 = (depth, togo, c0, u0, s0, last) => {
    if (++nodes > maxNodes) return false;
    const h = Math.max(CPS[c0 * SP_N + s0], EPS[u0 * SP_N + s0]);
    if (h > togo) return false;
    if (togo === 0) return true;
    const next = NEXT2[last];
    for (let k = 0; k < next.length; k++) {
      const m = next[k], i = P2IDX[m];
      path[depth] = m;
      if (phase2(depth + 1, togo - 1, cpMove[c0 * P2M.length + i],
                 udMove[u0 * P2M.length + i], spMove[s0 * P2M.length + i], faceOfMove(m))) return true;
      if (nodes > maxNodes) return false;
    }
    return false;
  };

  // Phase 1 reached the subgroup after `d1` moves: finish from here, shortest first.
  const startPhase2 = (d1) => {
    const s = stFromPath(d1);
    const c0 = rankOf(s.cp), u0 = udepOf(s.ep), s0 = spOf(s.ep);
    const d2min = Math.max(CPS[c0 * SP_N + s0], EPS[u0 * SP_N + s0]);
    const last = d1 === 0 ? 6 : faceOfMove(path[d1 - 1]);
    for (let d2 = d2min; d1 + d2 < bestLen; d2++) {
      if (phase2(d1, d2, c0, u0, s0, last)) {
        bestLen = d1 + d2;
        best = Array.from(path.subarray(0, bestLen));
        return;
      }
      if (nodes > maxNodes) return;
    }
  };

  // Phase 1: exactly `togo` more moves to the subgroup.
  const phase1 = (depth, togo, tw, fl, sl, last) => {
    if (++nodes > maxNodes) return true;
    if (togo === 0) {
      if (tw === 0 && fl === 0 && sl === 0 && (depth === 0 || !IN2[path[depth - 1]])) {
        startPhase2(depth);
      }
      return false;
    }
    if (Math.max(TWS[tw * SL_N + sl], FLS[fl * SL_N + sl]) > togo) return false;
    const next = NEXT1[last];
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      path[depth] = m;
      if (phase1(depth + 1, togo - 1, twMove[tw * 18 + m], flMove[fl * 18 + m],
                 slMove[sl * 18 + m], faceOfMove(m))) return true;
      if (nodes > maxNodes) return true;
    }
    return false;
  };

  for (let d1 = 0; d1 < bestLen; d1++) if (phase1(0, d1, tw0, fl0, sl0, 6)) break;
  return best;
};

const solves = (start, moves) => {
  let s = start;
  for (const m of moves) s = applyMove(s, m);
  return isSolved(s);
};

// ---------------------------------------------------------------- run
initTables();
const ids = readdirSync(IN).sort();
for (const id of ids) {
  const txt = readFileSync(join(IN, id, 'cube.txt'), 'utf8').trim();
  const fl = Uint8Array.from(txt, (ch) => 'URFDLB'.indexOf(ch));
  if (fl.length !== 54 || fl.some((v) => v < 0)) throw new Error(`${id}: bad cube`);
  const start = fromFacelets(fl);

  let moves = solveCube(start, NODES_PER_CUBE);
  if (!moves || !solves(start, moves)) {
    // A cube the search did not finish in time: spend more on it rather than answer nothing.
    const retry = solveCube(start, NODES_PER_CUBE * FALLBACK_FACTOR);
    if (retry && (!moves || retry.length < moves.length) && solves(start, retry)) moves = retry;
  }
  if (!moves) throw new Error(`${id}: no solution`);

  mkdirSync(join(OUT, id), { recursive: true });
  writeFileSync(join(OUT, id, 'solution.txt'), moves.map(moveName).join(' ') + '\n');
}
