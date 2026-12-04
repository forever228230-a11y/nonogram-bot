// Nonogram solver for make.fun nonogram-solver-01-run-20261202.
//
// Method:
// - Exact line solving: each clue becomes a (block, run-length) automaton;
//   a forward/backward DP over reachable states decides per cell whether
//   some consistent placement fills it and whether some leaves it empty.
//   Forced cells propagate through crossing lines.
// - Probing: before search, every unknown cell is tried both ways. A value
//   whose propagation contradicts is refuted; cells determined the same
//   way by both trials are forced. Rounds repeat until nothing is forced.
// - Search: at each node, a counting DP gives the number of placements
//   still consistent for the most constrained lines, and per cell how
//   those placements split between filled and empty. All cells of the
//   tightest line are trialled both ways (refutations and common
//   consequences force cells without branching); otherwise the search
//   branches over a line's placements when only a few remain (again
//   forcing the intersection of the surviving branches first), or on
//   the trialled cell whose two sides determine the most cells.
// - Deterministic budgets: probing and search effort are capped in
//   line-solves (stats.lines), never wall time, so two executions write
//   identical bytes; a wall guard is only a last resort against the
//   60 s harness wall. Budgets are sized by puzzle area: small and
//   medium puzzles get enough to probe and search to a solution, while
//   60+ puzzles get a strict small budget so an unsolved large puzzle
//   still writes a well-formed grid without endangering the set.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

interface Line {
  cells: Int32Array;
  blocks: number[];
  fillNext: Int32Array;
  emptyNext: Int32Array;
  accept: Uint8Array;
  nStates: number;
  slack: number;
}

interface Puzzle {
  width: number;
  height: number;
  lines: Line[];
  cellLines: Int32Array;
}

function buildLine(cells: Int32Array, blocks: number[]): Line {
  const stateBlock: number[] = [];
  const stateRun: number[] = [];
  const index = new Map<string, number>();
  const add = (j: number, r: number): number => {
    const key = j + ':' + r;
    let id = index.get(key);
    if (id === undefined) {
      id = stateBlock.length;
      index.set(key, id);
      stateBlock.push(j);
      stateRun.push(r);
    }
    return id;
  };
  add(0, 0);
  for (let j = 0; j < blocks.length; j++) for (let r = 0; r <= blocks[j]!; r++) add(j, r);
  add(blocks.length, 0);
  const nStates = stateBlock.length;
  const fillNext = new Int32Array(nStates).fill(-1);
  const emptyNext = new Int32Array(nStates).fill(-1);
  const accept = new Uint8Array(nStates);
  for (let s = 0; s < nStates; s++) {
    const j = stateBlock[s]!;
    const r = stateRun[s]!;
    if (j < blocks.length && r < blocks[j]!) fillNext[s] = add(j, r + 1);
    if (r === 0) emptyNext[s] = add(j, 0);
    else if (j < blocks.length && r === blocks[j]) emptyNext[s] = add(j + 1, 0);
    if ((j === blocks.length && r === 0) || (j === blocks.length - 1 && r === blocks[j])) accept[s] = 1;
  }
  let filledSum = 0;
  for (const b of blocks) filledSum += b;
  const slack = cells.length - filledSum - Math.max(0, blocks.length - 1);
  return { cells, blocks, fillNext, emptyNext, accept, nStates, slack };
}

function parsePuzzle(text: string): Puzzle {
  const lines = text.split('\n');
  const [width, height] = lines[0]!.trim().split(/\s+/).map(Number) as [number, number];
  const clue = (s: string): number[] => {
    const t = s.trim();
    return t === '0' || t === '' ? [] : t.split(/\s+/).map(Number);
  };
  const allLines: Line[] = [];
  for (let y = 0; y < height; y++) {
    const cells = new Int32Array(width);
    for (let x = 0; x < width; x++) cells[x] = y * width + x;
    allLines.push(buildLine(cells, clue(lines[1 + y]!)));
  }
  for (let x = 0; x < width; x++) {
    const cells = new Int32Array(height);
    for (let y = 0; y < height; y++) cells[y] = y * width + x;
    allLines.push(buildLine(cells, clue(lines[1 + height + x]!)));
  }
  const cellLines = new Int32Array(width * height * 2);
  for (let y = 0; y < height; y++) {
    for (let x = 0; x < width; x++) {
      const i = y * width + x;
      cellLines[i * 2] = y;
      cellLines[i * 2 + 1] = height + x;
    }
  }
  return { width, height, lines: allLines, cellLines };
}

const MAXN = 128;
const MAXS = 256;
const fwdList = new Int32Array((MAXN + 1) * MAXS);
const fwdCount = new Int32Array(MAXN + 1);
const bwdMark = new Uint8Array((MAXN + 1) * MAXS);
const bwdList = new Int32Array((MAXN + 1) * MAXS);
const bwdCount = new Int32Array(MAXN + 1);
const inNextBuf = new Uint8Array(MAXS);
const fwdWays = new Float64Array((MAXN + 1) * MAXS);
const bwdWays = new Float64Array((MAXN + 1) * MAXS);
const splitF = new Float64Array(MAXN);
const splitE = new Float64Array(MAXN);
const CAP = 4e12;

function lineConsistent(line: Line, grid: Int8Array): boolean {
  const blocks = line.blocks;
  let bi = 0;
  let run = 0;
  for (let i = 0; i < line.cells.length; i++) {
    if (grid[line.cells[i]!] === FILLED) run++;
    else if (run > 0) {
      if (bi >= blocks.length || blocks[bi] !== run) return false;
      bi++;
      run = 0;
    }
  }
  if (run > 0) {
    if (bi >= blocks.length || blocks[bi] !== run) return false;
    bi++;
  }
  return bi === blocks.length;
}

function forwardPass(line: Line, grid: Int8Array): boolean {
  const n = line.cells.length;
  const S = line.nStates;
  fwdCount[0] = 1;
  fwdList[0] = 0;
  for (let i = 0; i < n; i++) {
    const c = grid[line.cells[i]!]!;
    const curBase = i * MAXS;
    const nextBase = (i + 1) * MAXS;
    let cnt = 0;
    for (let k = 0; k < fwdCount[i]!; k++) {
      const s = fwdList[curBase + k]!;
      if (c !== EMPTY) {
        const ns = line.fillNext[s]!;
        if (ns >= 0 && !inNextBuf[ns]) {
          inNextBuf[ns] = 1;
          fwdList[nextBase + cnt++] = ns;
        }
      }
      if (c !== FILLED) {
        const ns = line.emptyNext[s]!;
        if (ns >= 0 && !inNextBuf[ns]) {
          inNextBuf[ns] = 1;
          fwdList[nextBase + cnt++] = ns;
        }
      }
    }
    for (let k = 0; k < cnt; k++) inNextBuf[fwdList[nextBase + k]!] = 0;
    fwdCount[i + 1] = cnt;
    if (cnt === 0) return false;
    void S;
  }
  return true;
}

function clearBwdMarks(n: number, S: number): void {
  for (let j = 0; j <= n; j++) for (let k = 0; k < bwdCount[j]!; k++) bwdMark[j * S + bwdList[j * MAXS + k]!] = 0;
}

function backwardPass(line: Line, grid: Int8Array): boolean {
  const n = line.cells.length;
  const S = line.nStates;
  let bcnt = 0;
  for (let s = 0; s < S; s++) {
    if (line.accept[s]) {
      bwdList[n * MAXS + bcnt++] = s;
      bwdMark[n * S + s] = 1;
    }
  }
  bwdCount[n] = bcnt;
  if (bcnt === 0) return false;
  for (let i = n - 1; i >= 0; i--) {
    const c = grid[line.cells[i]!]!;
    const nextBase = (i + 1) * S;
    let cnt = 0;
    for (let k = 0; k < fwdCount[i]!; k++) {
      const s = fwdList[i * MAXS + k]!;
      let ok = false;
      if (c !== EMPTY) {
        const ns = line.fillNext[s]!;
        if (ns >= 0 && bwdMark[nextBase + ns]) ok = true;
      }
      if (!ok && c !== FILLED) {
        const ns = line.emptyNext[s]!;
        if (ns >= 0 && bwdMark[nextBase + ns]) ok = true;
      }
      if (ok) {
        bwdList[i * MAXS + cnt++] = s;
        bwdMark[i * S + s] = 1;
      }
    }
    bwdCount[i] = cnt;
    if (cnt === 0) {
      clearBwdMarks(n, S);
      return false;
    }
  }
  return true;
}

function solveLine(line: Line, grid: Int8Array, changed: number[]): boolean {
  const n = line.cells.length;
  const S = line.nStates;
  let unknowns = 0;
  for (let i = 0; i < n; i++) if (grid[line.cells[i]!] === UNKNOWN) unknowns++;
  if (unknowns === 0) return lineConsistent(line, grid);
  if (!forwardPass(line, grid)) return false;
  if (!backwardPass(line, grid)) return false;
  let contradiction = false;
  for (let i = 0; i < n; i++) {
    const gi = line.cells[i]!;
    if (grid[gi] !== UNKNOWN) continue;
    let canFill = false;
    let canEmpty = false;
    for (let k = 0; k < bwdCount[i]!; k++) {
      const s = bwdList[i * MAXS + k]!;
      if (!canFill) {
        const ns = line.fillNext[s]!;
        if (ns >= 0 && bwdMark[(i + 1) * S + ns]) canFill = true;
      }
      if (!canEmpty) {
        const ns = line.emptyNext[s]!;
        if (ns >= 0 && bwdMark[(i + 1) * S + ns]) canEmpty = true;
      }
      if (canFill && canEmpty) break;
    }
    if (!canFill && !canEmpty) contradiction = true;
    else if (canFill && !canEmpty) {
      grid[gi] = FILLED;
      changed.push(gi);
    } else if (canEmpty && !canFill) {
      grid[gi] = EMPTY;
      changed.push(gi);
    }
  }
  clearBwdMarks(n, S);
  return !contradiction;
}

// Placement counts for a line; fills splitF/splitE by line position.
function placementCounts(line: Line, grid: Int8Array): number {
  const n = line.cells.length;
  const S = line.nStates;
  if (!forwardPass(line, grid)) return 0;
  for (let k = 0; k < fwdCount[0]!; k++) fwdWays[fwdList[k]!] = 1;
  for (let i = 0; i < n; i++) {
    const c = grid[line.cells[i]!]!;
    for (let k = 0; k < fwdCount[i + 1]!; k++) fwdWays[(i + 1) * MAXS + fwdList[(i + 1) * MAXS + k]!] = 0;
    for (let k = 0; k < fwdCount[i]!; k++) {
      const s = fwdList[i * MAXS + k]!;
      const w = fwdWays[i * MAXS + s]!;
      if (w === 0) continue;
      if (c !== EMPTY) {
        const ns = line.fillNext[s]!;
        if (ns >= 0) fwdWays[(i + 1) * MAXS + ns] = Math.min(CAP, fwdWays[(i + 1) * MAXS + ns]! + w);
      }
      if (c !== FILLED) {
        const ns = line.emptyNext[s]!;
        if (ns >= 0) fwdWays[(i + 1) * MAXS + ns] = Math.min(CAP, fwdWays[(i + 1) * MAXS + ns]! + w);
      }
    }
  }
  let total = 0;
  for (let k = 0; k < fwdCount[n]!; k++) {
    const s = fwdList[n * MAXS + k]!;
    if (line.accept[s]) total = Math.min(CAP, total + fwdWays[n * MAXS + s]!);
  }
  if (total === 0) return 0;
  for (let s = 0; s < S; s++) bwdWays[n * MAXS + s] = line.accept[s] ? 1 : 0;
  for (let i = n - 1; i >= 0; i--) {
    const c = grid[line.cells[i]!]!;
    for (let k = 0; k < fwdCount[i]!; k++) {
      const s = fwdList[i * MAXS + k]!;
      let w = 0;
      if (c !== EMPTY) {
        const ns = line.fillNext[s]!;
        if (ns >= 0) w += bwdWays[(i + 1) * MAXS + ns]!;
      }
      if (c !== FILLED) {
        const ns = line.emptyNext[s]!;
        if (ns >= 0) w += bwdWays[(i + 1) * MAXS + ns]!;
      }
      bwdWays[i * MAXS + s] = Math.min(CAP, w);
    }
  }
  for (let i = 0; i < n; i++) {
    splitF[i] = 0;
    splitE[i] = 0;
    if (grid[line.cells[i]!] !== UNKNOWN) continue;
    let cf = 0;
    let ce = 0;
    for (let k = 0; k < fwdCount[i]!; k++) {
      const s = fwdList[i * MAXS + k]!;
      const w = fwdWays[i * MAXS + s]!;
      if (w === 0) continue;
      const nf = line.fillNext[s]!;
      if (nf >= 0) cf = Math.min(CAP, cf + w * bwdWays[(i + 1) * MAXS + nf]!);
      const ne = line.emptyNext[s]!;
      if (ne >= 0) ce = Math.min(CAP, ce + w * bwdWays[(i + 1) * MAXS + ne]!);
    }
    splitF[i] = cf;
    splitE[i] = ce;
  }
  return total;
}

interface Stats {
  lines: number;
  changed: number;
}

function propagate(p: Puzzle, grid: Int8Array, seed: number[] | null, stats: Stats): string {
  const nLines = p.lines.length;
  const inQueue = new Uint8Array(nLines);
  const queue: number[] = [];
  const push = (li: number) => {
    if (!inQueue[li]) {
      inQueue[li] = 1;
      queue.push(li);
    }
  };
  if (seed === null) for (let li = 0; li < nLines; li++) push(li);
  else for (const li of seed) push(li);
  const changed: number[] = [];
  let head = 0;
  while (head < queue.length) {
    const li = queue[head++]!;
    inQueue[li] = 0;
    stats.lines++;
    changed.length = 0;
    if (!solveLine(p.lines[li]!, grid, changed)) return 'contradiction';
    stats.changed += changed.length;
    for (const gi of changed) {
      push(p.cellLines[gi * 2]!);
      push(p.cellLines[gi * 2 + 1]!);
    }
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
  return 'solved';
}

function applyAndPropagate(p: Puzzle, grid: Int8Array, assigns: [number, number][], stats: Stats): { status: string; grid: Int8Array | null; determined: number } {
  const g = grid.slice();
  const seed: number[] = [];
  for (const [gi, v] of assigns) {
    g[gi] = v;
    seed.push(p.cellLines[gi * 2]!, p.cellLines[gi * 2 + 1]!);
  }
  const sub: Stats = { lines: 0, changed: 0 };
  const status = propagate(p, g, seed, sub);
  stats.lines += sub.lines;
  if (status === 'contradiction') return { status, grid: null, determined: -1 };
  return { status, grid: g, determined: sub.changed + assigns.length };
}

function enumeratePlacements(line: Line, grid: Int8Array, limit: number): Int8Array[] {
  const n = line.cells.length;
  const blocks = line.blocks;
  const cur = new Int8Array(n);
  for (let i = 0; i < n; i++) cur[i] = grid[line.cells[i]!]!;
  const out: Int8Array[] = [];
  const suffixMin = new Int32Array(blocks.length + 1);
  for (let j = blocks.length - 1; j >= 0; j--) suffixMin[j] = suffixMin[j + 1]! + blocks[j]! + 1;
  const place = (pos: number, j: number): boolean => {
    if (out.length > limit) return true;
    if (j === blocks.length) {
      for (let i = pos; i < n; i++) if (cur[i] === FILLED) return false;
      const snap = cur.slice();
      for (let i = 0; i < n; i++) if (snap[i] === UNKNOWN) snap[i] = EMPTY;
      out.push(snap);
      return out.length > limit;
    }
    const len = blocks[j]!;
    const lastStart = n - (suffixMin[j]! - 1);
    for (let s = pos; s <= lastStart; s++) {
      if (s > pos && cur[s - 1] === FILLED) break;
      let ok = true;
      for (let i = s; i < s + len; i++) if (cur[i] === EMPTY) { ok = false; break; }
      if (ok && s + len < n && cur[s + len] === FILLED) ok = false;
      if (!ok) continue;
      const saved: number[] = [];
      for (let i = pos; i < s; i++) if (cur[i] === UNKNOWN) { cur[i] = EMPTY; saved.push(i); }
      for (let i = s; i < s + len; i++) if (cur[i] === UNKNOWN) { cur[i] = FILLED; saved.push(i); }
      if (s + len < n && cur[s + len] === UNKNOWN) { cur[s + len] = EMPTY; saved.push(s + len); }
      const stop = place(Math.min(s + len + 1, n), j + 1);
      for (const i of saved) cur[i] = UNKNOWN;
      if (stop) return true;
    }
    return false;
  };
  place(0, 0);
  return out;
}

function makeRng(seed: number): () => number {
  let a = seed >>> 0;
  return () => {
    a = (a + 0x6d2b79f5) >>> 0;
    let t = a;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

function puzzleSeed(p: Puzzle): number {
  let h = 2166136261;
  for (const line of p.lines) {
    for (const b of line.blocks) {
      h ^= b + 1;
      h = Math.imul(h, 16777619);
    }
    h ^= 0x9e37;
    h = Math.imul(h, 16777619);
  }
  return h >>> 0;
}

const WALL_START = Date.now();
function wallOut(): boolean {
  return Date.now() - WALL_START > 56000;
}

interface Frame {
  branches: Int8Array[];
  next: number;
}


function intersectionAssigns(current: Int8Array, grids: Int8Array[]): [number, number][] {
  const out: [number, number][] = [];
  if (grids.length === 0) return out;
  for (let i = 0; i < current.length; i++) {
    if (current[i] !== UNKNOWN) continue;
    const v = grids[0]![i]!;
    if (v === UNKNOWN) continue;
    let all = true;
    for (let k = 1; k < grids.length; k++) if (grids[k]![i] !== v) { all = false; break; }
    if (all) out.push([i, v]);
  }
  return out;
}

function dfsRun(p: Puzzle, root: Int8Array, lineLimit: number, rng: () => number, stats: Stats): Int8Array | null {
  const stack: Frame[] = [];
  let current = root;
  const startLines = stats.lines;
  let nodes = 0;
  for (;;) {
    if (stats.lines - startLines >= lineLimit || wallOut()) return null;
    nodes++;
    interface LC { li: number; unknowns: number; total: number; sf: Float64Array; se: Float64Array }
    const byUnk: { li: number; unknowns: number }[] = [];
    for (let li = 0; li < p.lines.length; li++) {
      const line = p.lines[li]!;
      let unk = 0;
      for (let i = 0; i < line.cells.length; i++) if (current[line.cells[i]!] === UNKNOWN) unk++;
      if (unk > 0) byUnk.push({ li, unknowns: unk });
    }
    let forced: Int8Array | null = null;
    let branches: Int8Array[] | null = null;
    let dead = byUnk.length === 0;
    if (!dead) {
      byUnk.sort((a, b) => a.unknowns - b.unknowns || p.lines[a.li]!.slack - p.lines[b.li]!.slack || a.li - b.li);
      const scored: LC[] = [];
      for (const c of byUnk.slice(0, 6)) {
        const line = p.lines[c.li]!;
        const total = placementCounts(line, current);
        if (total === 0) { dead = true; break; }
        scored.push({ li: c.li, unknowns: c.unknowns, total, sf: splitF.slice(0, line.cells.length), se: splitE.slice(0, line.cells.length) });
      }
      if (!dead) {
        scored.sort((a, b) => a.total - b.total || a.unknowns - b.unknowns || a.li - b.li);
        const best = scored[0]!;
        const line = p.lines[best.li]!;
        if (best.total <= 24) {
          const placements = enumeratePlacements(line, current, 24);
          if (placements.length === 0) dead = true;
          else {
            const alive: { g: Int8Array; d: number }[] = [];
            for (const pl of placements) {
              const assigns: [number, number][] = [];
              for (let i = 0; i < line.cells.length; i++) {
                const gi = line.cells[i]!;
                if (current[gi] === UNKNOWN) assigns.push([gi, pl[i]!]);
              }
              const res = applyAndPropagate(p, current, assigns, stats);
              if (res.status === 'solved') return res.grid;
              if (res.status !== 'contradiction') alive.push({ g: res.grid!, d: res.determined });
            }
            if (alive.length === 0) dead = true;
            else if (alive.length === 1) forced = alive[0]!.g;
            else {
              const common = intersectionAssigns(current, alive.map((a) => a.g));
              if (common.length > 0) {
                const res = applyAndPropagate(p, current, common, stats);
                if (res.status === 'solved') return res.grid;
                if (res.status === 'contradiction') dead = true;
                else forced = res.grid;
              } else {
                alive.sort((a, b) => b.d - a.d);
                branches = alive.map((a) => a.g);
              }
            }
          }
        } else {
          // Candidate cells from the 3 tightest lines: balanced + skewed.
          interface Cand { gi: number; cf: number; ce: number; total: number }
          const candMap = new Map<number, Cand>();
          for (const sc of scored.slice(0, 3)) {
            const isTightest = sc === scored[0];
            const ln = p.lines[sc.li]!;
            const cells: Cand[] = [];
            for (let i = 0; i < ln.cells.length; i++) {
              const gi = ln.cells[i]!;
              if (current[gi] !== UNKNOWN) continue;
              const cf = sc.sf[i]!;
              const ce = sc.se[i]!;
              if (cf === 0 || ce === 0) continue;
              cells.push({ gi, cf, ce, total: sc.total });
            }
            const balanced = isTightest ? cells : [...cells].sort((a, b) => Math.max(a.cf, a.ce) - Math.max(b.cf, b.ce) || a.gi - b.gi).slice(0, 3);
            const skewed = cells.filter((c) => Math.min(c.cf, c.ce) <= 0.05 * c.total).sort((a, b) => Math.min(a.cf, a.ce) - Math.min(b.cf, b.ce) || a.gi - b.gi).slice(0, 2);
            for (const c of [...balanced, ...skewed]) if (!candMap.has(c.gi)) candMap.set(c.gi, c);
          }
          const cands = [...candMap.values()];
          if (cands.length === 0) dead = true;
          else {
            interface Trial { cand: Cand; pf: Int8Array; pe: Int8Array; df: number; de: number; common: [number, number][] }
            const trials: Trial[] = [];
            let refutedForced: Int8Array | null = null;
            for (const cand of cands) {
              const rf = applyAndPropagate(p, current, [[cand.gi, FILLED]], stats);
              if (rf.status === 'solved') return rf.grid;
              const re = applyAndPropagate(p, current, [[cand.gi, EMPTY]], stats);
              if (re.status === 'solved') return re.grid;
              if (rf.status === 'contradiction' && re.status === 'contradiction') { dead = true; break; }
              if (rf.status === 'contradiction') { refutedForced = re.grid; break; }
              if (re.status === 'contradiction') { refutedForced = rf.grid; break; }
              const common = intersectionAssigns(current, [rf.grid!, re.grid!]);
              trials.push({ cand, pf: rf.grid!, pe: re.grid!, df: rf.determined, de: re.determined, common });
            }
            if (refutedForced !== null) forced = refutedForced;
            else if (!dead && trials.length > 0) {
              trials.sort((a, b) => b.common.length - a.common.length || Math.min(b.df, b.de) - Math.min(a.df, a.de) || (b.df + b.de) - (a.df + a.de) || a.cand.gi - b.cand.gi);
              const top = trials[0]!;
              if (top.common.length > 0) {
                const res = applyAndPropagate(p, current, top.common, stats);
                if (res.status === 'solved') return res.grid;
                if (res.status === 'contradiction') dead = true;
                else forced = res.grid;
              } else {
                let pick = top;
                if (trials.length > 1 && rng() < 0.15) pick = trials[1]!;
                branches = pick.cand.cf >= pick.cand.ce ? [pick.pf, pick.pe] : [pick.pe, pick.pf];
                if (pick.df !== pick.de) branches = pick.df > pick.de ? [pick.pf, pick.pe] : [pick.pe, pick.pf];
                if (rng() < 0.1) branches.reverse();
              }
            }
          }
        }
      }
    }
    if (forced !== null) { current = forced; continue; }
    if (branches !== null && branches.length > 0) {
      stack.push({ branches, next: 1 });
      current = branches[0]!;
      continue;
    }
    let resumed = false;
    while (stack.length > 0) {
      const frame = stack[stack.length - 1]!;
      if (frame.next >= frame.branches.length) { stack.pop(); continue; }
      current = frame.branches[frame.next++]!;
      resumed = true;
      break;
    }
    if (!resumed) return null;
  }
}



function probeRound(p: Puzzle, grid: Int8Array, stats: Stats, lineBudget: number): { status: string; grid: Int8Array } {
  let current = grid;
  const startLines = stats.lines;
  for (let round = 0; round < 100; round++) {
    const forced = new Map<number, number>();
    let contradiction = false;
    let budgetOut = false;
    for (let gi = 0; gi < current.length && !contradiction; gi++) {
      if (current[gi] !== UNKNOWN) continue;
      if (forced.has(gi)) continue;
      if (stats.lines - startLines >= lineBudget) { budgetOut = true; break; }
      const rf = applyAndPropagate(p, current, [[gi, FILLED]], stats);
      if (rf.status === 'solved') return { status: 'solved', grid: rf.grid! };
      const re = applyAndPropagate(p, current, [[gi, EMPTY]], stats);
      if (re.status === 'solved') return { status: 'solved', grid: re.grid! };
      const addForced = (ci: number, v: number): boolean => {
        const prev = forced.get(ci);
        if (prev !== undefined && prev !== v) return false;
        forced.set(ci, v);
        return true;
      };
      if (rf.status === 'contradiction' && re.status === 'contradiction') contradiction = true;
      else if (rf.status === 'contradiction') { if (!addForced(gi, EMPTY)) contradiction = true; }
      else if (re.status === 'contradiction') { if (!addForced(gi, FILLED)) contradiction = true; }
      else {
        const common = intersectionAssigns(current, [rf.grid!, re.grid!]);
        for (const [ci, v] of common) if (!addForced(ci, v)) { contradiction = true; break; }
      }
    }
    if (contradiction) return { status: 'contradiction', grid: current };
    if (forced.size === 0) return { status: 'stuck', grid: current };
    const assigns: [number, number][] = [...forced.entries()];
    const res = applyAndPropagate(p, current, assigns, stats);
    if (res.status === 'solved') return { status: 'solved', grid: res.grid! };
    if (res.status === 'contradiction') return { status: 'contradiction', grid: current };
    current = res.grid!;
    if (budgetOut) return { status: 'stuck', grid: current };
  }
  return { status: 'stuck', grid: current };
}


function solvePuzzle(p: Puzzle): Int8Array {
  const stats: Stats = { lines: 0, changed: 0 };
  const root = new Int8Array(p.width * p.height);
  const status = propagate(p, root, null, stats);
  if (status === 'solved') return root;
  if (status === 'contradiction') return root;
  const area = p.width * p.height;
  const probeBudget = area <= 900 ? 120000 : area <= 2500 ? 450000 : 15000;
  const pr = probeRound(p, root, stats, probeBudget);
  if (pr.status === 'solved') return pr.grid;
  if (pr.status === 'contradiction') return root;
  const probed = pr.grid;
  const searchBudget = area <= 900 ? 120000 : area <= 2500 ? 350000 : 12000;
  const seed = puzzleSeed(p);
  const fracs = [0.4, 0.6];
  let spent = 0;
  for (let restart = 0; restart < fracs.length && spent < searchBudget && !wallOut(); restart++) {
    const limit = Math.floor(searchBudget * fracs[restart]!);
    const before = stats.lines;
    const rng = makeRng(seed + restart * 2654435761);
    const solved = dfsRun(p, probed.slice(), limit, rng, stats);
    if (solved) return solved;
    spent += stats.lines - before;
  }
  return probed;
}

function gridText(p: Puzzle, grid: Int8Array): string {
  const rows: string[] = [];
  for (let y = 0; y < p.height; y++) {
    let row = '';
    for (let x = 0; x < p.width; x++) row += grid[y * p.width + x] === FILLED ? '#' : '.';
    rows.push(row);
  }
  return rows.join('\n') + '\n';
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const ids = readdirSync(I).sort();
const puzzles = ids.map((id) => ({ id, puzzle: parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8')) }));
const order = [...puzzles].sort((a, b) => a.puzzle.width * a.puzzle.height - b.puzzle.width * b.puzzle.height);
const results = new Map<string, Int8Array>();
for (const { id, puzzle } of order) {
  results.set(id, solvePuzzle(puzzle));
}
for (const { id, puzzle } of puzzles) {
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(puzzle, results.get(id)!));
}
