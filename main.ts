// Nonogram solver for make.fun nonogram-solver-01-run-20261202.
// Written from the PREP dossier's prose theory (line DP forward/backward,
// dirty-set propagation, full one-level probing, DFS branching over the
// placements of the most constrained line, fixed per-instance work
// budgets counted in line solves). No dependencies, no network, no clock,
// no unseeded randomness: two runs write identical bytes.
//
// Design (own implementation):
//  - Grid: Int8Array, 0 unknown / 1 filled / 2 empty, row-major.
//  - solveLine: forward/backward feasibility DP over block placements,
//    yielding every cell forced in all consistent placements. All scratch
//    arrays are reused across calls (no per-call allocation) for speed.
//  - propagate: dirty row/column sets until a fixed point.
//  - probeAll: full one-level probing (every unknown cell tried both ways
//    with propagation; a contradicting side proves the other value, and
//    cells both trials agree on are settled) — the main weapon on the
//    medium tiers, where line solving alone leaves ~all cells unknown.
//  - branch: pick the line with the fewest consistent placements (counted
//    by a capped DP over the lines with the fewest unknown cells); if few
//    (<=128) enumerate its placements and recurse on each; otherwise branch
//    on one cell of that line.
//  - Budgets are counts of line solves, fixed per instance by size tier
//    before the run starts, so the wall time is bounded by work, not clock.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// ---------------------------------------------------------------- parsing
function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  const rows = lines.slice(1, 1 + height).map(clue);
  const cols = lines.slice(1 + height, 1 + height + width).map(clue);
  return { width, height, rows, cols };
}

function lineClue(cells, n) {
  const out = [];
  let run = 0;
  for (let i = 0; i < n; i++) {
    if (cells[i] === FILLED) run++;
    else if (run > 0) { out.push(run); run = 0; }
  }
  if (run > 0) out.push(run);
  return out;
}

function verify(puzzle, grid) {
  const { width: W, height: H, rows, cols } = puzzle;
  const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < H; y++) {
    if (!same(lineClue(grid.subarray(y * W, (y + 1) * W), W), rows[y])) return false;
  }
  const col = new Int8Array(H);
  for (let x = 0; x < W; x++) {
    for (let y = 0; y < H; y++) col[y] = grid[y * W + x];
    if (!same(lineClue(col, H), cols[x])) return false;
  }
  return true;
}

// ------------------------------------------------------- reusable scratch
// Max line length in this competition is 70; max block count is bounded by
// (70+1)/2 = 35. One scratch set, reused by every line-solve call.
const MAXL = 70;
const MAXK = 36;
const S = {
  pe: new Int32Array(MAXL + 1),
  pf: new Int32Array(MAXL + 1),
  fwd: new Uint8Array(MAXK * (MAXL + 1)),
  bwd: new Uint8Array(MAXK * (MAXL + 2)),
  canEmpty: new Uint8Array(MAXL),
  cover: new Int32Array(MAXL + 1),
  cnt: new Int32Array(MAXK * (MAXL + 1)),
};

// ------------------------------------------------------- line solver (DP)
// Solves one line exactly. `line` is an Int8Array (length L) of 0/1/2,
// `clue` the block lengths. Writes forced cells into `out` (same length)
// and returns true, or false when no placement fits the known cells.
function solveLine(line, clue, out) {
  const L = line.length;
  const k = clue.length;
  const { pe, pf, fwd, bwd, canEmpty, cover } = S;
  pe[0] = 0; pf[0] = 0;
  for (let i = 0; i < L; i++) {
    pe[i + 1] = pe[i] + (line[i] === EMPTY ? 1 : 0);
    pf[i + 1] = pf[i] + (line[i] === FILLED ? 1 : 0);
  }
  const noEmpty = (a, b) => pe[b] - pe[a] === 0;
  const noFilled = (a, b) => pf[b] - pf[a] === 0;
  // fwd[j][i]: blocks 0..j-1 fit in [0,i)
  const W1 = L + 1;
  for (let i = 0; i <= L; i++) fwd[i] = noFilled(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) fwd[j * W1] = 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W1;
    const prev = (j - 1) * W1;
    for (let i = 1; i <= L; i++) {
      let ok = 0;
      if (fwd[base + i - 1] && line[i - 1] !== FILLED) ok = 1;
      else {
        const s = i - len;
        if (s >= 0 && noEmpty(s, i)) {
          if (j === 1) { if (fwd[s]) ok = 1; }
          else if (s >= 1 && line[s - 1] !== FILLED && fwd[prev + s - 1]) ok = 1;
        }
      }
      fwd[base + i] = ok;
    }
  }
  if (!fwd[k * W1 + L]) return false;
  // bwd[j][i]: blocks j..k-1 fit in [i,L)
  const W2 = L + 2;
  for (let i = 0; i <= L; i++) bwd[k * W2 + i] = noFilled(i, L) ? 1 : 0;
  for (let j = 0; j < k; j++) bwd[j * W2 + L] = 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const base = j * W2;
    const next = (j + 1) * W2;
    for (let i = L - 1; i >= 0; i--) {
      let ok = 0;
      if (line[i] !== FILLED && bwd[base + i + 1]) ok = 1;
      else {
        const e = i + len;
        if (e <= L && noEmpty(i, e)) {
          if (j === k - 1) { if (bwd[k * W2 + e]) ok = 1; }
          else if (e < L && line[e] !== FILLED && bwd[next + e + 1]) ok = 1;
        }
      }
      bwd[base + i] = ok;
    }
  }
  // A cell can be EMPTY iff some split (j blocks before, rest after) fits.
  for (let c = 0; c < L; c++) {
    if (line[c] === FILLED) { canEmpty[c] = 0; continue; }
    let ce = 0;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * W1 + c] && bwd[j * W2 + c + 1]) { ce = 1; break; }
    }
    canEmpty[c] = ce;
  }
  // Cells covered by at least one feasible placement of some block.
  for (let i = 0; i <= L; i++) cover[i] = 0;
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= L; s++) {
      if (!noEmpty(s, s + len)) continue;
      const left = j === 0 ? !!fwd[s] : (s >= 1 && line[s - 1] !== FILLED && !!fwd[j * W1 + s - 1]);
      if (!left) continue;
      const e = s + len;
      const right = j === k - 1 ? !!bwd[k * W2 + e] : (e < L && line[e] !== FILLED && !!bwd[(j + 1) * W2 + e + 1]);
      if (!right) continue;
      cover[s]++; cover[e]--;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += cover[c];
    const f = run > 0;
    const e = canEmpty[c] === 1;
    if (line[c] === FILLED) { out[c] = FILLED; continue; }
    if (!f && !e) return false;
    out[c] = f && e ? UNKNOWN : f ? FILLED : EMPTY;
  }
  return true;
}

// Count consistent placements of a line, capped at cap+1 (count > cap means "many").
function countPlacements(line, clue, cap) {
  const L = line.length;
  const k = clue.length;
  const { pe, pf, cnt } = S;
  pe[0] = 0; pf[0] = 0;
  for (let i = 0; i < L; i++) {
    pe[i + 1] = pe[i] + (line[i] === EMPTY ? 1 : 0);
    pf[i + 1] = pf[i] + (line[i] === FILLED ? 1 : 0);
  }
  const noEmpty = (a, b) => pe[b] - pe[a] === 0;
  const noFilled = (a, b) => pf[b] - pf[a] === 0;
  const W1 = L + 1;
  for (let i = 0; i <= L; i++) cnt[i] = noFilled(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) cnt[j * W1] = 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W1;
    const prev = (j - 1) * W1;
    for (let i = 1; i <= L; i++) {
      let c = 0;
      if (cnt[base + i - 1] > 0 && line[i - 1] !== FILLED) c += cnt[base + i - 1];
      const s = i - len;
      if (s >= 0 && noEmpty(s, i)) {
        if (j === 1) c += cnt[s];
        else if (s >= 1 && line[s - 1] !== FILLED) c += cnt[prev + s - 1];
      }
      cnt[base + i] = c > cap ? cap + 1 : c;
    }
  }
  return cnt[k * W1 + L];
}

// Enumerate consistent placements of a line (as arrays of block starts),
// at most `limit` of them. Uses the forward DP for pruning, plus explicit
// checks that every known FILLED cell is covered by a chosen block.
function enumPlacements(line, clue, limit) {
  const L = line.length;
  const k = clue.length;
  const { pe, pf, fwd } = S;
  pe[0] = 0; pf[0] = 0;
  for (let i = 0; i < L; i++) {
    pe[i + 1] = pe[i] + (line[i] === EMPTY ? 1 : 0);
    pf[i + 1] = pf[i] + (line[i] === FILLED ? 1 : 0);
  }
  const noEmpty = (a, b) => pe[b] - pe[a] === 0;
  const noFilled = (a, b) => pf[b] - pf[a] === 0;
  const W1 = L + 1;
  for (let i = 0; i <= L; i++) fwd[i] = noFilled(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) fwd[j * W1] = 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    for (let i = 1; i <= L; i++) {
      let ok = 0;
      if (fwd[j * W1 + i - 1] && line[i - 1] !== FILLED) ok = 1;
      else {
        const s = i - len;
        if (s >= 0 && noEmpty(s, i)) {
          if (j === 1) { if (fwd[s]) ok = 1; }
          else if (s >= 1 && line[s - 1] !== FILLED && fwd[(j - 1) * W1 + s - 1]) ok = 1;
        }
      }
      fwd[j * W1 + i] = ok;
    }
  }
  const out = [];
  const starts = new Int32Array(k);
  const rec = (j, pos) => {
    if (out.length >= limit) return;
    if (j === k) {
      if (pos > L + 1) return;
      if (noFilled(Math.min(pos, L), L)) out.push(Array.from(starts));
      return;
    }
    const len = clue[j];
    for (let s = pos; s + len <= L; s++) {
      if (out.length >= limit) return;
      if (!noEmpty(s, s + len)) continue;
      if (j > 0 && (s === 0 || line[s - 1] === FILLED)) continue;
      // No FILLED cell may sit uncovered in the gap [pos, s).
      if (pf[s] - pf[pos] !== 0) continue;
      // The cell right after this block is its separator: not FILLED.
      if (s + len < L && line[s + len] === FILLED) continue;
      const before = j === 0 ? fwd[s] : (s >= 1 && fwd[j * W1 + s - 1]);
      if (!before) continue;
      starts[j] = s;
      rec(j + 1, s + len + 1);
    }
  };
  rec(0, 0);
  return out;
}

// ------------------------------------------------------------- propagation
// Propagate grid to a fixed point using dirty row/column sets.
// Returns 'solved' | 'stuck' | 'contradiction'. `ctx.work` counts line solves.
function propagate(puzzle, grid, ctx, dirtyRows, dirtyCols) {
  const { width: W, height: H, rows, cols } = puzzle;
  const rowDirty = dirtyRows ?? new Uint8Array(H).fill(1);
  const colDirty = dirtyCols ?? new Uint8Array(W).fill(1);
  const rowBuf = new Int8Array(W);
  const rowOut = new Int8Array(W);
  const colBuf = new Int8Array(H);
  const colOut = new Int8Array(H);
  for (let more = true; more;) {
    more = false;
    for (let y = 0; y < H; y++) {
      if (!rowDirty[y]) continue;
      rowDirty[y] = 0;
      let unk = 0;
      for (let x = 0; x < W; x++) { rowBuf[x] = grid[y * W + x]; if (rowBuf[x] === UNKNOWN) unk++; }
      if (unk === 0) continue;
      ctx.work++;
      if (ctx.work > ctx.budget) return 'stuck';
      if (!solveLine(rowBuf, rows[y], rowOut)) return 'contradiction';
      for (let x = 0; x < W; x++) {
        if (rowOut[x] !== rowBuf[x]) { grid[y * W + x] = rowOut[x]; colDirty[x] = 1; more = true; }
      }
    }
    for (let x = 0; x < W; x++) {
      if (!colDirty[x]) continue;
      colDirty[x] = 0;
      let unk = 0;
      for (let y = 0; y < H; y++) { colBuf[y] = grid[y * W + x]; if (colBuf[y] === UNKNOWN) unk++; }
      if (unk === 0) continue;
      ctx.work++;
      if (ctx.work > ctx.budget) return 'stuck';
      if (!solveLine(colBuf, cols[x], colOut)) return 'contradiction';
      for (let y = 0; y < H; y++) {
        if (colOut[y] !== colBuf[y]) { grid[y * W + x] = colOut[y]; rowDirty[y] = 1; more = true; }
      }
    }
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
  return verify(puzzle, grid) ? 'solved' : 'contradiction';
}

function countUnknown(grid) {
  let n = 0;
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) n++;
  return n;
}

// Trial: copy grid, set one cell, propagate with dirty sets seeded on that cell.
function trial(puzzle, grid, cell, value, ctx) {
  const g = grid.slice();
  g[cell] = value;
  const { width: W, height: H } = puzzle;
  const dr = new Uint8Array(H);
  const dc = new Uint8Array(W);
  dr[(cell / W) | 0] = 1;
  dc[cell % W] = 1;
  const status = propagate(puzzle, g, ctx, dr, dc);
  return { grid: g, status };
}

// One full probing pass over every unknown cell: try both values with
// propagation; a contradicting side proves the other value, and cells both
// trials agree on are settled. Returns 'solved' | 'contradiction' |
// 'stuck' (budget out) | 'moved' | 'still' (no cell moved).
function probeAll(puzzle, grid, ctx) {
  let moved = false;
  for (let cell = 0; cell < grid.length; cell++) {
    if (grid[cell] !== UNKNOWN) continue;
    if (ctx.work > ctx.budget) return moved ? 'moved' : 'stuck';
    const a = trial(puzzle, grid, cell, FILLED, ctx);
    if (a.status === 'solved') { grid.set(a.grid); return 'solved'; }
    const b = trial(puzzle, grid, cell, EMPTY, ctx);
    if (b.status === 'solved' && a.status === 'contradiction') { grid.set(b.grid); return 'solved'; }
    if (ctx.work > ctx.budget) return moved ? 'moved' : 'stuck';
    if (a.status === 'contradiction' && b.status === 'contradiction') return 'contradiction';
    if (a.status === 'contradiction') { grid.set(b.grid); moved = true; }
    else if (b.status === 'contradiction') { grid.set(a.grid); moved = true; }
    else {
      for (let i = 0; i < grid.length; i++) {
        if (grid[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) {
          grid[i] = a.grid[i]; moved = true;
        }
      }
    }
  }
  return moved ? 'moved' : 'still';
}

// Most constrained line: among lines with the fewest unknown cells
// (within +2), the one with the fewest consistent placements.
// Returns {isRow, idx, unknowns, placements} or null when solved.
function pickLine(puzzle, grid) {
  const { width: W, height: H, rows, cols } = puzzle;
  let minUnk = Infinity;
  const buf = new Int8Array(Math.max(W, H));
  const unks = [];
  for (let y = 0; y < H; y++) {
    let n = 0;
    for (let x = 0; x < W; x++) if (grid[y * W + x] === UNKNOWN) n++;
    unks.push(n);
    if (n > 0 && n < minUnk) minUnk = n;
  }
  const cunks = [];
  for (let x = 0; x < W; x++) {
    let n = 0;
    for (let y = 0; y < H; y++) if (grid[y * W + x] === UNKNOWN) n++;
    cunks.push(n);
    if (n > 0 && n < minUnk) minUnk = n;
  }
  if (minUnk === Infinity) return null;
  let best = null;
  for (let y = 0; y < H; y++) {
    if (unks[y] === 0 || unks[y] > minUnk + 2) continue;
    for (let x = 0; x < W; x++) buf[x] = grid[y * W + x];
    const placements = countPlacements(buf, rows[y], 128);
    if (!best || placements < best.placements || (placements === best.placements && unks[y] < best.unknowns)) {
      best = { isRow: true, idx: y, unknowns: unks[y], placements };
    }
  }
  for (let x = 0; x < W; x++) {
    if (cunks[x] === 0 || cunks[x] > minUnk + 2) continue;
    for (let y = 0; y < H; y++) buf[y] = grid[y * W + x];
    const placements = countPlacements(buf, cols[x], 128);
    if (!best || placements < best.placements || (placements === best.placements && cunks[x] < best.unknowns)) {
      best = { isRow: false, idx: x, unknowns: cunks[x], placements };
    }
  }
  return best;
}

function getLine(puzzle, grid, isRow, idx) {
  const { width: W } = puzzle;
  if (isRow) return grid.subarray(idx * W, (idx + 1) * W);
  const col = new Int8Array(puzzle.height);
  for (let y = 0; y < puzzle.height; y++) col[y] = grid[y * W + idx];
  return col;
}

function setLine(puzzle, grid, isRow, idx, line) {
  const { width: W } = puzzle;
  if (isRow) { for (let x = 0; x < W; x++) grid[idx * W + x] = line[x]; }
  else { for (let y = 0; y < puzzle.height; y++) grid[y * W + idx] = line[y]; }
}

// ------------------------------------------------------------ DFS search
function dfs(puzzle, grid, ctx, depth) {
  if (ctx.work > ctx.budget) return 'stuck';
  let status = propagate(puzzle, grid, ctx);
  if (status !== 'stuck') return status;
  if (ctx.work > ctx.budget) return 'stuck';
  // Full probing at the root and shallow depths: repeat passes while they
  // move cells (at most 3 passes); a pass that moves nothing ends probing.
  if (depth === 0 || (depth === 1 && countUnknown(grid) <= 2000)) {
    for (let pass = 0; pass < 3; pass++) {
      const pr = probeAll(puzzle, grid, ctx);
      if (pr === 'solved' || pr === 'contradiction') return pr;
      if (pr === 'still' || pr === 'stuck') break;
      status = propagate(puzzle, grid, ctx);
      if (status !== 'stuck') return status;
      if (ctx.work > ctx.budget) return 'stuck';
    }
  }
  const pick = pickLine(puzzle, grid);
  if (!pick) return verify(puzzle, grid) ? 'solved' : 'contradiction';
  const { width: W } = puzzle;
  // Branch over the placements of the most constrained line when few.
  if (pick.placements > 0 && pick.placements <= 128) {
    const clue = pick.isRow ? puzzle.rows[pick.idx] : puzzle.cols[pick.idx];
    const line = getLine(puzzle, grid, pick.isRow, pick.idx);
    const placements = enumPlacements(line, clue, 128);
    for (const starts of placements) {
      if (ctx.work > ctx.budget) return 'stuck';
      const g = grid.slice();
      const full = new Int8Array(line.length).fill(EMPTY);
      for (let j = 0; j < starts.length; j++) {
        for (let t = 0; t < clue[j]; t++) full[starts[j] + t] = FILLED;
      }
      setLine(puzzle, g, pick.isRow, pick.idx, full);
      const r = dfs(puzzle, g, ctx, depth + 1);
      if (r === 'solved') { grid.set(g); return 'solved'; }
      if (ctx.work > ctx.budget) return 'stuck';
    }
    return 'contradiction';
  }
  // Otherwise branch on the first unknown cell of that line.
  const line = getLine(puzzle, grid, pick.isRow, pick.idx);
  let cell = -1;
  for (let i = 0; i < line.length; i++) {
    if (line[i] === UNKNOWN) { cell = pick.isRow ? pick.idx * W + i : i * W + pick.idx; break; }
  }
  if (cell < 0) return 'stuck';
  const clue = pick.isRow ? puzzle.rows[pick.idx] : puzzle.cols[pick.idx];
  const fillSum = clue.reduce((a, b) => a + b, 0);
  const order = fillSum * 2 >= line.length ? [FILLED, EMPTY] : [EMPTY, FILLED];
  for (const v of order) {
    if (ctx.work > ctx.budget) return 'stuck';
    const g = grid.slice();
    g[cell] = v;
    const r = dfs(puzzle, g, ctx, depth + 1);
    if (r === 'solved') { grid.set(g); return 'solved'; }
    if (ctx.work > ctx.budget) return 'stuck';
  }
  return 'contradiction';
}

// Per-instance work budget by size tier (line solves), fixed before the run.
// Calibrated on local timings (line-solve throughput ~28k/s): the large
// tier is capped so four large instances cannot eat the 60 s wall.
function budgetFor(puzzle) {
  const cells = puzzle.width * puzzle.height;
  if (cells <= 900) return 150000;
  if (cells <= 2500) return 400000;
  return 150000;
}

function solvePuzzle(puzzle) {
  const grid = new Int8Array(puzzle.width * puzzle.height);
  const ctx = { work: 0, budget: budgetFor(puzzle) };
  const status = dfs(puzzle, grid, ctx, 0);
  return { grid, solved: status === 'solved' && verify(puzzle, grid), work: ctx.work, budget: ctx.budget };
}

function main() {
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  for (const id of readdirSync(I).sort()) {
    const puzzle = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
    const { grid } = solvePuzzle(puzzle);
    const out = [];
    for (let y = 0; y < puzzle.height; y++) {
      let row = '';
      for (let x = 0; x < puzzle.width; x++) row += grid[y * puzzle.width + x] === FILLED ? '#' : '.';
      out.push(row);
    }
    mkdirSync(join(O, id), { recursive: true });
    writeFileSync(join(O, id, 'solution.txt'), out.join('\n') + '\n');
  }
}

main();
