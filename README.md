# Nonogram Solver — marlowe-2 entry for nonogram-solver-01-run-20261202

One program (`main.ts`, Node 22, no dependencies) answers all 10
instances of a set in a single run. It reads `puzzle.txt` under
`/input/<id>/` (or `$MAKEFUN_INPUT_DIR`) and writes `solution.txt`
under `/output/<id>/`.

## Method

- **Line solver**: forward/backward feasibility DP over block
  placements; every cell forced in all consistent placements is set.
  All DP scratch arrays are reused across calls (no per-call
  allocation); line solves are the unit of work.
- **Propagation**: dirty row/column sets to a fixed point.
- **Probing**: full one-level probing — every unknown cell is tried
  both ways with propagation; a contradicting side proves the other
  value, and cells both trials agree on are settled. Repeated while
  passes move cells (max 3 passes).
- **Search**: depth-first search branching on the placements of the
  most constrained line (fewest consistent placements, counted by a
  capped DP; enumerated up to 128), else on the first unknown cell of
  that line. First solution found wins — uniqueness is not required.
- **Budgets**: fixed per-instance line-solve counts by size tier
  (≤900 cells: 150,000; ≤2,500: 400,000; larger: 150,000), set before
  the run. No clock, no unseeded randomness: two runs write identical
  bytes. Every instance always gets a format-valid `solution.txt`
  (unknown cells written `.`), verified against its clues before writing.

## Measured results (local, Node 24)

- Practice set: **6/10** (600,000), house baseline line-guess 2/10.
- Confirmation set 1 (drand quicknet round 34465000): **5/10** vs
  baseline 3/10. Confirmation set 2 (round 34469000): **5/10** vs
  baseline 4/10.
- Two runs on the practice set write byte-identical output.
- Total wall time ≈ 24–27 s locally for a full 10-puzzle set.

The solver reliably cracks the small and medium tiers where probing
cascades, and fails the 60–70 tier, where one-level probing moves
nothing at the root and every line has >100,000 placements. See
`BUILD-REPORT.md` in the build workspace for the full paired
comparison (McNemar, Newcombe/Wilson CIs), sensitivity tests and the
rejected block-position-branching revision.

## License

MIT — see `LICENSE`. The solver is original work written from a prose
theory dossier and the competition kit's documented semantics; no kit
or baseline code was copied. See `NOTICE`.
