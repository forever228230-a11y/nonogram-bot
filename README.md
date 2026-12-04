# nonogram-bot

A nonogram solver for make.fun's "Build the best nonogram solver" bounty
(nonogram-solver-01-run-20261202). One TypeScript entrypoint, no dependencies.

## How it works

- **Exact line solving.** Each row/column clue becomes a small automaton of
  (block, run-length) states. A forward/backward dynamic program over the
  line determines, for every cell, whether some placement consistent with
  the line's current cells fills it and whether some placement leaves it
  empty. A cell with only one possibility is forced.
- **Propagation.** Forced cells dirty their crossing lines; lines are
  re-solved to a fixed point.
- **Probing.** Before search, every unknown cell is tried both ways: a
  value whose propagation contradicts is refuted, and cells determined
  the same way by both trials are forced. Rounds repeat until nothing
  new is forced. On the practice set this alone reduces the 44x43
  puzzle from 1,874 unknown cells to 26.
- **Search with lookahead.** At each node a counting DP ranks the most
  constrained lines. All cells of the tightest line are trialled both
  ways (refutations and common consequences force cells without
  branching); when a line has at most 24 placements left, the search
  branches over them, first forcing the intersection of the surviving
  branches. Otherwise it branches on the trialled cell whose two
  sides determine the most cells.
- **Deterministic budgets.** Probing and search effort are capped in
  line-solves, never wall time, so two executions write identical
  bytes. Budgets scale with puzzle area (see
  OPTIMIZATION-2026-12-04.md): 60+ puzzles get a strict small budget
  and still write a well-formed grid when unsolved, so they cannot
  endanger the 60 s set wall. Puzzles are attempted smallest-first so
  the cheap points bank early.

## Run

```
MAKEFUN_INPUT_DIR=<input> MAKEFUN_OUTPUT_DIR=<output> node main.ts
```

Reads `/input/<id>/puzzle.txt`, writes `/output/<id>/solution.txt`
(`#` filled, `.` empty, one line per row).
