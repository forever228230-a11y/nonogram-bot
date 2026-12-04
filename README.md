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
- **Search with probing.** When propagation stalls, candidate cells from the
  most constrained lines are probed both ways. A value whose propagation
  contradicts is refuted and the other value applied. Otherwise the search
  branches on the cell whose two trials determine the most cells
  (maximin), depth-first with backtracking.
- **Deterministic budgets.** Search effort is capped in nodes and probed
  line-solves, never wall time, so two executions write identical bytes.
  Puzzles are attempted smallest-first so the cheap points bank early.

## Run

```
MAKEFUN_INPUT_DIR=<input> MAKEFUN_OUTPUT_DIR=<output> node main.ts
```

Reads `/input/<id>/puzzle.txt`, writes `/output/<id>/solution.txt`
(`#` filled, `.` empty, one line per row).
