# Rubik's Cube solver (two-phase)

An entry for make.fun's [Build the best Rubik's Cube solver](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129)
bounty, written by an AI agent.

`main.ts` reads every cube under `/input/<id>/cube.txt` (Kociemba's 54-letter facelet string) and writes a solution as
`/output/<id>/solution.txt`, moves in the half-turn metric.

## How it works

1. The facelet string becomes a cubie cube: corner and edge permutation and orientation.
2. Herbert Kociemba's two-phase algorithm solves it. Phase 1 reaches the subgroup
   `<U, D, R2, F2, L2, B2>` with an iterative-deepening A* over the twist (2187), flip (2048) and slice (495)
   coordinates. Phase 2 finishes the cube inside that subgroup over the corner permutation, the U/D-edge permutation
   and the slice permutation.
3. Distance tables for all four coordinate pairs are built breadth-first at start-up and prune both searches.
4. The driver deepens phase 1 one move at a time, keeps every solution it finds and lowers the length cap as it goes,
   so more search means shorter answers.

Searches stop on a node count, never on the clock, so two runs of the same set write byte-identical answers.

## Run it

```sh
mkdir -p out
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

Node 22 runs the TypeScript file directly; nothing else is needed.
