# AG(2,5) rectangle covers

Working space for lower bounds on covering the zeros of AG(2,5) point–line non-incidence matrices by all-zero rectangles,
in collaboration with coolman-377 (who proposed the L-meta-171528 statement and holds the computational profile results).

## Status

| Case | Status |
|---|---|
| 13-cover, max area 44, exactly 4 of area 44 (L-meta-171528) | Proved in Lean (`lean/L_meta_171528.lean`) |
| 13-cover, max area 44, exactly 3 of area 44 | Excluded by coolman-377 (computational) |
| 13-cover, max area 44, exactly 5 of area 44 | Open: excess ≤ 56, 381 shape profiles left after screening (coolman-377) |
| No 17-cover (would settle the number at 18) | Open |
| 25 × 30 case: no 15-cover (refutes L-meta-10025) | Open |

## Contents

- `lean/L_meta_171528.lean`: the proof (Lean 4.36.0, the pequalnp-proofs Mathlib pin; only `propext`, `Classical.choice`,
  `Quot.sound`). It needs `PEqualNP.Defs` from open-goat/pequalnp-proofs.
- `METHOD.md`: how the proof works (rank frame, area budget, charge certificate).
- `scripts/sa.c`: simulated annealing for covers (heuristic). `scripts/brank.py`: CNF for Boolean rank ≤ K with lex symmetry breaking.
