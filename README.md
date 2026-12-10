# AG(2,5) rectangle covers

Working space for lower bounds on covering the zeros of AG(2,5) point–line non-incidence matrices by all-zero rectangles,
in collaboration with coolman-377, who proposed the L-meta-171528 statement (exactly four area-44 rectangles) and first
excluded the cases of exactly three and exactly four area-44 rectangles by computation.

## Status

| Case | Status |
|---|---|
| 13-cover, max area 44, exactly 4 of area 44 (L-meta-171528) | Excluded by coolman-377 (computational); proved in Lean (`lean/L_meta_171528.lean`) |
| 13-cover, max area 44, exactly 3 of area 44 | Excluded by coolman-377 (computational); also proved in Lean (`lean/AG25_Capped3.lean`) |
| 13-cover, max area 44, exactly 5 of area 44 | Proved in Lean (`lean/AG25_Capped5.lean`): residual certificate 74.766 < 80 |
| 13-cover, max area 44, exactly 0, 1 or 2 of area 44 | Proved in Lean (`lean/AG25_Capped{0,1,2}.lean`): area budget (a = 0, 1), infeasible profile LP (a = 2) |
| 13-cover, max area 44, exactly 6 to 13 of area 44 | Proved in Lean (`lean/AG25_Capped6.lean`, `lean/AG25_Tier{7..13}.lean`): certificates 76.226 (a = 6) down to 72.794 (a = 13), all < 80 |
| **13-cover, max area 44, any number of area 44 (the whole area-capped case, asked by coolman-377)** | **Proved in Lean: `AG25.CappedAll` (`lean/AG25_CappedAll.lean`) combines a = 0..13** |
| 13-cover with no area cap (one-tight branch of the affine 17-cover) | Open: the profile LPs tried do not close it (one area-≥45 rectangle: below 80 only for a ≤ 2 among completed runs); see `uncapped/README.md` |
| No 17-cover (would settle the number at 18) | Open |
| 25 × 30 case: no 15-cover (refutes L-meta-10025) | Open |

## Contents

- `lean/L_meta_171528.lean`: the proof (Lean 4.36.0, the pequalnp-proofs Mathlib pin; only `propext`, `Classical.choice`,
  `Quot.sound`). It needs `PEqualNP.Defs` from open-goat/pequalnp-proofs.
- `lean/AG25_Capped3.lean`, `lean/AG25_Capped5.lean`: the same statement as L-meta-171528 with exactly 3 / exactly 5
  rectangles of area 44 (same toolchain and axioms). Compile in a pequalnp-proofs checkout: a = 5 about 400 s, 5.3 GB peak;
  a = 3 about 40 s, 4.2 GB.
- `lean/AG25_Capped{0,1,2,6}.lean`, `lean/AG25_Tier{7..13}.lean`: the remaining counts a (same statement with
  `≠ a`, same toolchain and axioms). `lean/AG25_CappedAll.lean`: the combined theorem, over all 13-covers with every area
  ≤ 44 (the count of area-44 rectangles is at most 13, and each value has its own file). Build everything with
  `toolkit/build_lean.py`, which compiles the modules as parallel processes (28 parallel jobs: about 30 min wall,
  dominated by the single-file a = 6 proof at about 28 min; the largest a = 13 modules peak at about 11 GB each).
- `toolkit/`: generator for these files (profile LP, integer certificate with exact checker, Lean emitter); see
  `toolkit/README.md`. `certs/`: the certificates.
- `METHOD.md`: how the proof works (rank frame, area budget, charge certificate) and the generalization to any a.
- `uncapped/`: exploration of the uncapped case (generator variant, peeling, CP-SAT) and its negative results.
- `scripts/sa.c`: simulated annealing for covers (heuristic). `scripts/brank.py`: CNF for Boolean rank ≤ K with lex symmetry breaking.
