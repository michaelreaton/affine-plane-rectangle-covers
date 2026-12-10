# Uncapped 25×25: exploration and negative results

Question (coolman-377): extend the area-capped result (`AG25.CappedAll`) to the uncapped five-direction matrix, i.e. no
13-cover of the 500 zeros by maximal all-zero rectangles of any area. That would close the one-tight-class branch of the
hypothetical affine 17-cover. **Status: open.** The profile-LP formulations tried here do not close it.
None of this is in Lean; the LP values are exploratory floating-point values (the default per-vertex excess cap
comes from a floating-point dynamic program, `rescert.emax_dp`).

## Setting

Of the 160,500 maximal rectangles, 10,200 have area above 44: 5×10 and 10×5 (100 each, area 50), 7×7 (1000, 49),
6×8 and 8×6 (1500 each, 48), 5×9 and 9×5 (3000 each, 45). Under the stabilizer of the direction set (order 2000),
the 7×7 and the 5×10 rectangles are single orbits.

Split on b = number of rectangles of area at least 45 and a = number of area 44. b = 0 is the capped theorem. With
cost 42 − area (area ≤ 42), 50 − area (area ≥ 45) and 0 (area 44), the frame's total area ≥ 550 becomes one
nonnegative budget, Σ cost ≤ 2a + 8b − 4. The total excess is at most 46 + 2a + 8b (150 at b = 13, against 72 in
the capped case).

## Profile LP with one big rectangle (b = 1)

`certu.py A B` is the LP of `toolkit/certfast.py` with the big shapes and a big-count row. With b = 0 it reproduces
the capped LP exactly (a = 7: 75.90161, 5894 profiles per side). LP values (exploration only, no integer certificate):

| a | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 12 |
|---|---|---|---|---|---|---|---|---|---|---|
| LP | 66.455 | 74.692 | 78.538 | 80.782 | 82.761 | 84.026 | 85.026 | 85.779 | 86.067 | 83.078 |

Among the completed runs the LP is below 80 only for a ≤ 2; the runs for a = 9..11 were started but produced no
final value (1.4M profiles per side at a = 9, 2.7M at a = 10). At a = 12, fixing the type of the big rectangle gives
75.252 (`--big 5x9,9x5`), 77.658 (`--big 6x8,8x6`), 80.731 (`--big 5x10,10x5`) and 83.078 (`--big 7x7`).

Memory: the profile × signature containment cache is kept as sparse per-signature hit lists (density about 0.2%);
the dense cache of `certfast.py` grows to hundreds of GB at a = 10.

## Things that did not help

- **Sharper per-vertex bound** (`certu.py --score2`). Exactly, |T E|² = q − Q/5 + e²/2000 with Q = Σ_d e_d² (block
  excesses), and Q ≥ max(q, balanced split of e over the 5 blocks). The proved bound uses Q ≥ q. Valid, but the LP
  barely moves (a = 12: 83.078 → 82.980): its worst profiles concentrate the excess.
- **Peeling the big rectangle B** (`peel.py`). S − B has rank ≤ 12 and covers M − B with the same excess matrix.
  The Ky Fan threshold rises (7×7: 83.12 instead of 80), but the centred rows inside B grow (squared norm 6.08
  instead of 4.2), and the LP is 109.97 (a = 12) / 101.78 (a = 3). Down-weighting the vertices inside B (weight w)
  does not close the gap: at a = 12 the threshold and LP are 45.29 and 69.69 at w = 0.5, 31.20 and 60.65 at
  w = 0. Keeping the rows of M with the rank-12 threshold 90 gives 107.87 (a = 12) and 113.89 (a = 6).

## Search (heuristic or inconclusive)

- Simulated annealing over all 160,500 maximal rectangles (`../scripts/sa.c`, 8 seeds × 2·10⁸ steps): the best
  observed 13-, 14- and 15-rectangle sets leave 33, 20 and 11 zeros uncovered (heuristic; no lower bound).
- CP-SAT (`cpsat13.py`): K = 15 without side constraints, no answer in 300 s; K = 13 with total area ≥ 550, every
  direction meeting at least 5 rectangles (tight-class reduction) and symmetry breaking at one zero, no answer after
  about 35 minutes on 48 workers (stopped).

So, as far as these formulations go, a proof of the uncapped case needs a stronger lower bound than the
residual-frame profile LP.
