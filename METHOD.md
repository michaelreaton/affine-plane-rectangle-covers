# Method of the L-meta-171528 proof

Setting: 25 points of AG(2,5) against the 25 lines of five directions; M is the 0/1 zero pattern (point not on line).
Suppose 13 maximal all-zero rectangles of area ≤ 44, exactly four of area 44, cover the zeros.

1. **Rank frame.** Let S = M + E be the rectangle multiplicity matrix (E ≥ 0 is the excess). Center each of the five column
   groups and append one constant coordinate (the original row sum divided by √2000). The 25 transformed rows of M have Gram
   matrix 5I − B + J/5 (B = same group). Any fit of these rows inside a space of dimension ≤ 13 leaves total squared residual
   ≥ 40; the same holds for columns, so ≥ 80 combined (`frame_lower`).
2. **Per-row upper bound.** Fitting each transformed row of S by a scalar gives residual at most
   g(e,q) = (13440000q − 168000e²)/(2000(8400 + 840e + 1600q + e²)), where e is the row's total excess and q the sum of squared
   entry excesses (`row_error_bound`).
3. **Area budget.** 4·44 + 9·42 = 554 against 500 zeros gives total excess ≤ 54; with g(e,e²) ≤ 0.806e for all e and the
   sharper 1000·g(e,e²) ≤ 39999 − 806(54 − e) for e ≥ 9, this forces e ≤ 8 per
   row and limits the shapes to 4×11, 6×7, 4×10, 5×8, 3×13 (and transposes), with deficits from 42 on the nine smaller slots
   summing to ≤ 4. These follow from common-zero bounds of one, two and three points, without maximality.
4. **Charge certificate.** Each cell covered at least three times is charged an integer weight depending on the shapes of the
   rectangles covering it; charges cancel between rows and columns. A rational certificate bounds the sum of both residual
   upper bounds by 71.76 < 80: contradiction. Every local inequality is checked in the Lean kernel (`local_bound`,
   `cancel_credits`), split by leading shape and axis to keep peak memory down.

Next question (coolman-377): five rectangles of area 44 (excess ≤ 56). Does a certificate still give a residual bound < 80?

## Generalization: a rectangles of area 44 (toolkit/)

The same argument runs for any number `a` of area-44 rectangles in a 13-cover with all areas ≤ 44.
Only the constants change:

- Area budget: 44a + 42(13 − a) − 500 = 46 + 2a bounds the total excess X (54 for a = 4, 56 for a = 5).
  The frame gives X ≥ 50, so the deficits from 42 on the 13 − a smaller slots sum to at most 2a − 4, and every
  rectangle has area ≥ 46 − 2a (36 for a = 5: shapes 4×11, 6×7, 4×10, 5×8, 3×13, 3×12, 4×9, 6×6 and transposes).
- Per-vertex excess cap: g(e, e²) ≤ 0.806e for every e, and for e ≥ E + 1 the sharper
  1000·g(e, e²) ≤ 39999 − 806(X − e) holds, so one vertex with excess > E pushes one side's residual sum below 40.
  The linear bound gives E = 8 (a = 4), 11 (a = 5).
- Profiles: for each vertex, the multiset of shapes of the rectangles containing it, with widths summing to 20 + e,
  at most a area-44 shapes and deficit at most 2a − 4. For every partition of e into cell excesses r, each cell with
  r ≥ 2 is charged the minimum, over sub-multisets q of the profile with |q| = r + 1 whose other-axis widths fit under
  20 + E, of a shape-signature charge. The same cell appears in its row profile with charge +c(q) and in its column
  profile with −c(q), so all charges cancel.
- Certificate: an LP over profiles maximizes the total residual bound; its dual, scaled by 1000 and rounded
  (bases, per-shape payments, slot, anchor and cost budgets, heavy-cell charges), is re-checked exactly. The Lean
  kernel re-checks every profile inequality (`profilesCheck`), the per-slot payments (`paymentsCheck`) and the final
  sum (`finalBudget`).

| a | X ≤ | E | LP value | certificate in the Lean file | Lean theorem |
|---|---|---|---|---|---|
| 3 | 52 | 6 | 66.988 | 67.664 < 80 (`certs/a3.json`) | `AG25.Capped3` |
| 4 | 54 | 8 | 71.562 | 71.760 < 80 (accepted file) | L-meta-171528 |
| 5 | 56 | 11 | 74.622 | 74.766 < 80 (`certs/a5.json`) | `AG25.Capped5` |
| 6 | 58 | 13 | 76.063 | 76.226 < 80 (`certs/a6.json`) | `AG25.Capped6` |
| 7 | 60 | 15 | 75.902 | 76.010 < 80 (`certs/a7.json`) | `AG25.Tier7` |
| 8 | 62 | 17 | 75.726 | 75.836 < 80 (`certs/a8.json`) | `AG25.Tier8` |
| 9 | 64 | 19 | 75.520 | 75.660 < 80 (`certs/a9.json`) | `AG25.Tier9` |
| 10 | 66 | 21 | 74.913 | 75.057 < 80 (`certs/a10.json`) | `AG25.Tier10` |
| 11 | 68 | 23 | 74.306 | 74.477 < 80 (`certs/a11.json`) | `AG25.Tier11` |
| 12 | 70 | 25 | 73.699 | 73.842 < 80 (`certs/a12.json`) | `AG25.Tier12` |
| 13 | 72 | 27 | 72.701 | 72.794 < 80 (`certs/a13.json`) | `AG25.Tier13` |

The LP values in the table are from the current generators (`certgen.py` for a ≤ 6, `certfast.py` for a ≥ 7). The
committed certificates for a = 3, 4, 5 were produced by an earlier version of `certgen.py` in which the first heavy-cell
row shared an LP row with the deficit budget; their JSON `lp` fields (67.569, 71.758, 74.622) record that version's LP.
They are valid (the exact checker and the Lean kernel accept them), only not optimal. The corrected generator gives
certificates 67.069 (a = 3), 71.689 (a = 4) and 74.741 (a = 5). The certificates for a = 2 and a = 6..13 come from the
current generators. Each value of a needs its own LP to come out below 80; that is not automatic.

The small counts need no charges. For a = 0 and a = 1 the area budget alone (13 slots of at most 42, except a of 44:
546 and 548 against 500 zeros) leaves total excess below the 50 the frame forces (`AG25.Capped0`, `AG25.Capped1`).
For a = 2 the profile constraints are infeasible; the elastic LP (penalised slack on the count rows) gives a certificate
with nonzero heavy-cell charges (six signatures) and final value −31.679 < 80
(`certs/a2.json`, `AG25.Capped2`).

## All counts at once (`AG25.CappedAll`)

A 13-cover has at most 13 rectangles of area 44, so the fourteen statements above (one per a = 0..13, identical except
for the count) combine by `interval_cases` into one theorem with no hypothesis on the count: no 13-cover of the zeros
by maximal all-zero rectangles of area ≤ 44 exists.

## Scaling to a = 13: tiered profile checks

For a ≥ 7 the profile count grows from 5894 per side (a = 7) to 457327 (a = 13), and the original per-profile check
(every partition of the excess e, every sub-multiset of the profile) is out of reach of the kernel. The files
`AG25_Tier{7..13}.lean` (from `toolkit/emit_tiered.py`) keep the same statement and soundness skeleton and change only
how the per-profile inequality is established:

1. Charges are stored per signature length (a binary search tree for each length), so `lowAt r`, the least charge over
   all signatures of length r + 1, bounds `minCharge` from below for every profile (`lowAt_le_minCharge`).
   `worstAt e`, the maximum over all partitions of e of the score minus the summed `lowAt` values, is checked once for
   every e (`worstCheck`). A profile with `worstAt e ≤ base + payments` is done without looking at partitions.
2. Otherwise a partition-free bound: with ρ the least charge-per-unit-excess over the profile's sub-multisets, the
   score is at most the score at q = e² with all charges replaced by e·ρ (score monotonicity, Σ r² ≤ e²).
3. Only the profiles that fail both (a few hundred per side even at a = 13) get the original full check.

The profile enumeration in the kernel is pruned by the anchor and cost budgets as well as by width (at a = 13 this cuts
the enumerated lists from about 1.5·10¹¹ to 4.6·10⁵). The certificates come from `toolkit/certfast.py`, a column
generation with a warm-started LP and an exact integer checker in the Lean semantics; each was also accepted by the Lean
kernel, and a = 7, 8, 9 were also re-checked by the original pure-Python checker (`certgen.verify`).

