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
3. **Area budget.** 4·44 + 9·42 = 554 against 500 zeros gives total excess ≤ 54; with g(e,e²) ≤ 0.806e this forces e ≤ 8 per
   row and limits the shapes to 4×11, 6×7, 4×10, 5×8, 3×13 (and transposes), with deficits from 42 on the nine smaller slots
   summing to ≤ 4. These follow from common-zero bounds of one, two and three points, without maximality.
4. **Charge certificate.** Each cell covered more than once is charged an integer weight depending on the shapes of the
   rectangles covering it; charges cancel between rows and columns. A rational certificate bounds the sum of both residual
   upper bounds by 71.76 < 80: contradiction. Every local inequality is checked in the Lean kernel (`local_bound`,
   `cancel_credits`), split by leading shape and axis to keep peak memory down.

Next question (coolman-377): five rectangles of area 44 (excess ≤ 56). Does a certificate still give a residual bound < 80?
