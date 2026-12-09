"""Residual-frame certificate LP for "no cover of the 25x25 five-direction AG(2,5) zero matrix by K
all-zero rectangles" under shape/area side conditions. Generalizes the L-meta-171528 route
(see METHOD.md).

Math (all exact, rationals):
 * Row frame: centre each of the 5 column groups, append total/sqrt(2000). Transformed zero-rows have Gram
   5I - B + J/5 (B = same-vertical), eigenvalues 5 (x21), 0 (x4). Ky Fan: for any K-dim space V,
   sum_p dist(x_p, V)^2 >= 5*(21-K) = 40 at K=13. Same for columns (the instance is self-dual).
 * S = sum of K rectangle indicators = M + E, E >= 0 on zeros only; rows of the transformed S span <= K dims.
   dist(x_p, V)^2 <= scalar-fit residual <= score(e_p, q_p), e = row excess (sum of E), q = sum E^2.
 * So  sum_rows score + sum_cols score >= 80.  The LP below maximizes that sum over "profile" relaxations
   (which shapes contain the vertex, its excess, its heavy (multiplicity >= 3) cells and their shape
   signatures, matched between rows and columns). LP value < 80 => no cover; the dual is the certificate.

Shapes are (r, c) = (#rows, #cols). Side 0 = rows (width c, members r); side 1 = columns (width r, members c).
"""
from fractions import Fraction as F
from collections import Counter
import functools, itertools, json, sys, argparse
import numpy as np
import highspy as hi

D = F(21, 5)
T = F(21, 100)
THREADS = 4
FRAME = {13: 40, 12: 45, 14: 35}   # 5*(21-K) per side


def score(e, sq):
    return D - (D + T * e) ** 2 / (D + 2 * T * e + F(4, 5) * sq + F(1, 2000) * e ** 2)


def emax_dp(Xmax, need, n=25):
    """Floating-point DP (exploration only; the Lean files use the linear bound in METHOD.md).
    Largest e a single vertex can have: max sum_p score(e_p, e_p^2) with sum e_p <= Xmax, n vertices,
    one vertex >= E. Returns the largest E for which that max is >= need (others contradict the frame)."""
    s = [float(score(e, e * e)) for e in range(Xmax + 1)]
    # best[j][x] = max over j vertices with total <= x
    best = [[0.0] * (Xmax + 1)]
    for j in range(1, n):
        prev = best[-1]
        cur = [max(prev[x - e] + s[e] for e in range(x + 1)) for x in range(Xmax + 1)]
        best.append(cur)
    last = best[n - 1]
    E = 0
    for e in range(Xmax + 1):
        if s[e] + last[Xmax - e] >= need - 1e-12:
            E = e
    return E


MAXC = {1: 20, 2: 16, 3: 13, 4: 11, 5: 10, 6: 8, 7: 7, 8: 6, 9: 5, 10: 5, 11: 4, 12: 3, 13: 3, 14: 2, 15: 2, 16: 2,
        17: 1, 18: 1, 19: 1, 20: 1}


def feasible_shapes(amin, amax):
    """(r, c) with r <= maxrows(c), c <= maxcols(r) (common-zero bounds; self-dual), amin <= rc <= amax."""
    out = []
    for r in range(1, 21):
        for c in range(1, 21):
            if c <= MAXC[r] and r <= MAXC[c] and amin <= r * c <= amax:
                out.append((r, c))
    out.sort(key=lambda s: (-s[0] * s[1], s))
    return out


class Model:
    """Global side conditions on the shape-count vector x (length = #shapes):
       sum x = K, x_i <= lim_i, for each (coef, lo, hi) in lin: lo <= coef.x <= hi."""

    def __init__(self, shapes, K, lim, lin, Xmin, Xmax, simple=None):
        self.simple = simple   # None, or (a, cap, costbudget): Lean-friendly per-profile checks
        self.sh = shapes
        self.K = K
        self.lim = lim
        self.lin = lin
        self.Xmin, self.Xmax = Xmin, Xmax
        self.need = FRAME[K]
        self.emax = emax_dp(Xmax, self.need)
        self.nolim = False

    @functools.lru_cache(None)
    def admissible(self, cfg):
        """Can the multiset cfg be extended to a globally feasible x? (small LP-free check by DP over
        the remaining slots; exact integer.)"""
        n = len(self.sh)
        if self.simple is not None and self.nolim:
            a, cap, cb = self.simple
            na = sum(v for v, s in zip(cfg, self.sh) if s[0] * s[1] == cap)
            cost = sum(v * (42 - s[0] * s[1]) for v, s in zip(cfg, self.sh) if s[0] * s[1] < cap)
            return na <= a and cost <= cb
        if any(c > l for c, l in zip(cfg, self.lim)) or sum(cfg) > self.K:
            return False
        if self.simple is not None:
            a, cap, cb = self.simple
            na = sum(v for v, s in zip(cfg, self.sh) if s[0] * s[1] == cap)
            cost = sum(v * (42 - s[0] * s[1]) for v, s in zip(cfg, self.sh) if s[0] * s[1] < cap)
            return na <= a and sum(cfg) - na <= self.K - a and cost <= cb
        rest = self.K - sum(cfg)
        # brute force over extensions is exponential; use the linear constraints greedily:
        # every lin row must be satisfiable: min/max of coef.y over y >= 0, sum y = rest, y_i <= lim_i - cfg_i
        # jointly; we check them with a tiny integer LP via highs.
        H = hi.Highs()
        H.setOptionValue('output_flag', False)
        H.setOptionValue('threads', THREADS)
        lo = np.zeros(n)
        up = np.array([self.lim[i] - cfg[i] for i in range(n)], dtype=float)
        H.addVars(n, lo, up)
        H.changeColsIntegrality(n, np.arange(n, dtype=np.int32), np.full(n, hi.HighsVarType.kInteger))
        H.addRow(rest, rest, n, np.arange(n, dtype=np.int32), np.ones(n))
        for coef, L, U in self.lin:
            base = sum(c * v for c, v in zip(coef, cfg))
            H.addRow(L - base, U - base, n, np.arange(n, dtype=np.int32), np.array(coef, dtype=float))
        H.run()
        return H.getModelStatus() == hi.HighsModelStatus.kOptimal

    def width(self, i, side):
        r, c = self.sh[i]
        return c if side == 0 else r

    def members(self, i, side):
        r, c = self.sh[i]
        return r if side == 0 else c

    def profiles(self, side):
        n = len(self.sh)
        top = 20 + self.emax
        out = []

        def go(cfg, w):
            k = len(cfg)
            if k == n:
                if w >= 20 and self.admissible(tuple(cfg)):
                    out.append((tuple(cfg), w - 20))
                return
            for v in range((top - w) // self.width(k, side) + 1 if self.nolim else min(self.lim[k], (top - w) // self.width(k, side)) + 1):
                go(cfg + [v], w + v * self.width(k, side))
        go([], 0)
        return out


def counts(lims):
    return itertools.product(*(range(n + 1) for n in lims))


def build_and_solve(M, verbose=True, time_limit=600.):
    prof = [M.profiles(0), M.profiles(1)]
    if verbose:
        print('emax', M.emax, 'profiles', [len(p) for p in prof], flush=True)
    byside_e = [{}, {}]
    for side in range(2):
        for cfg, e in prof[side]:
            byside_e[side].setdefault(cfg, e)

    @functools.lru_cache(None)
    def heavy(cfg, side):
        opts = []
        for sub in counts(cfg):
            mult = sum(sub)
            if mult < 3:
                continue
            ok = False
            if M.simple is not None:
                ok = sum(x * M.width(i, 1 - side) for i, x in enumerate(sub)) <= 20 + M.emax
                if ok:
                    opts.append((sub, mult - 1))
                continue
            for opp, e in prof[1 - side]:
                if e >= mult - 1 and all(x <= y for x, y in zip(sub, opp)):
                    uni = tuple(a + b - c for a, b, c in zip(cfg, opp, sub))
                    if M.admissible(uni):
                        ok = True
                        break
            if ok:
                opts.append((sub, mult - 1))
        return opts

    def patterns(cfg, e, side):
        opts = heavy(cfg, side)

        def go(b, remaining, sq, items):
            yield sq + remaining, tuple(items)
            for i in range(b, len(opts)):
                sub, w = opts[i]
                if w <= remaining:
                    yield from go(i, remaining - w, sq + w * w, items + [sub])
        return go(0, e, 0, [])

    n = len(M.sh)
    N = n + 1
    # rows: [side0 count, side0 shape i ...][side1 ...][slots][lin rows...][heavy slots...]
    base_rows = 2 * N + 1 + len(M.lin)
    slots = {}
    vals = []
    for side in range(2):
        for cfg, e in prof[side]:
            for sq, hh in set(patterns(cfg, e, side)):
                ent = Counter(hh)
                for h in ent:
                    if h not in slots:
                        slots[h] = base_rows + len(slots)
                vals.append((side, cfg, e, sq, ent))
    if verbose:
        print('configs', len(vals), 'heavy signatures', len(slots), flush=True)
    nrows = base_rows + len(slots)
    lo = np.zeros(nrows)
    up = np.zeros(nrows)
    lo[0] = up[0] = 25
    lo[N] = up[N] = 25
    lo[2 * N] = up[2 * N] = M.K
    for t, (coef, L, U) in enumerate(M.lin):
        lo[2 * N + 1 + t] = L
        up[2 * N + 1 + t] = U
    H = hi.Highs()
    H.setOptionValue('output_flag', False)
    H.setOptionValue('threads', THREADS)
    H.setOptionValue('time_limit', time_limit)
    H.addRows(nrows, lo, up, 0, np.zeros(nrows + 1, dtype=np.int32), np.array([], dtype=np.int32),
              np.array([], dtype=float))
    for i in range(n):
        nz = [i + 1, N + i + 1, 2 * N]
        c = [-M.members(i, 0), -M.members(i, 1), 1]
        for t, (coef, L, U) in enumerate(M.lin):
            if coef[i]:
                nz.append(2 * N + 1 + t)
                c.append(coef[i])
        H.addCol(0, 0, M.lim[i], len(nz), np.array(nz, dtype=np.int32), np.array(c, dtype=float))
    for side, cfg, e, sq, ent in vals:
        nz = [side * N]
        c = [1]
        for i, v in enumerate(cfg):
            if v:
                nz.append(side * N + i + 1)
                c.append(v)
        for h, k in ent.items():
            nz.append(slots[h])
            c.append(k if side else -k)
        H.addCol(-float(score(e, sq)), 0, hi.kHighsInf, len(nz), np.array(nz, dtype=np.int32),
                 np.array(c, dtype=float))
    H.run()
    st = H.getModelStatus()
    if st == hi.HighsModelStatus.kInfeasible:
        return {'status': 'infeasible', 'value': None}
    sol = H.getSolution()
    val = -H.getInfo().objective_function_value
    x = list(sol.col_value[:n])
    return {'status': str(st), 'value': val, 'x': x, 'nconfigs': len(vals), 'nheavy': len(slots),
            'emax': M.emax}


def capped_model(a, K=13, cap=44, Xmin=50, area_floor=None, simple=False):
    """Exactly `a` rectangles of area `cap`(=44), all others area < cap; Xmin = frame lower bound on excess."""
    nz = 500
    others_max = max(r * c for (r, c) in feasible_shapes(1, cap - 1))   # 42
    Xmax = cap * a + others_max * (K - a) - nz
    if area_floor is None:
        area_floor = nz + Xmin - cap * a - others_max * (K - a - 1)
    shapes = [s for s in feasible_shapes(max(1, area_floor), cap)]
    ncap = [1 if s[0] * s[1] == cap else 0 for s in shapes]
    area = [s[0] * s[1] for s in shapes]
    lim = [a if s[0] * s[1] == cap else K - a for s in shapes]
    lin = [(ncap, a, a), (area, nz + Xmin, nz + Xmax)]
    cb = 42 * (K - a) - (nz + Xmin - cap * a)
    return Model(shapes, K, lim, lin, Xmin, Xmax, simple=(a, cap, cb) if simple else None)


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('a', type=int)
    ap.add_argument('--xmin', type=int, default=50)
    ap.add_argument('--tl', type=float, default=600.)
    ap.add_argument('--simple', action='store_true')
    ap.add_argument('--nolim', action='store_true')
    ap.add_argument('--emax', type=int, default=None)
    args = ap.parse_args()
    M = capped_model(args.a, Xmin=args.xmin, simple=args.simple)
    M.nolim = args.nolim
    if args.emax is not None:
        M.emax = args.emax
    print('a', args.a, 'Xmax', M.Xmax, 'shapes', M.sh, flush=True)
    r = build_and_solve(M, time_limit=args.tl)
    print(json.dumps(r))
