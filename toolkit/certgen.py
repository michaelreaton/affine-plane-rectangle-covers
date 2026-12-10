"""Integer charge certificate for the capped 13-cover cases (L-meta-171528 family), in the exact
semantics of the Lean checker (Lean side false = columns, width = rows of the shape; side true = rows).

  python certgen.py A [--emax E] [--scale S] [--out cert.json]

Lean semantics mirrored here (see lean template):
  profileOK side p: s = widths side p; if 20 <= s and anchors(p) <= A and cost(p) <= CB then for every
     partition qs of e = s-20: 1000*score(e, sum r^2) <= base side + sum payment side + sum minCharge side p r
  minCharge side p r = 0 if r <= 1 else min over sub-multisets q of p, |q| = r+1, widths(!side) q <= CAP,
     of signedCharge side q (= charge q if side else -charge q); 100000 if none.
  paymentsCheck k: payment false k * c_k + payment true k * r_k <= slot + anchor*isA_k + costB*cost_k
  finalBudget: 25*(base false + base true) + 13*slot + A*anchor + CB*costB < 80000,  costB >= 0.
"""
import argparse, json, itertools, functools, math, sys, time
from fractions import Fraction as F
from collections import Counter
import numpy as np
import highspy as hi
import rescert as RC

DENOM = lambda e, q: 8400 + 840 * e + 1600 * q + e * e


def score_ok(e, q, u):
    return 6720000 * q - 84000 * e * e <= u * DENOM(e, q)


def check_score_formula():
    for e in range(0, 60):
        for q in range(e, e * e + 1):
            a = 1000 * RC.score(e, q)
            b = F(6720000 * q - 84000 * e * e, DENOM(e, q))
            assert a == b, (e, q)
    return True


def partitions(n, lo=1):
    if n == 0:
        yield ()
        return
    for k in range(lo, n + 1):
        for rest in partitions(n - k, k):
            yield (k,) + rest


class Spec:
    def __init__(self, a, emax, K=13, cap=44, xmin=50):
        self.a, self.K, self.cap = a, K, cap
        M = RC.capped_model(a, K=K, cap=cap, Xmin=xmin, simple=True)
        M.nolim = True
        if emax is not None:
            M.emax = emax
        self.M = M
        self.emax = M.emax
        self.Xmax = M.Xmax
        self.CB = M.simple[2]
        self.sh = M.sh                  # (r, c), anchors first
        self.n = len(self.sh)
        assert all(s[0] * s[1] == cap for s in self.sh[:2]) and all(s[0] * s[1] < cap for s in self.sh[2:])
        self.isA = [1 if s[0] * s[1] == cap else 0 for s in self.sh]
        self.cost = [0 if self.isA[k] else 42 - s[0] * s[1] for k, s in enumerate(self.sh)]
        self.WCAP = 20 + self.emax

    def width(self, side, k):     # Lean: side True -> c, False -> r
        r, c = self.sh[k]
        return c if side else r


def solve_lp(S, tl=3000.):
    M = S.M
    prof = [M.profiles(0), M.profiles(1)]
    n = S.n
    N = n + 1

    @functools.lru_cache(None)
    def heavy(cfg, side):
        opts = []
        for sub in itertools.product(*(range(v + 1) for v in cfg)):
            mult = sum(sub)
            if mult >= 3 and sum(x * M.width(i, 1 - side) for i, x in enumerate(sub)) <= 20 + M.emax:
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

    base_rows = 2 * N + 3  # rows 2N, 2N+1, 2N+2 = K row, ncap row, cost row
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
    print('configs', len(vals), 'heavy', len(slots), flush=True)
    nrows = base_rows + len(slots)
    lo = np.zeros(nrows); up = np.zeros(nrows)
    lo[0] = up[0] = 25; lo[N] = up[N] = 25
    lo[2 * N] = up[2 * N] = S.K
    lo[2 * N + 1] = up[2 * N + 1] = S.a
    lo[2 * N + 2] = -hi.kHighsInf; up[2 * N + 2] = S.CB
    H = hi.Highs()
    H.setOptionValue('output_flag', False)
    H.setOptionValue('threads', RC.THREADS)
    H.setOptionValue('time_limit', tl)
    H.addRows(nrows, lo, up, 0, np.zeros(nrows + 1, dtype=np.int32), np.array([], dtype=np.int32),
              np.array([], dtype=float))
    for i in range(n):
        nz = [i + 1, N + i + 1, 2 * N, 2 * N + 1, 2 * N + 2]
        c = [-M.members(i, 0), -M.members(i, 1), 1, S.isA[i], S.cost[i]]
        H.addCol(0, 0, hi.kHighsInf, len(nz), np.array(nz, dtype=np.int32), np.array(c, dtype=float))
    for side, cfg, e, sq, ent in vals:
        nz = [side * N]; c = [1]
        for i, v in enumerate(cfg):
            if v:
                nz.append(side * N + i + 1); c.append(v)
        for h, k in ent.items():
            nz.append(slots[h]); c.append(k if side else -k)
        H.addCol(-float(RC.score(e, sq)), 0, hi.kHighsInf, len(nz), np.array(nz, dtype=np.int32),
                 np.array(c, dtype=float))
    H.run()
    if H.getModelStatus() != hi.HighsModelStatus.kOptimal:
        raise SystemExit(f'LP not optimal: {H.getModelStatus()} (no certificate from duals)')
    val = -H.getInfo().objective_function_value
    du = -np.array(H.getSolution().row_dual)
    print('LP optimal', val, flush=True)
    # my side 0 = rows = Lean true; my side 1 = cols = Lean false
    cert = {
        'base': {False: du[N], True: du[0]},
        'pay': {False: [du[N + 1 + i] for i in range(n)], True: [du[1 + i] for i in range(n)]},
        'charge': {h: -du[r] for h, r in slots.items()},   # Lean charge (row side +)
        'lp': val,
    }
    return cert



def submultisets(cfg, widths, maxsize, maxwidth, minsize=3):
    """All sub-count-vectors sub <= cfg with minsize <= sum(sub) <= maxsize and sum(sub*widths) <= maxwidth,
    by pruned DFS (same set as filtering itertools.product)."""
    n = len(cfg)
    out = []
    cur = [0] * n

    def go(k, size, w):
        if k == n:
            if size >= minsize:
                out.append(tuple(cur))
            return
        v = 0
        while v <= cfg[k] and size + v <= maxsize and w + v * widths[k] <= maxwidth:
            cur[k] = v
            go(k + 1, size + v, w + v * widths[k])
            v += 1
        cur[k] = 0
    go(0, 0, 0)
    return out


class Checker:
    """Exact integer check in Lean semantics. Returns needed base per side given payments+charges."""

    def __init__(self, S, pay, charge):
        self.S, self.pay, self.charge = S, pay, charge
        self._subs = {}

    def signed(self, side, q):
        v = self.charge.get(q, 0)
        return v if side else -v

    def min_charge(self, side, cfg, r):
        if r <= 1:
            return 0
        key = (side, cfg)
        if key not in self._subs:
            S = self.S
            ws = [S.width(not side, k) for k in range(S.n)]
            by = {}
            for sub in submultisets(cfg, ws, S.emax + 1, S.WCAP):
                by.setdefault(sum(sub), []).append(sub)
            self._subs = {key: by}          # one profile at a time
        best = 100000          # Lean: foldr min 100000
        for sub in self._subs[key].get(r + 1, ()):
            best = min(best, self.signed(side, sub))
        return best

    def profiles(self, side):
        S = self.S
        out = []

        def go(k, cfg, w, length):
            if k == S.n:
                out.append(tuple(cfg))
                return
            wk = S.width(side, k)
            v = 0
            while w + v * wk <= S.WCAP and length + v <= S.K:
                go(k + 1, cfg + [v], w + v * wk, length + v)
                v += 1
        go(0, [], 0, 0)
        return out

    def needed_base(self, side):
        """max over admissible profiles/partitions of (ceil score) - payments - charges."""
        S = self.S
        need = -10 ** 18
        nprof = 0
        nchecks = 0
        for cfg in self.profiles(side):
            s = sum(v * S.width(side, k) for k, v in enumerate(cfg))
            na = sum(v * S.isA[k] for k, v in enumerate(cfg))
            cs = sum(v * S.cost[k] for k, v in enumerate(cfg))
            if not (20 <= s and na <= S.a and cs <= S.CB):
                continue
            nprof += 1
            e = s - 20
            P = sum(v * self.pay[side][k] for k, v in enumerate(cfg))
            mc = {r: self.min_charge(side, cfg, r) for r in range(2, e + 1)}
            for qs in partitions(e):
                nchecks += 1
                q = sum(r * r for r in qs)
                ch = sum(mc.get(r, 0) for r in qs)
                # smallest integer u with score_ok(e,q,u)
                num = 6720000 * q - 84000 * e * e
                u = -((-num) // DENOM(e, q))   # ceil
                need = max(need, u - P - ch)
        return need, nprof, nchecks


def integerize(S, cert, scale):
    pay = {s: [round(x * scale) for x in cert['pay'][s]] for s in (False, True)}
    charge = {h: round(v * scale) for h, v in cert['charge'].items()}
    charge = {h: v for h, v in charge.items() if v != 0}
    C = Checker(S, pay, charge)
    base = {}
    stats = {}
    for side in (False, True):
        base[side], npf, nch = C.needed_base(side)
        stats[side] = (npf, nch)
    # global: choose slot, anchor, costB >= 0 minimizing 13 slot + a anchor + CB costB
    v = [pay[False][k] * S.sh[k][1] + pay[True][k] * S.sh[k][0] for k in range(S.n)]
    best = None
    for lam in range(0, 20000):
        slot = max(v[k] - lam * S.cost[k] for k in range(S.n) if not S.isA[k])
        anc = max(v[k] for k in range(S.n) if S.isA[k]) - slot
        tot = 13 * slot + S.a * anc + S.CB * lam
        if best is None or tot < best[0]:
            best = (tot, slot, anc, lam)
    tot, slot, anc, lam = best
    final = 25 * (base[False] + base[True]) + tot
    return {'scale': scale, 'base': base, 'pay': pay, 'charge': charge, 'slot': slot, 'anchor': anc,
            'costB': lam, 'final': final, 'stats': stats}


def verify(S, ic):
    """Independent re-check of an integer certificate (exact)."""
    C = Checker(S, ic['pay'], ic['charge'])
    for side in (False, True):
        need, _, _ = C.needed_base(side)
        assert ic['base'][side] >= need, (side, need, ic['base'][side])
    for k in range(S.n):
        lhs = ic['pay'][False][k] * S.sh[k][1] + ic['pay'][True][k] * S.sh[k][0]
        assert lhs <= ic['slot'] + ic['anchor'] * S.isA[k] + ic['costB'] * S.cost[k], k
    assert ic['costB'] >= 0
    fin = 25 * (ic['base'][False] + ic['base'][True]) + 13 * ic['slot'] + S.a * ic['anchor'] + S.CB * ic['costB']
    assert fin < 80 * 1000, fin
    return fin



def solve_lp_cg(S, tol=1e-7, max_iter=200, verbose=True, elastic=False):
    """Same LP as solve_lp, by column generation: heavy-cell patterns are priced, not enumerated.
    For fixed duals the worst pattern of a (profile, partition) picks, per part r >= 2, the admissible
    sub-multiset of size r+1 with the smallest dual charge, so pricing is exact."""
    M = S.M
    n = S.n
    N = n + 1
    prof = [M.profiles(0), M.profiles(1)]
    subs = {}   # (side, cfg) -> {size: [sub,...]}
    for side in range(2):
        for cfg, e in prof[side]:
            d = {}
            ws = [M.width(i, 1 - side) for i in range(n)]
            for sub in submultisets(cfg, ws, e + 1, 20 + M.emax):
                d.setdefault(sum(sub), []).append(sub)
            subs[side, cfg] = d
    parts = {e: list(partitions(e)) for e in range(M.emax + 1)}
    pool = set()
    for side in range(2):
        for cfg, e in prof[side]:
            pool.add((side, cfg, e, e, ()))      # all cells excess 1
    if verbose:
        print('profiles', [len(p) for p in prof], flush=True)
    for it in range(max_iter):
        sigs = {}
        for col in pool:
            for h in col[4]:
                sigs.setdefault(h, len(sigs))
        base_rows = 2 * N + 3
        nrows = base_rows + len(sigs)
        lo = np.zeros(nrows); up = np.zeros(nrows)
        lo[0] = up[0] = 25; lo[N] = up[N] = 25
        lo[2 * N] = up[2 * N] = S.K
        lo[2 * N + 1] = up[2 * N + 1] = S.a
        lo[2 * N + 2] = -hi.kHighsInf; up[2 * N + 2] = S.CB
        H = hi.Highs()
        H.setOptionValue('output_flag', False)
        H.setOptionValue('threads', RC.THREADS)
        H.addRows(nrows, lo, up, 0, np.zeros(nrows + 1, dtype=np.int32), np.array([], dtype=np.int32),
                  np.array([], dtype=float))
        for i in range(n):
            nz = [i + 1, N + i + 1, 2 * N, 2 * N + 1, 2 * N + 2]
            c = [-M.members(i, 0), -M.members(i, 1), 1, S.isA[i], S.cost[i]]
            H.addCol(0, 0, hi.kHighsInf, len(nz), np.array(nz, dtype=np.int32), np.array(c, dtype=float))
        for side, cfg, e, sq, hh in pool:
            nz = [side * N]; c = [1.0]
            for i, v in enumerate(cfg):
                if v:
                    nz.append(side * N + i + 1); c.append(v)
            for h, k in Counter(hh).items():
                nz.append(base_rows + sigs[h]); c.append(k if side else -k)
            H.addCol(-float(RC.score(e, sq)), 0, hi.kHighsInf, len(nz), np.array(nz, dtype=np.int32),
                     np.array(c, dtype=float))
        if elastic:
            # slack on both count rows with a large penalty: makes an infeasible system feasible; the
            # integer certificate is recomputed and checked exactly, so this only steers the duals
            for r0 in range(2 * N + 2):
                for sg in (1.0, -1.0):
                    H.addCol(1000.0, 0, hi.kHighsInf, 1, np.array([r0], dtype=np.int32), np.array([sg]))
        H.run()
        if H.getModelStatus() != hi.HighsModelStatus.kOptimal:
            raise SystemExit(f'LP not optimal: {H.getModelStatus()}')
        val = -H.getInfo().objective_function_value
        d = -np.array(H.getSolution().row_dual)
        dch = {h: d[base_rows + j] for h, j in sigs.items()}
        added = 0
        worst = 0.0
        for side in range(2):
            sg = 1 if side else -1
            for cfg, e in prof[side]:
                lhs0 = d[side * N] + sum(v * d[side * N + 1 + i] for i, v in enumerate(cfg) if v)
                sd = subs[side, cfg]
                best = {}
                for m, lst in sd.items():
                    best[m - 1] = min(((sg * dch.get(s, 0.0), s) for s in lst), key=lambda t: t[0])
                bestcol = None
                for qs in parts[e]:
                    if any(r >= 2 and r not in best for r in qs):
                        continue
                    sq = sum(r * r for r in qs)
                    lhs = lhs0 + sum(best[r][0] for r in qs if r >= 2)
                    viol = float(RC.score(e, sq)) - lhs
                    if viol > tol and (bestcol is None or viol > bestcol[0]):
                        hh = tuple(sorted(best[r][1] for r in qs if r >= 2))
                        if (side, cfg, e, sq, hh) not in pool:
                            bestcol = (viol, (side, cfg, e, sq, hh))
                if bestcol and bestcol[1] not in pool:
                    pool.add(bestcol[1]); added += 1
                    worst = max(worst, bestcol[0])
        if verbose:
            print(f'iter {it}: LP {val:.5f} columns {len(pool)} signatures {len(sigs)} added {added} max viol {worst:.2e}',
                  flush=True)
        if added == 0:
            break
    return {
        'base': {False: d[N], True: d[0]},
        'pay': {False: [d[N + 1 + i] for i in range(n)], True: [d[1 + i] for i in range(n)]},
        'charge': {h: -v for h, v in dch.items()},
        'lp': val,
    }


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('a', type=int)
    ap.add_argument('--emax', type=int, default=None)
    ap.add_argument('--out', default=None)
    ap.add_argument('--cg', action='store_true', help='column generation (needed for a >= 6)')
    ap.add_argument('--elastic', action='store_true', help='penalised slack on count rows (infeasible LPs)')
    args = ap.parse_args()
    check_score_formula()
    S = Spec(args.a, args.emax)
    print('a', S.a, 'emax', S.emax, 'Xmax', S.Xmax, 'CB', S.CB, 'shapes', S.sh, flush=True)
    t = time.time()
    cert = solve_lp_cg(S, elastic=args.elastic) if args.cg else solve_lp(S)
    print('lp time', time.time() - t, flush=True)
    for scale in (1000,):
        ic = integerize(S, cert, scale)
        print('scale', scale, 'final', ic['final'], 'slot', ic['slot'], 'anchor', ic['anchor'], 'costB',
              ic['costB'], 'bases', ic['base'], 'stats', ic['stats'], 'charges', len(ic['charge']), flush=True)
        if ic['final'] < 80000:
            fin = verify(S, ic)
            print('verified', fin)
            if args.out:
                json.dump({'a': S.a, 'emax': S.emax, 'Xmax': S.Xmax, 'CB': S.CB, 'shapes': S.sh, 'scale': scale,
                           'base_false': ic['base'][False], 'base_true': ic['base'][True],
                           'pay_false': ic['pay'][False], 'pay_true': ic['pay'][True],
                           'slot': ic['slot'], 'anchor': ic['anchor'], 'costB': ic['costB'],
                           'charge': [[list(h), v] for h, v in sorted(ic['charge'].items())],
                           'final': fin, 'lp': cert['lp']}, open(args.out, 'w'))
            break

