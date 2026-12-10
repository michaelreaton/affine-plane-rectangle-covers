"""Fast column generation + fast exact integer check for the capped certificates (same LP as
certgen.solve_lp_cg, same Lean semantics as certgen.Checker).

What makes it fast:
  * one HiGHS model for the whole run; new signature rows and new columns are appended, so every
    solve after the first is warm-started instead of rebuilt cold;
  * no sub-multiset enumeration: only signatures that carry a (dual) charge matter. For a profile p
    and size m, minCharge = min( min over charged signatures q <= p of size m, 0 if p has an
    admissible size-m sub-multiset without a charge, 100000 if it has none ). Admissible counts per
    (profile, size) come from one vectorised DP; containment of charged signatures is a numpy test;
  * partitions of each excess e are a fixed matrix, so pricing and the integer check are matrix
    products per excess group;
  * pricing adds up to TOPK violated columns per profile per round.
The exact check here is integer arithmetic; certgen.verify (the original pure-Python checker) is still
run on the result as an independent second check.

  python certfast.py A [--emax E] [--elastic] [--topk K] --out certs/aA.json
"""
import argparse, json, time
from collections import Counter
import numpy as np
import highspy as hi
import rescert as RC
import certgen as CG

BIG = 1.0e6


def part_table(emax):
    """Per excess e: matrix of part counts (nparts x (emax+1)) and sum of squares."""
    tab = {}
    for e in range(emax + 1):
        ps = list(CG.partitions(e))
        Pm = np.zeros((len(ps), emax + 1), dtype=np.int64)
        for j, qs in enumerate(ps):
            for r in qs:
                Pm[j, r] += 1
        sq = (Pm * (np.arange(emax + 1) ** 2)).sum(1)
        tab[e] = (Pm, sq)
    return tab


def enum_profiles(S, side_lean):
    """Exactly the Lean profile set: count vectors with sum width(side) <= 20+emax, length <= K, then
    20 <= width sum, anchors <= a, cost <= CB (anchor/cost limits are monotone, so applied while growing).
    Returns (cfg int16 array, e array)."""
    n = S.n
    w = np.array([S.width(side_lean, k) for k in range(n)], dtype=np.int64)
    isA = np.array(S.isA, dtype=np.int64); cost = np.array(S.cost, dtype=np.int64)
    rows = np.zeros((1, n), dtype=np.int16)
    W = np.zeros(1, dtype=np.int64); L = W.copy(); NA = W.copy(); CS = W.copy()
    for k in range(n):
        parts = []
        for v in range(0, S.K + 1):
            m = (W + v * w[k] <= S.WCAP) & (L + v <= S.K) & (NA + v * isA[k] <= S.a) & (CS + v * cost[k] <= S.CB)
            if not m.any():
                break
            r = rows[m].copy(); r[:, k] = v
            parts.append((r, W[m] + v * w[k], L[m] + v, NA[m] + v * isA[k], CS[m] + v * cost[k]))
        rows = np.concatenate([p[0] for p in parts]); W = np.concatenate([p[1] for p in parts])
        L = np.concatenate([p[2] for p in parts]); NA = np.concatenate([p[3] for p in parts])
        CS = np.concatenate([p[4] for p in parts])
    keep = W >= 20
    return rows[keep], (W[keep] - 20)


def admissible_counts(cfgs, ws, maxsize, maxwidth, chunk=40000):
    """cnt[p, m] = number of sub-multisets of profile p with size m (0..maxsize) and width sum <= maxwidth."""
    if len(cfgs) > chunk:
        return np.concatenate([admissible_counts(cfgs[s:s + chunk], ws, maxsize, maxwidth, chunk)
                               for s in range(0, len(cfgs), chunk)])
    P, n = cfgs.shape
    cnt = np.zeros((P, maxsize + 1, maxwidth + 1), dtype=np.int64)
    cnt[:, 0, 0] = 1
    for k in range(n):
        wk = ws[k]
        top = int(cfgs[:, k].max()) if P else 0
        if top == 0:
            continue
        new = cnt.copy()
        for v in range(1, top + 1):
            if v > maxsize or v * wk > maxwidth:
                break
            sel = np.flatnonzero(cfgs[:, k] >= v)       # only profiles holding >= v of this shape
            new[sel, v:, v * wk:] += cnt[sel, :maxsize + 1 - v, :maxwidth + 1 - v * wk]
        cnt = new
    return cnt.sum(2)


class Side:
    """Profiles of one side (certgen.solve_lp_cg convention: side 0 = rows = Lean true)."""

    def __init__(self, S, side, profs):
        M = S.M
        self.side = side
        cfg, e = profs
        self.cfg = np.asarray(cfg, dtype=np.int64).reshape(len(e), S.n)
        self.cfg8 = self.cfg.astype(np.int8)
        self.e = np.asarray(e, dtype=np.int64)
        self.ws_other = np.array([M.width(i, 1 - side) for i in range(S.n)], dtype=np.int64)
        self.maxsize = S.emax + 1
        self.wcap = 20 + S.emax
        self.adm = admissible_counts(self.cfg, self.ws_other, self.maxsize, self.wcap)
        self.groups = {int(e): np.flatnonzero(self.e == e) for e in np.unique(self.e)}
        self._cont = np.zeros((len(self.cfg), 0), dtype=bool)

    def contains_cached(self, Q):
        """contains(Q) for a signature list that only ever grows (rows are appended)."""
        k = self._cont.shape[1]
        if len(Q) > k:
            self._cont = np.concatenate([self._cont, self.contains(Q[k:])], axis=1)
        return self._cont[:, :len(Q)]

    def contains(self, Q):
        """(P x len(Q)) bool: signature q is a sub-multiset of the profile and admissible on this side."""
        if len(Q) == 0:
            return np.zeros((len(self.cfg), 0), dtype=bool)
        ok = (Q @ self.ws_other) <= self.wcap
        out = np.zeros((len(self.cfg), len(Q)), dtype=bool)
        for j in np.flatnonzero(ok):          # per signature: AND over its support only
            sup = np.flatnonzero(Q[j])
            m = self.cfg8[:, sup[0]] >= Q[j, sup[0]]
            for k in sup[1:]:
                m &= self.cfg8[:, k] >= Q[j, k]
            out[:, j] = m
        return out


def min_charge_table(sd, Q, vals, inf_value, cached=False):
    """mc[p, r] for r = 0..maxsize-1 (size r+1): min signed value over contained signatures, 0 if an
    uncharged admissible sub-multiset exists, inf_value if none. r <= 1 -> 0. Also returns argmin index
    (-1 when the minimum is the uncharged 0 or nothing)."""
    P = len(sd.cfg)
    R = sd.maxsize
    sizes = Q.sum(1) if len(Q) else np.zeros(0, dtype=np.int64)
    cont = sd.contains_cached(Q) if cached else sd.contains(Q)
    mc = np.full((P, R), np.inf)
    arg = np.full((P, R), -1, dtype=np.int64)
    ncont = np.zeros((P, R + 1), dtype=np.int64)
    for m in range(3, R + 1):
        idx = np.flatnonzero(sizes == m)
        if len(idx) == 0:
            continue
        step = max(1, 50_000_000 // len(idx))
        for s0 in range(0, P, step):
            c = cont[s0:s0 + step, idx]
            ncont[s0:s0 + step, m] = c.sum(1)
            v = np.where(c, vals[idx][None, :], np.inf)
            j = v.argmin(1)
            mm = v[np.arange(len(c)), j]
            mc[s0:s0 + step, m - 1] = mm
            arg[s0:s0 + step, m - 1] = np.where(np.isfinite(mm), idx[j], -1)
    for m in range(3, R + 1):
        r = m - 1
        unch = sd.adm[:, m] > ncont[:, m]
        use0 = unch & ~(mc[:, r] <= 0)
        mc[use0, r] = 0
        arg[use0, r] = -1
        none = sd.adm[:, m] == 0
        mc[none, r] = inf_value
        arg[none, r] = -1
    mc[:, :2] = 0
    arg[:, :2] = -1
    return mc, arg


def needed_base_fast(S, side_lean, pay, charge, tab):
    """Exact integer version of certgen.Checker.needed_base (side given in Lean convention)."""
    side = 0 if side_lean else 1
    M = S.M
    profs = enum_profiles(S, side_lean)
    sd = Side(S, side, profs)
    keys = list(charge.keys())
    Q = np.array(keys, dtype=np.int64).reshape(len(keys), S.n)
    sgn = 1 if side_lean else -1
    vals = np.array([sgn * charge[h] for h in keys], dtype=np.float64)
    mc, _ = min_charge_table(sd, Q, vals, 100000)
    mc = np.minimum(mc, 100000).astype(np.int64)      # Lean's minCharge folds min from 100000
    Ppay = sd.cfg @ np.array(pay[side_lean], dtype=np.int64)
    need = -10 ** 18
    nchecks = 0
    for e, rows in sd.groups.items():
        Pm, sq = tab[e]
        num = 6720000 * sq - 84000 * e * e
        den = 8400 + 840 * e + 1600 * sq + e * e
        u = -((-num) // den)
        step = max(1, 20_000_000 // len(sq))
        for s0 in range(0, len(rows), step):
            rr = rows[s0:s0 + step]
            ch = mc[rr][:, :e + 1] @ Pm[:, :e + 1].T          # (rows x parts), exact int
            need = max(need, int((u[None, :] - ch - Ppay[rr][:, None]).max()))
        nchecks += len(rows) * len(sq)
    return need, len(sd.e), nchecks


def integerize_fast(S, cert, scale, tab):
    pay = {s: [round(x * scale) for x in cert['pay'][s]] for s in (False, True)}
    charge = {h: round(v * scale) for h, v in cert['charge'].items()}
    charge = {h: v for h, v in charge.items() if v != 0}
    base, stats = {}, {}
    for side in (False, True):
        base[side], npf, nch = needed_base_fast(S, side, pay, charge, tab)
        stats[side] = (npf, nch)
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


def concrete_uncharged(cfg, ws, m, wcap, taken):
    """Some admissible sub-multiset of cfg of size m that is not in `taken` (DFS, stops at first)."""
    n = len(cfg)
    cur = [0] * n

    def go(k, size, w):
        if size == m:
            t = tuple(cur)
            return t if t not in taken else None
        if k == n:
            return None
        v = min(cfg[k], m - size)
        while v >= 0:
            if w + v * ws[k] <= wcap:
                cur[k] = v
                r = go(k + 1, size + v, w + v * ws[k])
                if r is not None:
                    return r
            v -= 1
        cur[k] = 0
        return None
    return go(0, 0, 0)


def solve_lp_cg_fast(S, tol=1e-7, max_iter=500, verbose=True, elastic=False, topk=4):
    M = S.M
    n = S.n
    N = n + 1
    t0 = time.time()
    sides = [Side(S, s, enum_profiles(S, s == 0)) for s in range(2)]   # LP side 0 = Lean true
    tab = part_table(S.emax)
    score_f = {e: np.array([float(RC.score(e, int(q))) for q in tab[e][1]]) for e in tab}
    if verbose:
        print('profiles', [len(sd.cfg) for sd in sides], 'setup %.1fs' % (time.time() - t0), flush=True)
    base_rows = 2 * N + 3
    sig_index = {}          # sub tuple -> row offset
    sig_list = []
    H = hi.Highs()
    H.setOptionValue('output_flag', False)
    H.setOptionValue('threads', RC.THREADS)
    lo = np.zeros(base_rows); up = np.zeros(base_rows)
    lo[0] = up[0] = 25; lo[N] = up[N] = 25
    lo[2 * N] = up[2 * N] = S.K
    lo[2 * N + 1] = up[2 * N + 1] = S.a
    lo[2 * N + 2] = -hi.kHighsInf; up[2 * N + 2] = S.CB
    H.addRows(base_rows, lo, up, 0, np.zeros(base_rows + 1, dtype=np.int32), np.array([], dtype=np.int32),
              np.array([], dtype=float))
    for i in range(n):
        nz = [i + 1, N + i + 1, 2 * N, 2 * N + 1, 2 * N + 2]
        c = [-M.members(i, 0), -M.members(i, 1), 1, S.isA[i], S.cost[i]]
        H.addCol(0, 0, hi.kHighsInf, len(nz), np.array(nz, dtype=np.int32), np.array(c, dtype=float))
    if elastic:
        for r0 in range(2 * N + 2):
            for sg in (1.0, -1.0):
                H.addCol(1000.0, 0, hi.kHighsInf, 1, np.array([r0], dtype=np.int32), np.array([sg]))
    pool = set()

    def add_columns(cols):
        new_sigs = []
        for side, cfg, e, sq, hh in cols:
            for h in hh:
                if h not in sig_index:
                    sig_index[h] = len(sig_list); sig_list.append(h); new_sigs.append(h)
        if new_sigs:
            k = len(new_sigs)
            H.addRows(k, np.zeros(k), np.zeros(k), 0, np.zeros(k + 1, dtype=np.int32),
                      np.array([], dtype=np.int32), np.array([], dtype=float))
        costs, starts, idx, val = [], [], [], []
        for side, cfg, e, sq, hh in cols:
            starts.append(len(idx))
            idx.append(side * N); val.append(1.0)
            for i, v in enumerate(cfg):
                if v:
                    idx.append(side * N + i + 1); val.append(float(v))
            for h, k in Counter(hh).items():
                idx.append(base_rows + sig_index[h]); val.append(float(k if side else -k))
            costs.append(-float(RC.score(e, sq)))
            pool.add((side, cfg, e, sq, hh))
        nc = len(cols)
        H.addCols(nc, np.array(costs), np.zeros(nc), np.full(nc, hi.kHighsInf), len(idx),
                  np.array(starts, dtype=np.int32), np.array(idx, dtype=np.int32), np.array(val))

    add_columns([(s, tuple(int(x) for x in sd.cfg[p]), int(sd.e[p]), int(sd.e[p]), ())
                 for s, sd in enumerate(sides) for p in range(len(sd.cfg))])
    # signature containment is recomputed per round only for the current signature set (cheap in numpy)
    for it in range(max_iter):
        t1 = time.time()
        H.run()
        if H.getModelStatus() != hi.HighsModelStatus.kOptimal:
            raise SystemExit(f'LP not optimal: {H.getModelStatus()}')
        t_lp = time.time() - t1
        val = -H.getInfo().objective_function_value
        d = -np.array(H.getSolution().row_dual)
        dsig = d[base_rows:base_rows + len(sig_list)]
        Q = np.array(sig_list, dtype=np.int64).reshape(len(sig_list), n)
        t2 = time.time()
        new_cols = []
        worst = 0.0
        taken = set(sig_list)
        fresh = {}
        for side, sd in enumerate(sides):
            sg = 1.0 if side else -1.0
            mc, arg = min_charge_table(sd, Q, sg * dsig, BIG, cached=True)
            lhs0 = d[side * N] + sd.cfg @ d[side * N + 1: side * N + 1 + n]
            for e, rows in sd.groups.items():
                Pm, sq = tab[e]
                sc = score_f[e]
                step = max(1, 20_000_000 // len(sc))
                for s0 in range(0, len(rows), step):
                  rr = rows[s0:s0 + step]
                  V = sc[None, :] - lhs0[rr][:, None] - mc[rr][:, :e + 1] @ Pm[:, :e + 1].T
                  for li in np.flatnonzero((V > tol).any(1)):
                    p = rr[li]
                    row = V[li]
                    order = np.argsort(-row)[:topk]
                    cfg = tuple(int(x) for x in sd.cfg[p])
                    for j in order:
                        if row[j] <= tol:
                            break
                        hh = []
                        for r in range(2, e + 1):
                            for _ in range(int(Pm[j, r])):
                                a = arg[p, r]
                                if a >= 0:
                                    hh.append(sig_list[a])
                                else:
                                    if (side, p, r) not in fresh:
                                        fresh[side, p, r] = concrete_uncharged(cfg, sd.ws_other, r + 1, sd.wcap, taken)
                                    h = fresh[side, p, r]
                                    assert h is not None
                                    hh.append(h)
                        col = (side, cfg, e, int(sq[j]), tuple(sorted(hh)))
                        if col not in pool:
                            new_cols.append(col); pool.add(col)
                            worst = max(worst, float(row[j]))
        t_pr = time.time() - t2
        if verbose:
            print(f'iter {it}: LP {val:.5f} columns {len(pool)} signatures {len(sig_list)} added {len(new_cols)} '
                  f'max viol {worst:.2e} lp {t_lp:.1f}s price {t_pr:.1f}s', flush=True)
        if not new_cols:
            break
        pool.difference_update(new_cols)
        add_columns(new_cols)
    return {
        'base': {False: d[N], True: d[0]},
        'pay': {False: [d[N + 1 + i] for i in range(n)], True: [d[1 + i] for i in range(n)]},
        'charge': {h: -dsig[j] for j, h in enumerate(sig_list)},
        'lp': val,
    }, tab


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('a', type=int)
    ap.add_argument('--emax', type=int, default=None)
    ap.add_argument('--out', default=None)
    ap.add_argument('--elastic', action='store_true')
    ap.add_argument('--topk', type=int, default=4)
    ap.add_argument('--no-slow-verify', action='store_true', help='skip the original pure-Python re-check')
    args = ap.parse_args()
    CG.check_score_formula()
    S = CG.Spec(args.a, args.emax)
    print('a', S.a, 'emax', S.emax, 'Xmax', S.Xmax, 'CB', S.CB, 'nshapes', S.n, flush=True)
    t = time.time()
    cert, tab = solve_lp_cg_fast(S, elastic=args.elastic, topk=args.topk)
    print('lp time %.1f' % (time.time() - t), flush=True)
    t = time.time()
    ic = integerize_fast(S, cert, 1000, tab)
    print('integerize %.1fs final' % (time.time() - t), ic['final'], 'slot', ic['slot'], 'anchor', ic['anchor'],
          'costB', ic['costB'], 'bases', ic['base'], 'stats', ic['stats'], 'charges', len(ic['charge']), flush=True)
    if ic['final'] >= 80000:
        raise SystemExit('no certificate: final >= 80000')
    if not args.no_slow_verify:
        t = time.time()
        fin = CG.verify(S, ic)
        print('verified (original checker) %d in %.1fs' % (fin, time.time() - t), flush=True)
    else:
        fin = ic['final']
    if args.out:
        json.dump({'a': S.a, 'emax': S.emax, 'Xmax': S.Xmax, 'CB': S.CB, 'shapes': S.sh, 'scale': 1000,
                   'base_false': ic['base'][False], 'base_true': ic['base'][True],
                   'pay_false': ic['pay'][False], 'pay_true': ic['pay'][True],
                   'slot': ic['slot'], 'anchor': ic['anchor'], 'costB': ic['costB'],
                   'charge': [[list(h), v] for h, v in sorted(ic['charge'].items())],
                   'final': fin, 'lp': cert['lp']}, open(args.out, 'w'))
        print('wrote', args.out)
