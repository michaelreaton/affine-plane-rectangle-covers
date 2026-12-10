"""Peeled residual LP (exploration). A 13-cover with exactly one big rectangle B (area >= 45): S' = S - B has
rank <= 12 and S' = (M - B) + E with the SAME excess E as the full cover (E on B's cells = multiplicity - 1).
Frame: Ky Fan for the transformed rows / columns of M - B with K = 12 gives kappa_rows + kappa_cols.
Vertices outside B keep score(e, q). A vertex inside B (its profile contains the big shape) has
  x' = T(z - 1_{C_B}),  D = |x'|^2 = sum_d [(4-c_d) - (4-c_d)^2/5] + (20-c)^2/2000,
  L = <x', T E> = sum_d [o_d (1+c_d)/5 - i_d (4-c_d)/5] + (20-c) e/2000   (o = excess outside B, i = inside),
  N = |T E|^2 <= 4q/5 + e^2/2000,  residual <= D - (D+L)^2/(D+2L+N),  maximised over every L >= L_min.
Worst case i = e (all of the vertex's excess on B's cells).
usage: peel.py A SHAPE (e.g. 7x7) [--lp-only]"""
import os, sys, time, argparse
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "toolkit"))
import numpy as np
import core
import certu as U
import certgen as CG

ap = argparse.ArgumentParser()
ap.add_argument('a', type=int); ap.add_argument('shape')
ap.add_argument('--orbit', type=int, default=0)
ap.add_argument('--w', type=float, default=1.0, help='weight of the vertices inside B')
ap.add_argument('--keepM', action='store_true', help='rows of M itself, rank-12 subspace of S - B (threshold 90)')
a = ap.parse_args()
if a.keepM and a.w != 1.0:
    ap.error('--keepM uses the unweighted threshold 90; it cannot be combined with --w')
shape = tuple(int(t) for t in a.shape.split('x'))
I = core.Instance((0, 1, 2, 3, 4)); pc = lambda v: bin(v).count('1')
dirof = [core.LINES[j][0] for j in I.colids]
G = core.stabilizer(I.dirs)
reps, seen = [], set()
for R, C in I.concepts():
    if (pc(R), pc(C)) != shape or (R, C) in seen:
        continue
    reps.append((R, C))
    for pp, cp in G:
        seen.add((sum(1 << pp[q] for q in range(25) if R >> q & 1), sum(1 << cp[q] for q in range(25) if C >> q & 1)))
R_B, C_B = reps[a.orbit]
Mm = np.array([[I.rows[p] >> j & 1 for j in range(25)] for p in range(25)], float)
B = np.array([[(R_B >> p & 1) * (C_B >> j & 1) for j in range(25)] for p in range(25)], float)


def T(rows):
    X = []
    for z in rows:
        v = []
        for d in range(5):
            idx = [j for j in range(25) if dirof[j] == d]
            blk = z[idx]; v += list(blk - blk.mean())
        v.append(z.sum() / np.sqrt(2000)); X.append(v)
    return np.array(X)


def kyfan(A, inmask, w, K=12):
    X = T(A) * np.where(inmask, w, 1.0)[:, None]
    return np.sort(np.linalg.eigvalsh(X @ X.T))[:25 - K].sum()


inR = np.array([R_B >> p & 1 for p in range(25)], bool); inC = np.array([C_B >> j & 1 for j in range(25)], bool)
k_rows, k_cols = kyfan(Mm - B, inR, a.w), kyfan((Mm - B).T, inC, a.w)
# block counts: rows -> C_B per direction; columns -> R_B per vertical group (same grouping as T on the transpose)
cd_rows = [sum(1 for j in range(25) if C_B >> j & 1 and dirof[j] == d) for d in range(5)]
cd_cols = [sum(1 for p in range(25) if R_B >> p & 1 and dirof[p] == g) for g in range(5)]
print('B', shape, 'orbit', a.orbit, 'of', len(reps), 'kappa rows %.4f cols %.4f total %.4f' % (k_rows, k_cols, k_rows + k_cols),
      'c_d rows', cd_rows, 'cols', cd_cols, flush=True)
Dz, Tz = float(U.RC.D), float(U.RC.T)


def make_in(cd):
    c = sum(cd)
    D = sum((4 - x) - (4 - x) ** 2 / 5 for x in cd) + (20 - c) ** 2 / 2000
    a_i = (4 - min(x for x in cd if x >= 1)) / 5

    def f(e, q):
        Lmin = -e * a_i + (20 - c) * e / 2000
        N = 0.8 * q + e * e / 2000
        cands = []
        lo = max(Lmin, -(D + N) / 2 + 1e-12)
        for L in (lo, -D, -N):
            if L >= lo:
                den = D + 2 * L + N
                if den > 0:
                    cands.append(D - (D + L) ** 2 / den)
        return min(D, max(cands)) if cands else D
    return f, D


fin_rows, D_rows = make_in(cd_rows)
fin_cols, D_cols = make_in(cd_cols)
if a.keepM:
    # x = T(z) (D = 4.2); s' = T(z + F), F = E - 1_{C_B}: f = e - c, L = T f exactly,
    # |T F|^2 = sum F^2 - sum_d f_d^2/5 + f^2/2000 <= (q + c) - f^2/25 + f^2/2000   (sum F^2 = q - 2i + c <= q + c)
    def make_keep(c):
        def f(e, q):
            fe = e - c
            L = Tz * fe
            N = (q + c) - fe * fe / 25 + fe * fe / 2000
            den = Dz + 2 * L + N
            if den <= 0:
                return Dz
            return min(Dz, Dz - (Dz + L) ** 2 / den)
        return f
    fin_rows, fin_cols = make_keep(sum(cd_rows)), make_keep(sum(cd_cols))
    k_rows = k_cols = 45.0
print('D inside B: rows %.4f cols %.4f (outside 4.2)' % (D_rows, D_cols), flush=True)
W2 = a.w * a.w
U.SCORE_V = lambda side, ib, e, q: W2 * (fin_rows if side == 0 else fin_cols)(e, q) if ib else float(U.RC.score(e, q))
S = U.SpecU(a.a, 1, None, bigs_only=[shape])
CG.check_score_formula()
print('a', S.a, 'emax', S.emax, 'Xmax', S.Xmax, 'CB', S.CB, 'nshapes', S.n, flush=True)
t = time.time()
cert, tab = U.solve_lp_cg_fast(S, verbose=False)
kap = k_rows + k_cols
print('w %.2f ' % a.w, end='')
print('PEEL a %d %s LP %.5f kappa %.5f margin %.5f %s (%.0fs)' % (a.a, a.shape, cert['lp'], kap, kap - cert['lp'],
      'CLOSES' if cert['lp'] < kap else 'fails', time.time() - t), flush=True)
