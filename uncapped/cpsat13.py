"""CP-SAT: is there a cover of the 500 zeros of the 25x25 five-direction AG(2,5) non-incidence matrix by
<= K maximal all-zero rectangles (uncapped)?  Extra valid constraints (each optional):
  --area A    total area >= A (frame: 550 for K = 13)
  --tight     every direction meets >= 5 rectangles (tight-class reduction; the exactly-4 case is L-meta-134757)
  --sym       one rectangle containing zero z0 is an orbit representative under Stab(z0) in the direction stabilizer
usage: cpsat13.py K TIMELIMIT WORKERS [--area A] [--tight] [--sym]"""
import os, sys, time, argparse
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "toolkit"))
import core
from ortools.sat.python import cp_model

ap = argparse.ArgumentParser()
ap.add_argument('K', type=int); ap.add_argument('tl', type=float); ap.add_argument('workers', type=int)
ap.add_argument('--area', type=int, default=0); ap.add_argument('--tight', action='store_true')
ap.add_argument('--sym', action='store_true'); ap.add_argument('--log', action='store_true')
a = ap.parse_args()
I = core.Instance((0, 1, 2, 3, 4))
pc = lambda v: bin(v).count('1')
rects = [(R, C) for R, C in I.concepts() if R and C]
key = {rc: i for i, rc in enumerate(rects)}
dirof = [core.LINES[j][0] for j in I.colids]
m = cp_model.CpModel()
x = [m.NewBoolVar(f'x{i}') for i in range(len(rects))]
cells = {}
for i, (R, C) in enumerate(rects):
    for p in range(25):
        if R >> p & 1:
            for j in range(25):
                if C >> j & 1:
                    cells.setdefault((p, j), []).append(x[i])
assert len(cells) == I.zeros == 500
for v in cells.values():
    m.AddBoolOr(v)
m.Add(sum(x) <= a.K)
if a.area:
    m.Add(sum(pc(R) * pc(C) * x[i] for i, (R, C) in enumerate(rects)) >= a.area)
if a.tight:
    for d in I.dirs:
        dm = sum(1 << j for j in range(25) if dirof[j] == d)
        m.Add(sum(x[i] for i, (R, C) in enumerate(rects) if C & dm) >= 5)
if a.sym:
    G = core.stabilizer(I.dirs)
    p0 = 0
    j0 = next(j for j in range(25) if I.rows[p0] >> j & 1)
    Gz = [(pp, cp) for pp, cp in G if pp[p0] == p0 and cp[j0] == j0]
    seen, reps = set(), []
    for i, (R, C) in enumerate(rects):
        if not (R >> p0 & 1 and C >> j0 & 1) or i in seen:
            continue
        reps.append(i)
        for pp, cp in Gz:
            R2 = sum(1 << pp[q] for q in range(25) if R >> q & 1)
            C2 = sum(1 << cp[q] for q in range(25) if C >> q & 1)
            seen.add(key[(R2, C2)])
    print('stabilizer', len(G), 'Stab(z0)', len(Gz), 'rects at z0', len(cells[(p0, j0)]), 'orbit reps', len(reps), flush=True)
    m.AddBoolOr([x[i] for i in reps])
s = cp_model.CpSolver()
s.parameters.max_time_in_seconds = a.tl
s.parameters.num_workers = a.workers
s.parameters.log_search_progress = a.log
t = time.time()
r = s.Solve(m)
print('K', a.K, 'area', a.area, 'tight', a.tight, 'sym', a.sym, 'rects', len(rects), s.StatusName(r),
      '%.1fs' % (time.time() - t), flush=True)
if r in (cp_model.FEASIBLE, cp_model.OPTIMAL):
    sol = [i for i in range(len(rects)) if s.Value(x[i])]
    print('cover', [(pc(rects[i][0]), pc(rects[i][1])) for i in sol])
