# Toolkit: residual-frame certificates for capped 13-covers

Scripts that turn the L-meta-171528 argument into a generator: pick the number `a` of area-44 rectangles,
solve a profile LP, round its dual to an integer certificate, check it exactly, and emit a Lean proof
from the accepted L-meta-171528 file used as a template.

## Setup

Python 3.12 with the pinned packages in `requirements.txt` (`highspy`, `numpy`; `core.py` needs only the
standard library).

## Files

| File | What it does |
|---|---|
| `core.py` | Coordinates of AG(2,5) matching the record row masks (`check_record()`), zero matrices for any set of directions (`Instance(dirs)`), all maximal all-zero rectangles (`concepts()`), cover checking, the 12000 affine maps, direction-set stabilizers and the point/line duality of the five-direction matrix. |
| `rescert.py` | The residual-frame profile LP (exploration). `python rescert.py A --simple --nolim --emax E` prints the LP value; below 80 means the route closes for `a = A`. |
| `certgen.py` | Same LP, then an integer certificate in the exact semantics of the Lean checker, verified by an independent exact re-check (`verify`). `python certgen.py A --out certs/aA.json` (default `emax` = a floating-point dynamic-programming estimate; pass `--emax` for the linear bound the Lean file proves). |
| `emit_capped.py` | `python emit_capped.py certs/aA.json ../lean/L_meta_171528.lean OUT.lean --ns NAME [--leaf F]` writes the Lean proof. Every textual substitution asserts its occurrence count. Kernel checks are split along a prefix tree of shape profiles so that each theorem holds at most a fraction `F` of the work (memory control); imports are narrowed from `Mathlib` to the five modules used. |

## Certificates (`../certs`)

| a | e max | profiles per side | LP value | committed certificate (/1000) | Lean |
|---|---|---|---|---|---|
| 3 | 6 | 86 | 66.988 | 67664 | `AG25.Capped3` |
| 4 | 8 | 297 | 71.562 | 71883 (the accepted file uses 71760) | L-meta-171528 |
| 5 | 11 | 1040 | 74.622 | 74766 | `AG25.Capped5` |

All are below 80000, the frame lower bound (scaled by 1000), so no such cover exists. The committed certificates
come from an earlier `certgen.py` whose first heavy-cell row shared an LP row with the deficit budget; they are
valid (exact checker and Lean kernel), not optimal. The corrected generator gives 67069, 71689 and 74741.
For a ≥ 6 the per-vertex excess cap rises (13 for a = 6, 27 for a = 13) and the LP grows quickly; each a needs its
own LP below 80.

## Rebuild the committed Lean files from the committed certificates

```
python emit_capped.py ../certs/a5.json ../lean/L_meta_171528.lean a5.lean --ns AG25.Capped5 --leaf 0.03
python emit_capped.py ../certs/a3.json ../lean/L_meta_171528.lean a3.lean --ns AG25.Capped3 --leaf 0.05
```

Both outputs are byte-identical to `lean/AG25_Capped5.lean` and `lean/AG25_Capped3.lean`.

## Fresh certificates

```
python certgen.py 5 --emax 11 --out a5.json     # 11 = the cap the Lean file's linear bound proves
python certgen.py 3 --out a3.json
```

## Compiling

The Lake project is the `lean/` directory of a checkout of open-goat/pequalnp-proofs (Lean 4.36.0, Mathlib revision
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`). From that directory: `lake env lean /path/to/AG25_Capped5.lean`
(about 400 s and 5.3 GB peak for a = 5).
