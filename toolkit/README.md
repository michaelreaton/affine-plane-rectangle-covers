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
| `certgen.py` | Same LP, then an integer certificate in the exact semantics of the Lean checker, verified by an independent exact re-check (`verify`). `python certgen.py A --out certs/aA.json` (default `emax` = a floating-point dynamic-programming estimate; pass `--emax` for the linear bound the Lean file proves; `--cg` = column generation, needed for a ≥ 6, as in `python certgen.py 6 --cg --out a6.json`). |
| `emit_capped.py` | `python emit_capped.py certs/aA.json ../lean/L_meta_171528.lean OUT.lean --ns NAME [--leaf F]` writes the Lean proof. Every textual substitution asserts its occurrence count. Kernel checks are split along a prefix tree of shape profiles so that each theorem holds at most a fraction `F` of the work (memory control); imports are narrowed from `Mathlib` to the five modules used. |
| `certfast.py` | Fast generator for the same certificates (needed for a ≥ 7): one warm-started HiGHS model with appended rows and columns, `minCharge` from the charged signatures plus a vectorised count of admissible sub-multisets (no enumeration), numpy profile enumeration matching the Lean set, and an exact integer check in the Lean semantics. `python certfast.py A --out aA.json` (a = 13 with `--no-slow-verify`: about 36 min, 22.5 GB; without that flag it also runs the slow original checker, which is what `slowverify.py` does separately). |
| `slowverify.py` | Re-checks a certificate with the original pure-Python checker `certgen.verify` (independent of `certfast.py`; slow beyond a = 9). |
| `emit_tiered.py` | `python emit_tiered.py certs/aA.json ../lean/L_meta_171528.lean OUT.lean --ns AG25.TierA --leaf 0.01` writes the tiered Lean proof (see `../METHOD.md`); same statement and soundness skeleton as `emit_capped.py`, built on it. |
| `build_lean.py` | `python build_lean.py ../lean BUILD` builds all fourteen proofs and `AG25.CappedAll`, splitting each tiered file into modules compiled as separate processes (`lean -j` does not parallelise the kernel checks). |

## Certificates (`../certs`)

| a | e max | profiles per side | LP value | committed certificate (/1000) | Lean |
|---|---|---|---|---|---|
| 3 | 6 | 86 | 66.988 | 67664 | `AG25.Capped3` |
| 4 | 8 | 297 | 71.562 | 71883 (the accepted file uses 71760) | L-meta-171528 |
| 5 | 11 | 1040 | 74.622 | 74766 | `AG25.Capped5` |
| 6 | 13 | 2541 | 76.063 | 76226 | `AG25.Capped6` |
| 7 | 15 | 5894 | 75.902 | 76010 | `AG25.Tier7` |
| 8 | 17 | 13504 | 75.726 | 75836 | `AG25.Tier8` |
| 9 | 19 | 28579 | 75.520 | 75660 | `AG25.Tier9` |
| 10 | 21 | 59127 | 74.913 | 75057 | `AG25.Tier10` |
| 11 | 23 | 120551 | 74.306 | 74477 | `AG25.Tier11` |
| 12 | 25 | 236226 | 73.699 | 73842 | `AG25.Tier12` |
| 13 | 27 | 457327 | 72.701 | 72794 | `AG25.Tier13` |

All are below 80000, the frame lower bound (scaled by 1000), so no such cover exists. The LP column is from the
current generators. The certificates for a = 3, 4, 5 come from an earlier `certgen.py` whose first heavy-cell row
shared an LP row with the deficit budget (their JSON `lp` fields, 67.569 / 71.758 / 74.622, are that version's LP);
they are valid (exact checker and Lean kernel), not optimal. The corrected generator gives 67069, 71689 and 74741.
a = 6 comes from the current `certgen.py` (`--cg`), a = 7..13 from `certfast.py`; a = 2 (`certs/a2.json`, from
`certgen.py 2 --cg --elastic`) is an elastic certificate for an infeasible profile LP, with six nonzero heavy-cell
charges, and a = 0, 1 need no certificate (area budget; `AG25_Capped{0,1}.lean` are `AG25_Capped2.lean`
with `normalized_impossible` replaced by that bound).

## Rebuild the committed Lean files from the committed certificates

```
python emit_capped.py ../certs/a5.json ../lean/L_meta_171528.lean a5.lean --ns AG25.Capped5 --leaf 0.03
python emit_capped.py ../certs/a3.json ../lean/L_meta_171528.lean a3.lean --ns AG25.Capped3 --leaf 0.05
```

Both outputs are byte-identical to `lean/AG25_Capped5.lean` and `lean/AG25_Capped3.lean`.

The other files rebuild the same way (outputs byte-identical to the committed files, apart from a trailing
`#print axioms` line in the tiered files):

```
python emit_capped.py ../certs/a2.json ../lean/L_meta_171528.lean a2.lean --ns AG25.Capped2 --leaf 0.05
python emit_capped.py ../certs/a6.json ../lean/L_meta_171528.lean a6.lean --ns AG25.Capped6 --leaf 0.01
python emit_tiered.py ../certs/a13.json ../lean/L_meta_171528.lean a13.lean --ns AG25.Tier13 --leaf 0.01   # a = 7..13
```

## Fresh certificates

```
python certgen.py 5 --emax 11 --out a5.json     # 11 = the cap the Lean file's linear bound proves
python certgen.py 3 --out a3.json
```

## Compiling

The Lake project is the `lean/` directory of a checkout of open-goat/pequalnp-proofs (Lean 4.36.0, Mathlib revision
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`). From that directory: `lake env lean /path/to/AG25_Capped5.lean`
(about 400 s and 5.3 GB peak for a = 5). For everything at once, from the same directory:
`lake env python /path/to/toolkit/build_lean.py /path/to/lean BUILD` (LEAN_PATH comes from `lake env`).
