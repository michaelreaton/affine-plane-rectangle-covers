"""Emit a Lean proof of: no 13-cover of the five-direction AG(2,5) zero matrix (any omitted direction t)
by all-zero rectangles of area <= 44 with exactly A of area 44 (statement spelled as L-meta-171528, with A).

  python emit_capped.py cert.json TEMPLATE.lean OUT.lean [--ns NAME]

TEMPLATE is the accepted L-meta-171528 proof (A = 4). Every substitution asserts its exact occurrence count,
so a template change fails loudly. The certificate JSON comes from certgen.py.
"""
import json, sys, argparse

NARROW_IMPORTS = """import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
"""

SPLIT_LEMMAS = """def checkFrom (side : Bool) (pre : List ℕ) (m lo cap : ℕ) : Bool :=
  ((enumProfile side m lo cap).map (fun t => pre ++ t)).all (profileOK side)

theorem checkFrom_split (side : Bool) (pre : List ℕ) (m lo cap : ℕ)
    (h0 : profileOK side pre = true)
    (h : ∀ k, lo ≤ k → k < @N@ → width side k ≤ cap →
      checkFrom side (pre ++ [k]) m k (cap - width side k) = true) :
    checkFrom side pre (m+1) lo cap = true := by
  unfold checkFrom
  rw [enumProfile]
  simp only [List.map_cons, List.append_nil, List.all_cons, h0, Bool.true_and]
  rw [List.all_eq_true]
  intro x hx
  simp only [List.mem_map, List.mem_flatMap, List.mem_range'_1] at hx
  obtain ⟨t, ⟨k, ⟨hk1, hk2⟩, ht⟩, rfl⟩ := hx
  by_cases hw : width side k ≤ cap
  · rw [if_pos hw] at ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    have := List.all_eq_true.mp (h k hk1 (by omega) hw) (pre ++ [k] ++ u)
      (List.mem_map.mpr ⟨u, hu, rfl⟩)
    simpa using this
  · rw [if_neg hw] at ht
    simp at ht

"""


def work_tree(sh, n, W, A, CB, E):
    """Python mirror of enumProfile: work estimate per node (pre, m, lo, cap)."""
    from functools import lru_cache
    isA = [1 if r * c == 44 else 0 for r, c in sh]
    cost = [0 if isA[k] else 42 - r * c for k, (r, c) in enumerate(sh)]
    npart = [1]
    def parts(e):
        def go(e, lo):
            if e == 0:
                return 1
            return sum(go(e - k, k) for k in range(lo, e + 1))
        return go(e, 1)
    npart = [parts(e) for e in range(E + 1)]

    def width(side, k):
        return sh[k][1] if side else sh[k][0]

    def own(side, pre):
        s = sum(width(side, k) for k in pre)
        if not (20 <= s and sum(isA[k] for k in pre) <= A and sum(cost[k] for k in pre) <= CB):
            return 1
        e = s - 20
        return 1 + npart[e] * len(pre) + (2 ** len(pre)) * max(0, e - 1)

    @lru_cache(None)
    def total(side, pre, m, lo, cap):
        w = own(side, pre)
        if m == 0:
            return w
        for k in range(lo, n):
            if width(side, k) <= cap:
                w += total(side, pre + (k,), m - 1, k, cap - width(side, k))
        return w
    return width, own, total


def split_checks(s, sh, n, W, A, CB, E, leaf_frac):
    """Replace checkBranch/branchCheck/profilesCheck with an adaptive prefix-tree of kernel checks."""
    width, own, total = work_tree(sh, n, W, A, CB, E)
    i0 = s.index('def checkBranch (side : Bool) (k : ℕ) : Bool :=')
    i1 = s.index('theorem paymentsCheck')
    out = [SPLIT_LEMMAS.replace('@N@', str(n))]
    counter = [0]

    def lst(pre):
        return '[' + ', '.join(map(str, pre)) + ']'

    def node(side, pre, m, lo, cap, stmt_pre, stmt_cap):
        """Emit theorems proving checkFrom side stmt_pre m lo stmt_cap = true (stmt_* are Lean exprs
        definitionally equal to pre / cap). Returns theorem name."""
        counter[0] += 1
        name = f'chk{counter[0]}'
        sd = 'true' if side else 'false'
        stmt = f'checkFrom {sd} {stmt_pre} {m} {lo} {stmt_cap} = true'
        T = total(side, tuple(pre), m, lo, cap)
        if m == 0 or T <= leaf_frac * root_total[side]:
            out.append(f'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n'
                       f'theorem {name} : {stmt} := by\n  decide +kernel\n')
            return name
        cases = []
        for k in range(lo, n):
            if width(side, k) <= cap:
                child = node(side, pre + [k], m - 1, k, cap - width(side, k),
                             f'({stmt_pre} ++ [{k}])', f'({stmt_cap} - width {sd} {k})')
                cases.append((k, f'exact {child}'))
            else:
                cases.append((k, 'exact absurd h3 (by decide)'))
        disj = ' ∨ '.join(f'k = {k}' for k, _ in cases)
        body = (f'theorem {name} : {stmt} :=\n'
                f'  checkFrom_split {sd} {stmt_pre} {m - 1} {lo} {stmt_cap} (by decide +kernel)\n'
                f'    (fun k h1 h2 h3 => by\n'
                f'      rcases (show {disj} by omega) with ' + ' | '.join('rfl' for _ in cases) + '\n'
                + ''.join(f'      · {tac}\n' for _, tac in cases) + '    )\n')
        out.append('set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n' + body)
        return name

    root_total = {side: total(side, (), 13, 0, W) for side in (False, True)}
    roots = {side: node(side, [], 13, 0, W, '[]', str(W)) for side in (False, True)}
    out.append(f"""theorem profilesCheck (side : Bool) :
    (enumProfile side 13 0 {W}).all (profileOK side) = true := by
  have h : checkFrom side [] 13 0 {W} = true := by
    cases side
    · exact {roots[False]}
    · exact {roots[True]}
  simpa [checkFrom] using h

""")
    print('check theorems', counter[0])
    return s[:i0] + '\n'.join(out) + s[i1:]


def tree(items, lo, hi, indent):
    """Balanced decision tree over sorted (code, value) items, as in the 171528 file."""
    pad = '  ' * indent
    if hi - lo == 0:
        return pad + '0'
    if hi - lo == 1:
        c, v = items[lo]
        return f'{pad}if code == {c} then ({v}) else 0'
    mid = (lo + hi) // 2
    c = items[mid][0]
    return (f'{pad}if code < {c} then\n' + tree(items, lo, mid, indent + 1) + f'\n{pad}else\n'
            + tree(items, mid, hi, indent + 1))


def sub(s, old, new, count=1):
    n = s.count(old)
    assert n == count, (old[:80], n, count)
    return s.replace(old, new)


def emit(cert, src, ns, leaf_frac=0.01, narrow=True, pairs=False):
    A, E, X, CB = cert['a'], cert['emax'], cert['Xmax'], cert['CB']
    sh = [tuple(x) for x in cert['shapes']]
    n = len(sh)
    W = 20 + E
    floor = 42 - CB
    assert min(r * c for r, c in sh) >= floor
    assert all(r * c == 44 for r, c in sh[:2]) and all(r * c < 44 for r, c in sh[2:])
    costs = [0 if r * c == 44 else 42 - r * c for r, c in sh]
    N = n + 1
    coeffs = [cert['base_false']] + cert['pay_false'] + [cert['base_true']] + cert['pay_true'] + \
             [cert['slot'], cert['anchor'], cert['costB']]
    assert len(coeffs) == 2 * N + 3
    items = sorted((sum(cnt * 16 ** k for k, cnt in enumerate(h)), v) for h, v in cert['charge'])
    assert all(max(h) < 16 for h, _ in cert['charge'])
    hiconst = 806 * X - 39999
    s = src
    if narrow:
        s = sub(s, 'import Mathlib\n', NARROW_IMPORTS)
    s = sub(s, 'PEqualNP.Outside.L_meta_171528', ns, s.count('PEqualNP.Outside.L_meta_171528'))
    # --- high control
    s = sub(s, 'theorem coarse_check :\n    ∀ e : Fin 55,', f'theorem coarse_check :\n    ∀ e : Fin {X + 1},')
    s = sub(s, 'theorem high_check : ∀ e : Fin 55, 9 ≤ e.val →\n    scoreOK e.val (e.val*e.val) (39999 - 806 * (54 - (e.val : ℤ)))',
            f'theorem high_check : ∀ e : Fin {X + 1}, {E + 1} ≤ e.val →\n    scoreOK e.val (e.val*e.val) (39999 - 806 * ({X} - (e.val : ℤ)))')
    s = sub(s, '(hc : GoodCover B R C) (hw : (∑ i, exSum B R C i) ≤ 54) :\n    50 ≤ (∑ i, exSum B R C i) ∧ ∀ i, exSum B R C i ≤ 8 := by',
            f'(hc : GoodCover B R C) (hw : (∑ i, exSum B R C i) ≤ {X}) :\n    50 ≤ (∑ i, exSum B R C i) ∧ ∀ i, exSum B R C i ≤ {E} := by')
    s = sub(s, 'have he54 (i : Ix) : e i ≤ 54 :=', f'have he54 (i : Ix) : e i ≤ {X} :=')
    s = sub(s, 'have hi9 : 9 ≤ e i := by', f'have hi9 : {E + 1} ≤ e i := by')
    s = sub(s, '(if j = i then 3525 else 0)', f'(if j = i then {hiconst} else 0)')
    s = sub(s, "have hw' : ((∑ i, e i : ℕ) : ℝ) ≤ 54 := by exact_mod_cast hw",
            f"have hw' : ((∑ i, e i : ℕ) : ℝ) ≤ {X} := by exact_mod_cast hw")
    # --- data
    import re
    s, k1 = re.subn(r'def shapes : List \(ℕ × ℕ\) := \[[^\]]*\]', 'def shapes : List (ℕ × ℕ) := [' +
                    ', '.join(f'({r}, {c})' for r, c in sh) + ']', s)
    s, k2 = re.subn(r'def coeffs : List ℤ := \[[^\]]*\]', 'def coeffs : List ℤ := [' +
                    ', '.join(str(x) for x in coeffs) + ']', s)
    i0 = s.index('def chargeCode (code : ℕ) : ℤ :=\n')
    i1 = s.index('\ndef width (side : Bool)')
    s = s[:i0] + 'def chargeCode (code : ℕ) : ℤ :=\n' + tree(items, 0, len(items), 1) + '\n' + s[i1:]
    assert k1 == 1 and k2 == 1
    s = sub(s, 'def cost (k : ℕ) : ℕ := if k < 4 then 0 else if k < 8 then 2 else 3',
            'def costs : List ℕ := [' + ', '.join(map(str, costs)) + ']\ndef cost (k : ℕ) : ℕ := costs.getD k 0')
    s = sub(s, 'def anchorBudget : ℤ := coeffs.getD 23 0',
            f'def anchorBudget : ℤ := coeffs.getD 23 0\ndef costBudget : ℤ := coeffs.getD {2 * N + 2} 0')
    s = sub(s, 'def anchorBudget : ℤ := coeffs.getD 23 0', f'def anchorBudget : ℤ := coeffs.getD {2 * N + 1} 0')
    s = sub(s, 'def slotBudget : ℤ := coeffs.getD 22 0', f'def slotBudget : ℤ := coeffs.getD {2 * N} 0')
    s = sub(s, 'def base (side : Bool) : ℤ := coeffs.getD (if side then 11 else 0) 0',
            f'def base (side : Bool) : ℤ := coeffs.getD (if side then {N} else 0) 0')
    s = sub(s, 'def payment (side : Bool) (k : ℕ) : ℤ := coeffs.getD ((if side then 12 else 1) + k) 0',
            f'def payment (side : Bool) (k : ℕ) : ℤ := coeffs.getD ((if side then {N + 1} else 1) + k) 0')
    # --- enumeration
    s = sub(s, 'widths (!side) q ≤ 28))', f'widths (!side) q ≤ {W}))')
    s = sub(s, '(List.range\' lo (10-lo))', f'(List.range\' lo ({n}-lo))')
    s = sub(s, 'if 20 ≤ s ∧ tally isAnchor p ≤ 4 ∧ tally cost p ≤ 4 then',
            f'if 20 ≤ s ∧ tally isAnchor p ≤ {A} ∧ tally cost p ≤ {CB} then')
    s = split_checks(s, sh, n, W, A, CB, E, leaf_frac)
    if pairs:
        s = sub(s, f"""def minCharge (side : Bool) (p : List ℕ) (r : ℕ) : ℤ :=
  if r ≤ 1 then 0 else
    ((p.sublists.filter (fun q => decide (q.length = r+1 ∧ widths (!side) q ≤ {W}))).map
      (signedCharge side)).foldr min 100000""", f"""def chargePairs (side : Bool) (p : List ℕ) : List (ℕ × ℤ) :=
  (p.sublists.filter (fun q => decide (widths (!side) q ≤ {W}))).map
    (fun q => (q.length, signedCharge side q))

def minCharge (side : Bool) (p : List ℕ) (r : ℕ) : ℤ :=
  if r ≤ 1 then 0 else
    (((chargePairs side p).filter (fun x => x.1 == r+1)).map Prod.snd).foldr min 100000""")
        s = sub(s, """  rw [minCharge, ite_eq_right (by omega)]
  apply foldr_min_mem
  exact List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨List.mem_sublists.mpr hsub, by simp [hl, hw]⟩, rfl⟩""",
"""  rw [minCharge, ite_eq_right (by omega)]
  apply foldr_min_mem
  refine List.mem_map.mpr ⟨(q.length, signedCharge side q), List.mem_filter.mpr ⟨?_, by simp [hl]⟩, rfl⟩
  exact List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨List.mem_sublists.mpr hsub, by simp [hw]⟩, rfl⟩""")
    s = sub(s, 'theorem paymentsCheck : ∀ k : Fin 10,\n    payment false k.val * (width true k.val : ℤ) +\n      payment true k.val * (width false k.val : ℤ) ≤\n      slotBudget + anchorBudget * (isAnchor k.val : ℤ) := by decide +kernel',
            f'theorem paymentsCheck : ∀ k : Fin {n},\n    payment false k.val * (width true k.val : ℤ) +\n      payment true k.val * (width false k.val : ℤ) ≤\n      slotBudget + anchorBudget * (isAnchor k.val : ℤ) + costBudget * (cost k.val : ℤ) := by decide +kernel\n\ntheorem costBudget_nonneg : 0 ≤ costBudget := by decide +kernel')
    s = sub(s, 'theorem finalBudget : 25 * (base false + base true) + 13 * slotBudget +\n    4 * anchorBudget < (80000 : ℤ) := by decide +kernel',
            f'theorem finalBudget : 25 * (base false + base true) + 13 * slotBudget +\n    {A} * anchorBudget + {CB} * costBudget < (80000 : ℤ) := by decide +kernel')
    s = sub(s, '(hn : p.length ≤ n) (hlo : ∀ k ∈ p, lo ≤ k ∧ k < 10)', f'(hn : p.length ≤ n) (hlo : ∀ k ∈ p, lo ≤ k ∧ k < {n})')
    s = sub(s, '    (hw : widths (!side) q ≤ 28) :', f'    (hw : widths (!side) q ≤ {W}) :')
    s = sub(s, '(hlen : p.length ≤ 13) (hb : ∀ k ∈ p, k < 10) (hs : p.Pairwise (· ≤ ·))\n    (hw₁ : 20 ≤ widths side p) (hw₂ : widths side p ≤ 28)\n    (ha : tally isAnchor p ≤ 4) (hc : tally cost p ≤ 4)',
            f'(hlen : p.length ≤ 13) (hb : ∀ k ∈ p, k < {n}) (hs : p.Pairwise (· ≤ ·))\n    (hw₁ : 20 ≤ widths side p) (hw₂ : widths side p ≤ {W})\n    (ha : tally isAnchor p ≤ {A}) (hc : tally cost p ≤ {CB})')
    s = sub(s, 'enumProfile_complete side 13 0 28 p hlen', f'enumProfile_complete side 13 0 {W} p hlen')
    s = sub(s, 'have hh : 20 ≤ widths side p ∧ tally isAnchor p ≤ 4 ∧ tally cost p ≤ 4 := ⟨hw₁, ha, hc⟩',
            f'have hh : 20 ≤ widths side p ∧ tally isAnchor p ≤ {A} ∧ tally cost p ≤ {CB} := ⟨hw₁, ha, hc⟩')
    # --- classification
    s = sub(s, '(38 ≤ r.val*c.val → ∃ s : Fin 10,', f'({floor} ≤ r.val*c.val → ∃ s : Fin {n},')
    s = sub(s, '(38 ≤ area R C k → ∃ s : Fin 10,', f'({floor} ≤ area R C k → ∃ s : Fin {n},')
    s = sub(s, 'theorem anchor_cost_check : ∀ k : Fin 10,', f'theorem anchor_cost_check : ∀ k : Fin {n},')
    s = sub(s, 'abbrev Sh := K → Fin 10', f'abbrev Sh := K → Fin {n}')
    s = sub(s, '(sig sh p).length ≤ 13 ∧ (∀ n ∈ sig sh p, n < 10)', f'(sig sh p).length ≤ 13 ∧ (∀ n ∈ sig sh p, n < {n})')
    # --- local bound
    s = sub(s, "(he : ∀ i, exSum B P Q i ≤ 8) (he' : ∀ i, exSum (dual B) Q P i ≤ 8)\n    (ha : (∑ k, isAnchor (sh k).val) = 4) (hb : (∑ k, cost (sh k).val) ≤ 4)",
            f"(he : ∀ i, exSum B P Q i ≤ {E}) (he' : ∀ i, exSum (dual B) Q P i ≤ {E})\n    (ha : (∑ k, isAnchor (sh k).val) = {A}) (hb : (∑ k, cost (sh k).val) ≤ {CB})")
    s = sub(s, 'have hp : p.length ≤ 13 ∧ (∀ k ∈ p, k < 10) ∧', f'have hp : p.length ≤ 13 ∧ (∀ k ∈ p, k < {n}) ∧')
    s = sub(s, 'have hwc : widths (!side) (cellSig sh P Q i j) ≤ 28 := by', f'have hwc : widths (!side) (cellSig sh P Q i j) ≤ {W} := by')
    # --- normalized_impossible
    base = 42 * 13 + 2 * A
    s = sub(s, '(h4 : (Finset.univ.filter (fun k => area R C k = 44)).card = 4) : False := by',
            f'(h4 : (Finset.univ.filter (fun k => area R C k = 44)).card = {A}) : False := by')
    s = sub(s, 'have hbase : (∑ k, cap k) = 554 := by', f'have hbase : (∑ k, cap k) = {base} := by')
    s = sub(s, 'have hs : (∑ k, area R C k) ≤ 554 :=', f'have hs : (∑ k, area R C k) ≤ {base} :=')
    s = sub(s, "have hm : (∑ i, exSum B R C i) ≤ 54 := by omega", f"have hm : (∑ i, exSum B R C i) ≤ {X} := by omega")
    s = sub(s, "have hm' : (∑ i, exSum (dual B) C R i) ≤ 54 := by omega", f"have hm' : (∑ i, exSum (dual B) C R i) ≤ {X} := by omega")
    s = sub(s, 'have hspent : (∑ k, (cap k - area R C k)) ≤ 4 := by', f'have hspent : (∑ k, (cap k - area R C k)) ≤ {CB} := by')
    s = sub(s, 'have hh : (∑ k, area R C k) + (∑ k, (cap k - area R C k)) = 554 := by',
            f'have hh : (∑ k, area R C k) + (∑ k, (cap k - area R C k)) = {base} := by')
    s = sub(s, 'have hlarge (k : K) : 38 ≤ area R C k := by', f'have hlarge (k : K) : {floor} ≤ area R C k := by')
    s = sub(s, 'have hshA : (∑ k, isAnchor (sh k).val) = 4 := by', f'have hshA : (∑ k, isAnchor (sh k).val) = {A} := by')
    s = sub(s, 'have hshC : (∑ k, cost (sh k).val) ≤ 4 := by', f'have hshC : (∑ k, cost (sh k).val) ≤ {CB} := by')
    s = sub(s, "have hshAI : (∑ k, (isAnchor (sh k).val : ℤ)) = 4 := by exact_mod_cast hshA",
            f"have hshAI : (∑ k, (isAnchor (sh k).val : ℤ)) = {A} := by exact_mod_cast hshA\n"
            f"  have hshCI : (∑ k, (cost (sh k).val : ℤ)) ≤ {CB} := by exact_mod_cast hshC")
    s = sub(s, '      13 * slotBudget + 4 * anchorBudget := by\n    have ht := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => paymentsCheck (sh k))\n    simp only [(hw _).1, (hw _).2, Finset.sum_add_distrib, ← Finset.mul_sum,\n      hshAI, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at ht\n    rw [Finset.sum_add_distrib]\n    exact ht',
            f'      13 * slotBudget + {A} * anchorBudget + {CB} * costBudget := by\n    have ht := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => paymentsCheck (sh k))\n    simp only [(hw _).1, (hw _).2, Finset.sum_add_distrib, ← Finset.mul_sum,\n      hshAI, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at ht\n    rw [Finset.sum_add_distrib]\n    have hcb := mul_le_mul_of_nonneg_left hshCI costBudget_nonneg\n    push_cast at ht\n    linarith')
    # --- raw + statement
    s = sub(s, '(h4 : (Finset.univ.filter (fun k => (R k).card * (C k).card = 44)).card = 4) : False := by',
            f'(h4 : (Finset.univ.filter (fun k => (R k).card * (C k).card = 44)).card = {A}) : False := by')
    s = sub(s, '(Finset.univ.filter (fun k : Fin 13 => (R k).card * (C k).card = 44)).card ≠ 4) := by',
            f'(Finset.univ.filter (fun k : Fin 13 => (R k).card * (C k).card = 44)).card ≠ {A}) := by')
    return s


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('cert'); ap.add_argument('template'); ap.add_argument('out')
    ap.add_argument('--ns', default='AG25.Capped13')
    ap.add_argument('--leaf', type=float, default=0.01)
    ap.add_argument('--full-mathlib', action='store_true')
    ap.add_argument('--pairs', action='store_true', help='precompute (size, charge) pairs once per profile')
    a = ap.parse_args()
    cert = json.load(open(a.cert))
    open(a.out, 'w').write(emit(cert, open(a.template).read(), a.ns, a.leaf, not a.full_mathlib, a.pairs))
    print('wrote', a.out)
