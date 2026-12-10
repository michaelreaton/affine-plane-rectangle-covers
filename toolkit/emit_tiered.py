"""Emit a Lean proof for the capped case with a TIERED per-profile check (scales to a = 13).

  python emit_tiered.py cert.json TEMPLATE.lean OUT.lean --ns NAME [--leaf F]

Same statement and same soundness skeleton as emit_capped.py (the 171528 template); only the per-profile
fact `profile_bound` is established differently. For an admissible profile p with excess e and payments P:
  tier 1  worstAt side e <= base + P, where worstAt e = max over partitions qs of e of
          [ceil-score(e, sum r^2) - sum lowAt r], proved once by `worstCheck` (decide over all partitions);
          lowAt r <= minCharge p r for EVERY p (charges are stored per signature length, `lowCheck`).
  tier 2  scoreOK e (e*e) (base + P + e * ratioMin p e), ratioMin = min(0, min_{2<=r<=e} minCharge p r / r):
          partition-free, uses score monotonicity and sum r^2 <= e^2.
  tier 3  the original full check `profileOK` (all partitions).
The kernel evaluates `quickOK || profileOK`, so tiers 2/3 run only where needed.
Charges move from a 16^k-code decision tree to per-length binary search trees (`CT`), which makes the
length of a charged signature available to the proof.
"""
import json, sys, argparse
import numpy as np
import emit_capped as EC



def sub(s, old, new, count=1):
    n = s.count(old)
    assert n == count, (old[:100], n, count)
    return s.replace(old, new)


def tables(cert):
    """lowTable[side][r], worstTable[side][e] (Lean side bool), exactly as the Lean definitions use them."""
    E = cert['emax']
    low = {}
    worst = {}
    for side in (False, True):
        sg = 1 if side else -1
        L = [0] * (E + 2)
        for h, v in cert['charge']:
            r = sum(h) - 1
            if 2 <= r <= E + 1:
                L[r] = min(L[r], sg * v)
        low[side] = L
        lowAt = lambda r: 0 if r <= 1 else min(0, L[r] if r < len(L) else 0)
        W = []
        import certgen as CG
        for e in range(E + 1):
            best = None
            for qs in CG.partitions(e):
                q = sum(r * r for r in qs)
                num = 6720000 * q - 84000 * e * e
                den = 8400 + 840 * e + 1600 * q + e * e
                u = -((-num) // den)
                val = u - sum(lowAt(r) for r in qs)
                best = val if best is None else max(best, val)
            W.append(best)
        worst[side] = W
    return low, worst


def tier_costs(cert, low, worst):
    """Kernel-work estimate per profile (count vector) for the prefix-tree split."""
    import certgen as CG, certfast as FA
    S = CG.Spec(cert['a'], cert['emax'])
    pay = {False: cert['pay_false'], True: cert['pay_true']}
    base = {False: cert['base_false'], True: cert['base_true']}
    ch = {tuple(h): v for h, v in cert['charge']}
    out = {}
    for side in (False, True):
        sg = 1 if side else -1
        cfg, ee = FA.enum_profiles(S, side)
        P = cfg.astype(np.int64) @ np.array(pay[side], dtype=np.int64)
        t1 = np.array([worst[side][int(x)] for x in ee]) <= base[side] + P
        sd = FA.Side(S, 0 if side else 1, (cfg, ee))
        keys = list(ch)
        Q = np.array(keys).reshape(len(keys), S.n)
        mc, _ = FA.min_charge_table(sd, Q, np.array([sg * ch[h] for h in keys], float), 100000)
        G = np.zeros(len(ee), dtype=np.int64)
        for r in range(2, S.emax + 1):
            ok = ee >= r
            G[ok] = np.minimum(G[ok], np.floor_divide(mc[ok, r].astype(np.int64), r))
        Umax = []
        for e in range(S.emax + 1):
            q = e * e; num = 6720000 * q - 84000 * e * e; den = 8400 + 840 * e + 1600 * q + e * e
            Umax.append(-((-num) // den))
        t2 = np.array([Umax[int(x)] for x in ee]) - ee * G <= base[side] + P
        npart = [sum(1 for _ in CG.partitions(e)) for e in range(S.emax + 1)]
        lens = cfg.sum(1)
        for i in range(len(ee)):
            e, L = int(ee[i]), int(lens[i])
            if t1[i]:
                c = 2 + L
            elif t2[i]:
                c = 2 + L + 2 ** L
            else:
                c = 2 + L + 2 ** L + npart[e] * L * 2 ** L
            out[side, tuple(int(x) for x in cfg[i])] = c
        print(f'side {side}: profiles {len(ee)} tier1 {int(t1.sum())} tier2 {int((~t1 & t2).sum())} '
              f'tier3 {int((~t1 & ~t2).sum())}', flush=True)
    return out


COSTS = {}


def work_tree(sh, n, W, A, CB, E):
    from functools import lru_cache
    isA = [1 if r * c == 44 else 0 for r, c in sh]
    cost = [0 if isA[k] else 42 - r * c for k, (r, c) in enumerate(sh)]

    def width(side, k):
        return sh[k][1] if side else sh[k][0]

    def own(side, pre):
        s = sum(width(side, k) for k in pre)
        if not (20 <= s and sum(isA[k] for k in pre) <= A and sum(cost[k] for k in pre) <= CB):
            return 1 + len(pre)
        cnt = [0] * n
        for k in pre:
            cnt[k] += 1
        return COSTS.get((side, tuple(cnt)), 1 + len(pre))

    @lru_cache(None)
    def total(side, pre, m, lo, cap, acap, ccap):
        w = own(side, pre)
        if m == 0:
            return w
        for k in range(lo, n):
            if width(side, k) <= cap and isA[k] <= acap and cost[k] <= ccap:
                w += total(side, pre + (k,), m - 1, k, cap - width(side, k), acap - isA[k], ccap - cost[k])
        return w
    return width, own, total, isA, cost


SPLIT2 = """def checkFrom (side : Bool) (pre : List ℕ) (m lo cap acap ccap : ℕ) : Bool :=
  ((enumProfile side m lo cap acap ccap).map (fun t => pre ++ t)).all (profileOK2 side)

theorem checkFrom_split (side : Bool) (pre : List ℕ) (m lo cap acap ccap : ℕ)
    (h0 : profileOK2 side pre = true)
    (h : ∀ k, lo ≤ k → k < @N@ → width side k ≤ cap → isAnchor k ≤ acap → cost k ≤ ccap →
      checkFrom side (pre ++ [k]) m k (cap - width side k) (acap - isAnchor k) (ccap - cost k) = true) :
    checkFrom side pre (m+1) lo cap acap ccap = true := by
  unfold checkFrom
  rw [enumProfile]
  simp only [List.map_cons, List.append_nil, List.all_cons, h0, Bool.true_and]
  rw [List.all_eq_true]
  intro x hx
  simp only [List.mem_map, List.mem_flatMap, List.mem_range'_1] at hx
  obtain ⟨t, ⟨k, ⟨hk1, hk2⟩, ht⟩, rfl⟩ := hx
  by_cases hw : width side k ≤ cap ∧ isAnchor k ≤ acap ∧ cost k ≤ ccap
  · rw [if_pos hw] at ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    have := List.all_eq_true.mp (h k hk1 (by omega) hw.1 hw.2.1 hw.2.2) (pre ++ [k] ++ u)
      (List.mem_map.mpr ⟨u, hu, rfl⟩)
    simpa using this
  · rw [if_neg hw] at ht
    simp at ht

"""


def split_checks2(s, sh, n, W, A, CB, E, leaf_frac):
    width, own, total, isA, cost = work_tree(sh, n, W, A, CB, E)
    i0 = s.index('def checkBranch (side : Bool) (k : ℕ) : Bool :=')
    i1 = s.index('theorem paymentsCheck')
    out = [SPLIT2.replace('@N@', str(n))]
    counter = [0]

    def node(side, pre, m, lo, cap, acap, ccap, e_pre, e_cap, e_acap, e_ccap):
        counter[0] += 1
        name = f'chk{counter[0]}'
        sd = 'true' if side else 'false'
        stmt = f'checkFrom {sd} {e_pre} {m} {lo} {e_cap} {e_acap} {e_ccap} = true'
        T = total(side, tuple(pre), m, lo, cap, acap, ccap)
        if m == 0 or T <= leaf_frac * root_total[side]:
            out.append(f'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n'
                       f'theorem {name} : {stmt} := by\n  decide +kernel\n')
            return name
        cases = []
        for k in range(lo, n):
            if width(side, k) <= cap and isA[k] <= acap and cost[k] <= ccap:
                child = node(side, pre + [k], m - 1, k, cap - width(side, k), acap - isA[k], ccap - cost[k],
                             f'({e_pre} ++ [{k}])', f'({e_cap} - width {sd} {k})',
                             f'({e_acap} - isAnchor {k})', f'({e_ccap} - cost {k})')
                cases.append((k, f'exact {child}'))
            else:
                cases.append((k, 'exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)'))
        disj = ' ∨ '.join(f'k = {k}' for k, _ in cases)
        body = (f'theorem {name} : {stmt} :=\n'
                f'  checkFrom_split {sd} {e_pre} {m - 1} {lo} {e_cap} {e_acap} {e_ccap} (by decide +kernel)\n'
                f'    (fun k h1 h2 h3 h4 h5 => by\n'
                f'      rcases (show {disj} by omega) with ' + ' | '.join('rfl' for _ in cases) + '\n'
                + ''.join(f'      · {tac}\n' for _, tac in cases) + '    )\n')
        out.append('set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n' + body)
        return name

    root_total = {side: total(side, (), 13, 0, W, A, CB) for side in (False, True)}
    roots = {side: node(side, [], 13, 0, W, A, CB, '[]', str(W), str(A), str(CB)) for side in (False, True)}
    out.append(f"""theorem profilesCheck (side : Bool) :
    (enumProfile side 13 0 {W} {A} {CB}).all (profileOK2 side) = true := by
  have h : checkFrom side [] 13 0 {W} {A} {CB} = true := by
    cases side
    · exact {roots[False]}
    · exact {roots[True]}
  simpa [checkFrom] using h

""")
    print('check theorems', counter[0], 'root work', root_total)
    return s[:i0] + '\n'.join(out) + s[i1:]


def ct_term(items, lo, hi):
    if hi <= lo:
        return '.leaf'
    mid = (lo + hi) // 2
    c, v = items[mid]
    return f'(.node {c} ({v}) {ct_term(items, lo, mid)} {ct_term(items, mid + 1, hi)})'


def emit_tiered(cert, template, ns, leaf):
    global COSTS
    low, worst = tables(cert)
    COSTS = tier_costs(cert, low, worst)
    EC.work_tree = work_tree
    EC.split_checks = split_checks2
    s = EC.emit(cert, template, ns, leaf, narrow=True, pairs=True)
    A, E, CB = cert['a'], cert['emax'], cert['CB']
    W = 20 + E
    # ---- charges: per-length binary search trees
    bylen = {}
    for h, v in cert['charge']:
        code = sum(cnt * 16 ** k for k, cnt in enumerate(h))
        bylen.setdefault(sum(h), []).append((code, v))
    maxlen = max(bylen) if bylen else 2
    trees = []
    for m in range(maxlen + 1):
        items = sorted(bylen.get(m, []))
        assert len({c for c, _ in items}) == len(items)
        trees.append(ct_term(items, 0, len(items)))
    LEN = len(trees) - 1
    i0 = s.index('def chargeCode (code : ℕ) : ℤ :=\n')
    i1 = s.index('\ndef width (side : Bool)')
    ct = f"""inductive CT where
  | leaf : CT
  | node : ℕ → ℤ → CT → CT → CT

def CT.find : CT → ℕ → ℤ
  | .leaf, _ => 0
  | .node k v l r, c => if c < k then l.find c else if c = k then v else r.find c

def CT.allB (f : ℤ → Bool) : CT → Bool
  | .leaf => true
  | .node _ v l r => f v && l.allB f && r.allB f

theorem CT.find_spec (f : ℤ → Bool) (h0 : f 0 = true) :
    ∀ (t : CT), t.allB f = true → ∀ c, f (t.find c) = true
  | .leaf, _, _ => by simpa [CT.find] using h0
  | .node k v l r, h, c => by
    simp only [CT.allB, Bool.and_eq_true] at h
    simp only [CT.find]
    split_ifs
    · exact CT.find_spec f h0 l h.1.2 c
    · exact h.1.1
    · exact CT.find_spec f h0 r h.2 c

def chargeTrees : List CT := [
  {(',' + chr(10) + '  ').join(trees)}]

theorem chargeTrees_length : chargeTrees.length = {LEN + 1} := rfl
"""
    s = s[:i0] + ct + s[i1:]
    s = sub(s, """def charge (xs : List ℕ) : ℤ :=
  let code := (xs.map (fun k => (16 : ℕ)^k)).sum
  chargeCode code""", """def charge (xs : List ℕ) : ℤ :=
  (chargeTrees.getD xs.length CT.leaf).find ((xs.map (fun k => (16 : ℕ)^k)).sum)""")
    # ---- tier definitions, after profileOK
    lt = lambda L: '[' + ', '.join(str(x) for x in L) + ']'
    tiers = f"""
def lowTable (side : Bool) : List ℤ := if side then {lt(low[True])} else {lt(low[False])}

def lowAt (side : Bool) (r : ℕ) : ℤ := if r ≤ 1 then 0 else min 0 ((lowTable side).getD r 0)

def worstTable (side : Bool) : List ℤ := if side then {lt(worst[True])} else {lt(worst[False])}

def worstAt (side : Bool) (e : ℕ) : ℤ := (worstTable side).getD e 0

def ratioMin (side : Bool) (p : List ℕ) (e : ℕ) : ℤ :=
  (((chargePairs side p).filter (fun x => decide (3 ≤ x.1 ∧ x.1 ≤ e + 1))).map
    (fun x => x.2 / ((x.1 - 1 : ℕ) : ℤ))).foldr min 0

def quickOK (side : Bool) (p : List ℕ) : Bool :=
  decide (worstAt side (widths side p - 20) ≤ base side + (p.map (payment side)).sum) ||
  scoreOK (widths side p - 20) ((widths side p - 20) * (widths side p - 20))
    (base side + (p.map (payment side)).sum + ((widths side p - 20 : ℕ) : ℤ) * ratioMin side p (widths side p - 20))

def profileOK2 (side : Bool) (p : List ℕ) : Bool :=
  if 20 ≤ widths side p ∧ tally isAnchor p ≤ {A} ∧ tally cost p ≤ {CB} then
    quickOK side p || profileOK side p
  else true

theorem lowAt_nonpos (side : Bool) (r : ℕ) : lowAt side r ≤ 0 := by
  unfold lowAt
  split
  · exact le_refl 0
  · exact min_le_left _ _

set_option maxRecDepth 100000 in
theorem lowCheck : ∀ side : Bool, ∀ r : Fin {LEN},
    (chargeTrees.getD (r.val+1) CT.leaf).allB
      (fun v => decide (lowAt side r.val ≤ if side then v else -v)) = true := by
  decide +kernel

theorem low_le_signed (side : Bool) (q : List ℕ) (r : ℕ) (hl : q.length = r + 1) :
    lowAt side r ≤ signedCharge side q := by
  have key : decide (lowAt side r ≤ if side then charge q else -charge q) = true := by
    unfold charge
    rw [hl]
    by_cases hm : r < {LEN}
    · exact CT.find_spec (fun v => decide (lowAt side r ≤ if side then v else -v))
        (by cases side <;> simp [lowAt_nonpos]) _ (lowCheck side ⟨r, hm⟩) _
    · rw [List.getD_eq_default _ _ (by rw [chargeTrees_length]; omega)]
      cases side <;> simp [CT.find, lowAt_nonpos]
  have h := of_decide_eq_true key
  unfold signedCharge
  cases side <;> simpa using h

theorem foldr_min_ge (xs : List ℤ) (a c : ℤ) (h : ∀ x ∈ xs, c ≤ x) (ha : c ≤ a) :
    c ≤ xs.foldr min a := by
  induction xs with
  | nil => simpa using ha
  | cons y ys ih =>
    simp only [List.foldr_cons]
    exact le_min (h y (by simp)) (ih (fun x hx => h x (by simp [hx])))

theorem foldr_min_le_of_mem (xs : List ℤ) (a x : ℤ) (h : x ∈ xs) :
    xs.foldr min a ≤ x := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih h)

theorem foldr_min_le_init (xs : List ℤ) (a : ℤ) : xs.foldr min a ≤ a := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldr_cons]
    exact (min_le_right _ _).trans ih

theorem lowAt_le_minCharge (side : Bool) (p : List ℕ) (r : ℕ) :
    lowAt side r ≤ minCharge side p r := by
  by_cases h : r ≤ 1
  · rw [minCharge, if_pos h, lowAt, if_pos h]
  · rw [minCharge, if_neg h]
    apply foldr_min_ge
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      obtain ⟨hy1, hy2⟩ := List.mem_filter.mp hy
      unfold chargePairs at hy1
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hy1
      have hl : q.length = r + 1 := by simpa using hy2
      exact low_le_signed side q r hl
    · exact (lowAt_nonpos side r).trans (by norm_num)

theorem ratio_le (side : Bool) (p : List ℕ) (e r : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ e) :
    (r : ℤ) * ratioMin side p e ≤ minCharge side p r := by
  have hG0 : ratioMin side p e ≤ 0 := foldr_min_le_init _ _
  by_cases hr : r ≤ 1
  · have hr1 : r = 1 := by omega
    subst hr1
    rw [minCharge, if_pos (le_refl 1)]
    simpa using hG0
  · rw [minCharge, if_neg hr]
    have hr0 : (0 : ℤ) ≤ (r : ℤ) := by positivity
    apply foldr_min_ge
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      obtain ⟨hy1, hy2⟩ := List.mem_filter.mp hy
      have hm : y.1 = r + 1 := by simpa using hy2
      have hmem : y.2 / ((y.1 - 1 : ℕ) : ℤ) ∈ (((chargePairs side p).filter
          (fun x => decide (3 ≤ x.1 ∧ x.1 ≤ e + 1))).map (fun x => x.2 / ((x.1 - 1 : ℕ) : ℤ))) :=
        List.mem_map.mpr ⟨y, List.mem_filter.mpr ⟨hy1, by simp; omega⟩, rfl⟩
      have hle := foldr_min_le_of_mem _ 0 _ hmem
      have hy1' : ((y.1 - 1 : ℕ) : ℤ) = (r : ℤ) := by rw [hm]; simp
      rw [hy1'] at hle
      calc (r : ℤ) * ratioMin side p e ≤ (r : ℤ) * (y.2 / (r : ℤ)) :=
            mul_le_mul_of_nonneg_left hle hr0
        _ ≤ y.2 := Int.mul_ediv_self_le (by omega)
    · have h := mul_le_mul_of_nonneg_left hG0 hr0
      rw [mul_zero] at h
      linarith

theorem ratio_sum_le (side : Bool) (p rs : List ℕ) (hpos : ∀ r ∈ rs, 0 < r) :
    ((rs.sum : ℕ) : ℤ) * ratioMin side p rs.sum ≤ (rs.map (minCharge side p)).sum := by
  have h : ∀ r ∈ rs, (r : ℤ) * ratioMin side p rs.sum ≤ minCharge side p r :=
    fun r hr => ratio_le side p rs.sum r (hpos r hr) (List.le_sum_of_mem hr)
  generalize ratioMin side p rs.sum = G at h ⊢
  clear hpos
  induction rs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.map_cons, Nat.cast_add, add_mul]
    have h1 := h x (by simp)
    have h2 := ih (fun r hr => h r (by simp [hr]))
    linarith

theorem tally_sq_le (rs : List ℕ) : tally (fun r => r*r) rs ≤ rs.sum * rs.sum := by
  induction rs with
  | nil => simp [tally]
  | cons x xs ih =>
    simp only [tally, List.map_cons, List.sum_cons] at ih ⊢
    have h2 : (x + xs.sum) * (x + xs.sum) = x * x + xs.sum * xs.sum + 2 * (x * xs.sum) := by ring
    rw [h2]
    linarith [Nat.zero_le (x * xs.sum)]

set_option maxRecDepth 100000 in
theorem worstCheck : ∀ side : Bool, ∀ e : Fin {E + 1}, ∀ qs ∈ parts e.val e.val 1,
    scoreOK e.val (tally (fun r => r*r) qs) (worstAt side e.val + (qs.map (lowAt side)).sum) = true := by
  decide +kernel
"""
    j = s.index('def checkFrom (side : Bool)')
    s = s[:j] + tiers.lstrip('\n') + '\n' + s[j:]
    # ---- the prefix-tree checks now use profileOK2
    # ---- pruned enumeration (anchor and cost budgets) + its completeness lemma
    n = len(cert['shapes'])
    s = sub(s, f"""def enumProfile (side : Bool) : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => [[]]
  | n + 1, lo, cap =>
      [] :: (List.range' lo ({n}-lo)).flatMap (fun k =>
        if width side k ≤ cap then (enumProfile side n k (cap-width side k)).map (List.cons k)
        else [])""", f"""def enumProfile (side : Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _, _, _ => [[]]
  | n + 1, lo, cap, acap, ccap =>
      [] :: (List.range' lo ({n}-lo)).flatMap (fun k =>
        if width side k ≤ cap ∧ isAnchor k ≤ acap ∧ cost k ≤ ccap then
          (enumProfile side n k (cap-width side k) (acap - isAnchor k) (ccap - cost k)).map (List.cons k)
        else [])""")
    i0 = s.index('theorem enumProfile_complete')
    i1 = s.index('theorem parts_complete')
    s = s[:i0] + f"""theorem enumProfile_complete (side : Bool) (n lo cap acap ccap : ℕ) (p : List ℕ)
    (hn : p.length ≤ n) (hlo : ∀ k ∈ p, lo ≤ k ∧ k < {n})
    (hs : p.Pairwise (· ≤ ·)) (hc : widths side p ≤ cap)
    (hA : tally isAnchor p ≤ acap) (hC : tally cost p ≤ ccap) :
    p ∈ enumProfile side n lo cap acap ccap := by
  induction n generalizing p lo cap acap ccap with
  | zero =>
    have hp : p = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
    simp [hp, enumProfile]
  | succ n ih =>
    cases p with
    | nil => simp [enumProfile]
    | cons k tail =>
      have hk := hlo k (by simp)
      have hpair := List.pairwise_cons.mp hs
      have hc' : width side k + widths side tail ≤ cap := hc
      have hA' : isAnchor k + tally isAnchor tail ≤ acap := hA
      have hC' : cost k + tally cost tail ≤ ccap := hC
      simp only [enumProfile, List.mem_cons, List.mem_flatMap, List.mem_range'_1, List.mem_map]
      right
      refine ⟨k, ⟨hk.1, by omega⟩, ?_⟩
      rw [if_pos ⟨by omega, by omega, by omega⟩]
      apply List.mem_map.mpr
      exact ⟨tail, ih k (cap-width side k) (acap - isAnchor k) (ccap - cost k) tail (by simpa using hn)
        (fun j hj => ⟨hpair.1 j hj, (hlo j (by simp [hj])).2⟩) hpair.2 (by omega) (by omega) (by omega), rfl⟩

""" + s[i1:]
    # ---- profile_bound: old proof becomes full_bound (tier 3); new dispatcher
    head = 'theorem profile_bound (side : Bool) (p rs : List ℕ)\n'
    i0 = s.index(head)
    i1 = s.index('\ndef rawBits')
    old = s[i0:i1]
    sig_end = old.index(':= by\n') + len(':= by\n')
    signature = old[:sig_end]
    full = old.replace('theorem profile_bound', 'theorem full_bound', 1)
    full = sub(full, '    (he : rs.sum = widths side p - 20) (hpos : ∀ r ∈ rs, 0 < r) :\n',
               '    (he : rs.sum = widths side p - 20) (hpos : ∀ r ∈ rs, 0 < r)\n    (hp0 : profileOK side p = true) :\n')
    full = sub(full, f"""  have hprof := enumProfile_complete side 13 0 {W} p hlen (fun k hk => ⟨Nat.zero_le _, hb k hk⟩) hs hw₂
  have hp := List.all_eq_true.mp (profilesCheck side) p hprof
""", "  have hp := hp0\n")
    concl = """    1000 * score rs.sum (tally (fun r => r*r) rs) ≤
      ((base side + (p.map (payment side)).sum + (rs.map (minCharge side p)).sum : ℤ) : ℝ) := by
"""
    assert concl in signature
    new = f"""theorem tier2_bound (side : Bool) (p rs : List ℕ) (hpos : ∀ r ∈ rs, 0 < r)
    (h2 : scoreOK rs.sum (rs.sum * rs.sum)
      (base side + (p.map (payment side)).sum + ((rs.sum : ℕ) : ℤ) * ratioMin side p rs.sum) = true) :
{concl}  have hmono := score_mono rs.sum (tally_sq_le rs)
  have hG := ratio_sum_le side p rs hpos
  calc 1000 * score rs.sum (tally (fun r => r*r) rs) ≤ 1000 * score rs.sum (rs.sum * rs.sum) := by
        linarith
    _ ≤ _ := scoreOK_sound h2
    _ ≤ _ := Int.cast_le.mpr (by linarith)

theorem tier1_bound (side : Bool) (p rs : List ℕ) (hw₂ : widths side p ≤ {W})
    (he : rs.sum = widths side p - 20) (hpos : ∀ r ∈ rs, 0 < r)
    (h1 : worstAt side rs.sum ≤ base side + (p.map (payment side)).sum) :
{concl}  have hlength (ls : List ℕ) (h : ∀ r ∈ ls, 0 < r) : ls.length ≤ ls.sum := by
    induction ls with
    | nil => simp
    | cons x xs ih =>
      have hx := h x (by simp)
      have hxs := ih (fun y hy => h y (by simp [hy]))
      simp only [List.length_cons, List.sum_cons]
      omega
  let ls := rs.mergeSort (fun a b => decide (a ≤ b))
  have hperm : ls.Perm rs := List.mergeSort_perm _ _
  have hls : ls.Pairwise (· ≤ ·) := by
    simpa only [decide_eq_true_eq] using
      (List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b))
        (fun a b c hab hbc => decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
        (fun a b => by simp [le_total]) rs)
  have hx := parts_complete rs.sum rs.sum 1 ls
    (by rw [hperm.length_eq]; exact hlength rs hpos) hperm.sum_eq
    (fun r hr => hpos r (hperm.mem_iff.mp hr)) hls (by decide)
  have hE : rs.sum < {E + 1} := by omega
  have hw : scoreOK rs.sum (tally (fun r => r*r) ls) (worstAt side rs.sum + (ls.map (lowAt side)).sum) = true :=
    worstCheck side ⟨rs.sum, hE⟩ ls hx
  have hsc := scoreOK_sound hw
  have hq : tally (fun r => r*r) ls = tally (fun r => r*r) rs := by
    unfold tally
    exact (hperm.map _).sum_eq
  rw [hq] at hsc
  have hlow : (ls.map (lowAt side)).sum ≤ (ls.map (minCharge side p)).sum :=
    List.sum_le_sum (fun r _ => lowAt_le_minCharge side p r)
  have h3 : (ls.map (minCharge side p)).sum = (rs.map (minCharge side p)).sum := (hperm.map _).sum_eq
  have h4 : ((worstAt side rs.sum + (ls.map (lowAt side)).sum : ℤ) : ℝ) ≤
      ((base side + (p.map (payment side)).sum + (rs.map (minCharge side p)).sum : ℤ) : ℝ) :=
    Int.cast_le.mpr (by linarith)
  exact hsc.trans h4

{signature}  have hprof := enumProfile_complete side 13 0 {W} {A} {CB} p hlen (fun k hk => ⟨Nat.zero_le _, hb k hk⟩) hs hw₂ ha hc
  have hp2 := List.all_eq_true.mp (profilesCheck side) p hprof
  have hh : 20 ≤ widths side p ∧ tally isAnchor p ≤ {A} ∧ tally cost p ≤ {CB} := ⟨hw₁, ha, hc⟩
  rw [profileOK2, if_pos hh] at hp2
  simp only [Bool.or_eq_true] at hp2
  rcases hp2 with hq | hfull
  · simp only [quickOK, Bool.or_eq_true, decide_eq_true_eq] at hq
    rw [← he] at hq
    rcases hq with h1 | h2
    · exact tier1_bound side p rs hw₂ he hpos h1
    · exact tier2_bound side p rs hpos h2
  · exact full_bound side p rs hlen hb hs hw₁ hw₂ ha hc he hpos hfull
"""
    s = s[:i0] + full + '\n' + new + s[i1:]
    return s


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('cert'); ap.add_argument('template'); ap.add_argument('out')
    ap.add_argument('--ns', required=True)
    ap.add_argument('--leaf', type=float, default=0.01)
    a = ap.parse_args()
    cert = json.load(open(a.cert))
    open(a.out, 'w').write(emit_tiered(cert, open(a.template).read(), a.ns, a.leaf))
    print('wrote', a.out)
