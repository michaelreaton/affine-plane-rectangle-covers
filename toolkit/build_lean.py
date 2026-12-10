"""Build every capped-case proof and the combined theorem `AG25.CappedAll`, with modules compiled in parallel.

  python build_lean.py LEAN_DIR BUILD_DIR [--jobs J] [--chunks K] [--lean PATH]

LEAN_DIR is this repository's `lean/`. LEAN_PATH must already contain Mathlib and `PEqualNP.Defs` (a built
open-goat/pequalnp-proofs checkout; see the main README). Layout under BUILD_DIR:
  AG25All/A{a}.lean   a = 0..6, copies of the single-file proofs (a = 4 is L_meta_171528.lean);
  T{a}/Defs.lean, T{a}/C###.lean, T{a}/Main.lean   a = 7..13, AG25_Tier{a}.lean split into a definitions module,
                      K modules holding the leaf `decide +kernel` checks (round-robin) and a final module;
  AG25All/Main.lean   the combined theorem (also committed as lean/AG25_CappedAll.lean).
Splitting only moves declarations between files: the statements are copied verbatim, and `#print axioms` in
AG25All/Main reports the axioms of `AG25.CappedAll` and of everything it depends on, across all imported modules. `lean -j` does not parallelise these kernel checks; separate
processes do.
"""
import argparse, os, re, shutil, subprocess, sys, time

SINGLE = {0: 'AG25_Capped0', 1: 'AG25_Capped1', 2: 'AG25_Capped2', 3: 'AG25_Capped3',
          4: 'L_meta_171528', 5: 'AG25_Capped5', 6: 'AG25_Capped6'}
TIERS = range(7, 14)
CHK = 'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem chk'
TAIL = '(Finset.univ.filter (fun k : Fin 13 => (R k).card * (C k).card = 44)).card ≠ {})'


def final_theorem(src):
    """(name, statement) of the last top-level theorem of a proof file."""
    m = list(re.finditer(r'^theorem (\S+) : ', src, re.M))[-1]
    return m.group(1), src[m.end():src.index(':= by', m.end())].strip()


def split(src, tag, K):
    """Split an emitted single-file proof into {module: text}."""
    m = re.search(r'^namespace (\S+)\n', src, re.M)
    ns = m.group(1)
    opens = re.findall(r'^open .*\n', src[m.end():m.end() + 2000], re.M)
    blocks = re.split(r'(?=^' + re.escape(CHK) + ')', src, flags=re.M)
    pre, chk = blocks[0], blocks[1:]
    last = chk[-1]
    t = re.search(r'\ntheorem profilesCheck', last)
    rest = last[t.start():]
    chk[-1] = last[:t.start()] + '\n'
    leaves = [b for b in chk if b.rstrip().endswith('decide +kernel') and 'checkFrom_split' not in b]
    inner = [b for b in chk if b not in leaves]
    K = min(K, len(leaves))
    hdr = lambda imps: '\n'.join(imps) + f'\n\nnamespace {ns}\n\n' + ''.join(opens) + '\n'
    mods = {'Defs': pre.rstrip() + f'\n\nend {ns}\n'}
    for c in range(K):
        mods[f'C{c:03d}'] = hdr([f'import {tag}.Defs']) + ''.join(leaves[c::K]) + f'\nend {ns}\n'
    mods['Main'] = (hdr([f'import {tag}.Defs'] + [f'import {tag}.C{c:03d}' for c in range(K)])
                    + ''.join(inner) + rest.lstrip('\n'))
    return mods


def combined(names, ref):
    full = ref[:-len(TAIL.format(6))] + 'False)'
    imps = [f'import AG25All.A{a}' for a in SINGLE] + [f'import T{a}.Main' for a in TIERS]
    cases = '\n'.join(f'  · exact {names[a]} t R C hR hC hcover ha hn' for a in range(14))
    return '\n'.join(imps) + f'''

/-- No 13-cover of the zeros of the AG(2,5) 25×25 five-direction non-incidence matrix by maximal all-zero
rectangles of area at most 44, whatever the number of area-44 rectangles (the cases a = 0..13 combined). -/
theorem AG25.CappedAll : {full} := by
  intro t R C hR hC hcover ha
  have hle : (Finset.univ.filter (fun k : Fin 13 => (R k).card * (C k).card = 44)).card ≤ 13 :=
    (Finset.card_filter_le _ _).trans (by simp)
  generalize hn : (Finset.univ.filter (fun k : Fin 13 => (R k).card * (C k).card = 44)).card = n at hle
  interval_cases n
{cases}

#print axioms AG25.CappedAll
'''


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('lean_dir'); ap.add_argument('build_dir')
    ap.add_argument('--jobs', type=int, default=os.cpu_count())
    ap.add_argument('--chunks', type=int, default=144)
    ap.add_argument('--lean', default=shutil.which('lean') or 'lean')
    ap.add_argument('--emit-only', action='store_true', help='write the modules, do not compile')
    a = ap.parse_args()
    if a.jobs < 1 or a.chunks < 1:
        ap.error('--jobs and --chunks must be positive')
    root = os.path.abspath(a.build_dir)
    files = {}
    names = {}
    stmts = {}
    for k, base in SINGLE.items():
        src = open(os.path.join(a.lean_dir, base + '.lean')).read()
        names[k], stmts[k] = final_theorem(src)
        files[f'AG25All/A{k}'] = src
    deps = {f'AG25All/A{k}': [] for k in SINGLE}
    for k in TIERS:
        src = open(os.path.join(a.lean_dir, f'AG25_Tier{k}.lean')).read()
        names[k], stmts[k] = final_theorem(src)
        mods = split(src, f'T{k}', a.chunks)
        chunks = [f'T{k}/{m}' for m in mods if m.startswith('C')]
        for m, text in mods.items():
            files[f'T{k}/{m}'] = text
        deps[f'T{k}/Defs'] = []
        for c in chunks:
            deps[c] = [f'T{k}/Defs']
        deps[f'T{k}/Main'] = [f'T{k}/Defs'] + chunks
    ref = stmts[6]
    for k in range(14):
        assert stmts[k] == ref[:-len(TAIL.format(6))] + TAIL.format(k), f'statement for a = {k} differs'
    print('14 statements identical up to the count a', flush=True)
    files['AG25All/Main'] = combined(names, ref)
    deps['AG25All/Main'] = [f'AG25All/A{k}' for k in SINGLE] + [f'T{k}/Main' for k in TIERS]
    for m, text in files.items():
        os.makedirs(os.path.dirname(os.path.join(root, m)), exist_ok=True)
        open(os.path.join(root, m + '.lean'), 'w').write(text)
    if a.emit_only:
        return
    env = dict(os.environ)
    env['LEAN_PATH'] = ':'.join(filter(None, [root, env.get('LEAN_PATH')]))
    # longest-known jobs first among the ready ones: the a = 6 single file and the tier Defs
    prio = lambda m: (0 if m in ('AG25All/A6', 'AG25All/A5') else 1, m)
    done, running, failed = set(), {}, []
    t0 = time.time()
    while len(done) + len(failed) < len(files) and not failed:
        ready = sorted((m for m in files if m not in done and m not in running
                        and all(d in done for d in deps[m])), key=prio)
        while ready and len(running) < a.jobs:
            m = ready.pop(0)
            log = open(os.path.join(root, m + '.log'), 'w')
            running[m] = (subprocess.Popen([a.lean, '-R', root, '-o', os.path.join(root, m + '.olean'),
                                            os.path.join(root, m + '.lean')], stdout=log, stderr=subprocess.STDOUT,
                                           env=env, cwd=root), time.time())
        pid, status = os.wait()
        for m, (p, ts) in list(running.items()):
            if p.pid == pid:
                del running[m]
                p.returncode = os.waitstatus_to_exitcode(status)
                (done.add if p.returncode == 0 else failed.append)(m)
                if not m.startswith('T') or m.endswith(('Defs', 'Main')) or p.returncode:
                    print(f'{m}: rc {p.returncode}, {time.time() - ts:.0f} s (at {time.time() - t0:.0f} s)', flush=True)
    for p, _ in running.values():
        p.wait()
    if failed:
        for m in failed:
            print(f'FAILED {m}:\n' + open(os.path.join(root, m + '.log')).read()[-3000:])
        sys.exit(1)
    print(open(os.path.join(root, 'AG25All/Main.log')).read().strip())
    print(f'all modules built in {time.time() - t0:.0f} s')


if __name__ == '__main__':
    main()
