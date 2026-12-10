"""Independent re-check of a certificate JSON with the ORIGINAL pure-Python checker (certgen.Checker/verify)."""
import json, sys, time
import certgen as CG
c = json.load(open(sys.argv[1])); S = CG.Spec(c['a'], c['emax'])
ic = {'pay': {False: c['pay_false'], True: c['pay_true']}, 'charge': {tuple(h): v for h, v in c['charge']},
      'base': {False: c['base_false'], True: c['base_true']}, 'slot': c['slot'], 'anchor': c['anchor'], 'costB': c['costB']}
t = time.time(); fin = CG.verify(S, ic)
print(sys.argv[1], 'a', c['a'], 'VERIFIED by original checker, final', fin, '%.0fs' % (time.time() - t), flush=True)
