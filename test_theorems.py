"""Check the regression corpus and reject stale or corrupted evidence."""
from collections import Counter
import json
from pathlib import Path
import tempfile
import unittest

import catalogue
from theorems import ROOT, search
from leanpipe import printed_root


def read(path):
    return json.loads((ROOT/path).read_text())


class CatalogueTests(unittest.TestCase):
    def test_inventory(self):
        stats, roots = catalogue.summarize(ROOT/'inventory')
        self.assertEqual((stats['total'], stats['union'], stats['directions']), (29446,15627,21492))
        self.assertEqual((stats['pairs'],stats['participants']), (17849,13951))
        self.assertEqual(len(set(roots)), 39341)
        self.assertEqual(read('inventory/audit.json')['nanoda'], 'PASS')

    def test_cases(self):
        cases = read('theorem_cases.json')
        report = read('theorem_evidence/audit.json')
        rows = report['results']
        self.assertEqual({k:r['statement'] for k,r in rows.items()}, cases)
        self.assertEqual((report['lean'],report['nanoda']),('PASS','PASS'))
        self.assertEqual(Counter(r.get('depth') for r in rows.values()), {1:7,2:12,3:1,None:4})
        self.assertEqual(len(set(report['roots'])),20)
        pool = {r['source'] for r in read('inventory/catalogue.json')['rules']}
        used = {u.split(' [')[0] for r in rows.values() for u in r.get('used',[])}
        self.assertTrue(used <= pool)
        self.assertEqual(len(used),27)
        self.assertEqual(rows['even_add']['used'], ['Even.add'])
        self.assertIn('Even.add', rows['even_odd']['used'])
        self.assertEqual(len(rows['preimage']['used']),3)

    def test_one_round(self):
        small = read('one_round/audit.json')
        full = read('theorem_evidence/audit.json')
        self.assertEqual((small['proved'],small['unknown'],small['nanoda']), (7,17,'PASS'))
        self.assertEqual(read('one_round/inputs.json'),read('theorem_evidence/inputs.json'))
        self.assertEqual(set(small['roots']),{r['theorem'] for r in full['results'].values()
                                                if r.get('depth')==1})

    def test_binder_headers(self):
        self.assertTrue(printed_root('theorem Goal (n : Nat) :', 'Goal'))
        self.assertTrue(printed_root('theorem Goal :', 'Goal'))
        self.assertFalse(printed_root('theorem Goal_extra :', 'Goal'))
        self.assertFalse(printed_root('theorem Goal.sub :', 'Goal'))
        self.assertFalse(printed_root('axiom Goal :', 'Goal'))

    def test_controls(self):
        rows = read('theorem_evidence/audit.json')['results']
        counter = read('counterexamples/audit.json')
        self.assertEqual(counter['nanoda'],'PASS')
        unknown = {k for k,r in rows.items() if r['status']=='UNKNOWN'}
        self.assertEqual(unknown, set(counter['results']))
        for k in unknown:
            self.assertNotIn('theorem', rows[k])
            self.assertEqual(counter['results'][k]['statement'], '¬ ('+rows[k]['statement']+')')
            self.assertIn('¬ ('+rows[k]['statement']+')',(ROOT/'counterexamples/Claims.lean').read_text())

    def test_tampering(self):
        with tempfile.TemporaryDirectory() as tmp:
            dst = Path(tmp)
            (dst/'SHA256SUMS').write_text('0'*64+'  catalogue.json\n')
            (dst/'catalogue.json').write_text('{}')
            with self.assertRaisesRegex(RuntimeError,'changed'):
                catalogue.replay(dst)
            with self.assertRaisesRegex(RuntimeError,'missing exported theorem'):
                raw = dst/'proof.ndjson'
                raw.write_text('{"meta":{}}\n{"in":1,"str":{"pre":0,"str":"AdynatosRule0"}}\n')
                catalogue.audit_export(raw,['AdynatosRule0'])
            with self.assertRaisesRegex(RuntimeError,'fresh'):
                search({'example':'False'},1,dst)


if __name__ == '__main__':
    unittest.main()
