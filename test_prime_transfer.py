"""Boundary checks for common primes and the independent field obligations."""
import json
from pathlib import Path
import shutil
import tempfile
import unittest

from research.known_cubics import prime_lifts
from prime_transfer import claim, factor
from leanpipe import tool_env
from recheck import recheck


class PrimeTransfer(unittest.TestCase):
    def test_selection(self):
        for d,e in [(0,2),(2,0),(2,5),(2,2),(2,4),(2,8),(2,-16),(-1,5)]:
            self.assertIsNone(claim(d,e))
        self.assertEqual(factor(2,10),5)
        self.assertEqual(factor(-2,-14),7)
        self.assertEqual(factor(2,-6),-3)
        self.assertIsNone(factor(2,2*(10**50+1)**3))
        with self.assertRaises(ValueError):
            claim(True,5)

    def test_compatible_roots(self):
        for d,e in prime_lifts.PAIRS:
            m = factor(d,e)
            count = 0
            for p in (5,7,11,13,17,19,23,29,31,37,41,43,47):
                if (3*d*m)%p==0:
                    continue
                for t in range(p):
                    if (t**3-d)%p:
                        continue
                    for s in range(p):
                        if (s**3-e)%p==0:
                            r = s*pow(t,-1,p)%p
                            self.assertEqual(r**3%p,m%p)
                            self.assertEqual(t*r%p,s)
                            count += 1
            self.assertGreater(count,0)

    def test_scope(self):
        cases = json.loads((prime_lifts.local.HERE/'cases.json').read_text())
        roots = prime_lifts.claims(cases)
        self.assertTrue(set(cases).isdisjoint(roots))
        for tag in ('primeA','primeB'):
            prop = roots[tag+'Reduction'][1]
            self.assertTrue(prop.endswith(cases[tag]))
            for condition in ['Linked E','covered E 599','Single 2','Single 10']:
                self.assertIn(condition,prop)
            self.assertNotIn('lifts E',prop)
        self.assertNotIn('primeCReduction',roots)
        self.assertIn('primeCSilent',roots)

    @unittest.skipUnless(all(shutil.which(x,path=tool_env()['PATH']) for x in
                             ('lean','leanexport','nanoda_bin')), 'Lean and Nanoda required')
    def test_certificates(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)/'proofs'
            audit = prime_lifts.run(out)
            self.assertEqual((audit['lean'],audit['nanoda']),('PASS','PASS'))
            self.assertEqual(len(audit['results']),8)
            recheck(out,quiet=True)
