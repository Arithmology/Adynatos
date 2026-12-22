"""Generator and coverage checks for proper cubic suborders."""
from itertools import product
import json
from pathlib import Path
import shutil
import tempfile
import unittest

from research.known_cubics import generators
from cubic_index import transform
from order_units import claim, dot, multiplication, plan
from leanpipe import tool_env
from recheck import recheck


class OrderUnits(unittest.TestCase):
    def test_denominators(self):
        for (poly,gen),D in zip(generators.ORDERS,[3,2],strict=True):
            change = transform(poly,gen)
            denominator,radicand,rows = plan(poly,gen)
            self.assertEqual((denominator,radicand),(D,change['poly'][2]))
            for v,M in rows:
                self.assertEqual(transform(poly,v)['poly'][2],1)
                cols = multiplication(poly,v)
                for j,col in enumerate(zip(*M)):
                    self.assertEqual(tuple(dot(row,col) for row in change['forward']),
                                     tuple(D*a for a in cols[j]))
            for x in product(range(D),repeat=3):
                if transform(poly,x)['poly'][2]%D:
                    self.assertTrue(any(all(dot(r,x)%D==0 for r in M) for _,M in rows))

    def test_missing_multiplier(self):
        poly,gen = generators.ORDERS[0]
        self.assertIsNone(claim(poly,gen,radius=2))
        D,_,rows = plan(poly,gen)
        x = (1,1,0)
        self.assertNotEqual(transform(poly,x)['poly'][2]%D,0)
        self.assertEqual([v for v,M in rows if all(dot(r,x)%D==0 for r in M)],[(-1,3,-1)])

    def test_reject(self):
        self.assertIsNone(claim(*generators.ORDERS[0],index_limit=2))
        self.assertIsNone(claim((0,0,2),(0,1,0)))
        self.assertIsNone(claim((0,0,2),(0,0,0)))
        self.assertIsNone(claim((0,0,2),(1,0,1)))
        with self.assertRaises(ValueError):
            plan((True,0,3),(1,2,3))
        with self.assertRaises(ValueError):
            plan(*generators.ORDERS[0],radius=-1)

    def test_scope(self):
        cases = json.loads((generators.local.HERE/'cases.json').read_text())
        roots = generators.claims(cases)
        self.assertTrue(set(cases).isdisjoint(roots))
        for tag in ('primeA','primeB'):
            prop = roots[tag+'ClassReduction'][1]
            self.assertTrue(prop.endswith(cases[tag]))
            for condition in ['Linked E','minkowskiNormBound','covered E 599']:
                self.assertIn(condition,prop)
            self.assertNotIn('Single',prop)
        self.assertNotIn('primeCClassReduction',roots)
        self.assertIn('primeCSilent',roots)

    @unittest.skipUnless(all(shutil.which(x,path=tool_env()['PATH']) for x in
                             ('lean','leanexport','nanoda_bin')), 'Lean and Nanoda required')
    def test_certificates(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)/'proofs'
            audit = generators.run(out)
            self.assertEqual((audit['lean'],audit['nanoda']),('PASS','PASS'))
            self.assertEqual(len(audit['results']),8)
            recheck(out,quiet=True)
