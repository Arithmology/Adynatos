"""Proof limits are distinct from an exclusion or a positive solution."""
import json
from math import gcd
from pathlib import Path
import shutil
import tempfile
import unittest

from research.known_cubics import shadows as s
from leanpipe import certify, tool_env
from norm_shadow import cover, lean_rows, primitive
from pure_order import norm
from recheck import recheck


class NormShadow(unittest.TestCase):
    def test_domain(self):
        rows = s.witnesses()
        self.assertEqual(len(rows),9)
        for (u,v),(x,y,w) in zip(sorted(s.requests()),rows,strict=True):
            self.assertEqual(tuple(i%5 for i in x),u)
            self.assertEqual(tuple(i%9 for i in y),v)
            self.assertEqual(norm(2,*x),norm(10,*y))
            self.assertEqual(gcd(norm(2,*x),15),1)
            a,b,c = x
            self.assertEqual(w[0]*(a*a-2*b*c)+w[1]*(2*c*c-a*b)+w[2]*(b*b-a*c),1)

    def test_abstain(self):
        self.assertIsNone(s.witnesses(16))
        self.assertIsNone(primitive(2,(2,0,0)))
        self.assertIsNone(cover(2,10,15,5,9,[],64))
        with self.assertRaises(ValueError):
            lean_rows(None)
        # Change only the multiplier to those used in the two exclusions.
        for u in ((-3,1,0),(3,-2,0)):
            views = []
            for y,z in s.product(range(2,9,3),range(1,9,3)):
                b = s.characters.times(10,u,(4*z+5*y,2*z+2*y,z+y))
                views.append(((0,4,0),tuple(i%9 for i in b)))
            self.assertIsNone(cover(2,10,15,5,9,views,64))

    def test_other_orders(self):
        for d in (2,5,7,11):
            a,b = (0,1,0),(0,2,0)
            rows = cover(d,-d,6*d+1,2,3,[(a,b)],1)
            self.assertEqual(len(rows),1)
            x,y,_ = rows[0]
            self.assertEqual(norm(d,*x),norm(-d,*y))

    @unittest.skipUnless(all(shutil.which(x,path=tool_env()['PATH']) for x in
                             ('lean','leanexport','nanoda_bin')), 'Lean and Nanoda required')
    def test_certificates(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)/'proofs'
            audit = s.run(out)
            self.assertEqual((audit['lean'],audit['nanoda']),('PASS','PASS'))
            self.assertEqual(set(audit['results']),{'ordinary','wild','image','predicates','characters'})
            self.assertEqual(json.loads((out/'obligations.json').read_text()),
                             dict(method_limit=['primeC'],cubic_refutations=[]))
            recheck(out,quiet=True)

    @unittest.skipUnless(shutil.which('lean',path=tool_env()['PATH']), 'Lean required')
    def test_missing_image_rejected_in_lean(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)/'proofs'
            libs = s.libraries(tmp,s.witnesses()[:-1])
            with self.assertRaisesRegex(RuntimeError,'ProjectionLimit.lean'):
                certify({},out,libs,s.claims(),{},nanoda=False)
            self.assertFalse(out.exists())
