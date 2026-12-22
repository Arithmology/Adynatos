"""Exact quotients, square gaps, moving translations and negative controls."""
import json
from pathlib import Path
import shutil
import tempfile
import unittest

from theorems import ROOT, coupled, search, tool_env
from leanpipe import certify
import cubic_lift
import fixed_offset
import jump

VARIABLE = {'aabb':4,'bb':4,'aab':4,'b':4,'aaa':-1,'a':-8,'':1}
OTHER = (2,[1,3],[2,1,-1,2])


class CoupledSearch(unittest.TestCase):
    def test_exact_quotient(self):
        # The rational discriminant is zero at 0. At 1 the quotient is
        # integral, but 5 is not a square.
        self.assertEqual(coupled.point(4,1,-1),('division',0))
        self.assertEqual(coupled.point(8,1,8),('square',2))
        self.assertIsNone(coupled.point(-8,1,-16))
        self.assertIsNone(coupled.point(0,-8,0))
        self.assertEqual(coupled.point(0,0,1),('zero',0))

    def test_coverage(self):
        cert = coupled.search(VARIABLE)
        self.assertEqual(set(cert['points']),set(range(-7,8)))
        self.assertEqual([x['kind'] for x in cert['ends']],['division']*2)
        swap = jump.substitute(VARIABLE,{'a':{'b':1},'b':{'a':1}})
        self.assertEqual(coupled.search(swap)['x'],'b')
        del cert['points'][-7]
        with self.assertRaises(ValueError):
            coupled.emit(VARIABLE,'ab',cert)

    def test_nonintegral_shift(self):
        self.assertIsNone(coupled.extract({**VARIABLE,'b':3},'a','b'))
        self.assertIsNone(coupled.divide([1,1],[0,1]))
        self.assertIsNone(coupled.plan([0,4],[1],[0,-3,0,1]))

    def test_moving(self):
        self.assertEqual(coupled.moving(*OTHER)['step'],16)
        self.assertIsNone(coupled.moving(*OTHER,limit=15))
        self.assertIsNone(coupled.moving(1,[2],[5,0,0,0,0,1]))
        m = coupled.moving(3,[0,2],[5,0,0,1])
        self.assertEqual((m['step'],m['p']),(3,{'nnnu':6,'nt':3,'nu':3}))

    def test_omitted_divisor(self):
        args = 1,[1],[2,1,1,1],0
        cert = fixed_offset.plan(*args)
        del cert['rows'][2]
        with self.assertRaises(ValueError):
            fixed_offset.emit(*args,cert)
        self.assertIsNone(fixed_offset.plan(1,[1],[0,1,1,1],0))
        # n=0, u=1, Q=3, w=4.
        self.assertIsNone(fixed_offset.plan(1,[1],[3,1,1,1],0))

    def test_planted_squares(self):
        for t in range(-4,5):
            for v in range(-3,4):
                d = 4*(t*t+1)
                r = [d*v*(v+1)-t**3-8*t,8,0,1]
                self.assertIsNone(coupled.plan([4,0,4],[1],r),(t,v))

    def test_lifts(self):
        self.assertIsNone(cubic_lift.plan(17,1,4,1))
        self.assertIsNone(cubic_lift.plan(-9,6,244,1))
        self.assertEqual(set(cubic_lift.plan(-18,12,61,2)),set(cubic_lift.PRIMES))


@unittest.skipUnless(all(shutil.which(x,path=tool_env()['PATH']) for x in
                         ('lean','leanexport','nanoda_bin')), 'requires both proof checkers')
class CoupledProofs(unittest.TestCase):
    def test_search(self):
        cases = json.loads((ROOT/'research/coupled/cases.json').read_text())
        with tempfile.TemporaryDirectory() as tmp:
            report = search(cases,3,Path(tmp)/'proofs')
        self.assertEqual((report['lean'],report['nanoda']),('PASS','PASS'))
        self.assertEqual({k for k,v in report['results'].items() if v['status']=='PROVED'},
                         {'split','multiple','square','translated','variable','quartic'})
        for name in ('variable','quartic'):
            self.assertEqual(report['results'][name]['seed']['method'],'coupled')

    def test_transfer(self):
        # Change the cubic, the multiplier and the affine total together.
        args = (*OTHER,0)
        prop,pf = fixed_offset.emit(*args,fixed_offset.plan(*args))
        libs = {m:ROOT/'lean'/(m+'.lean') for m in ['Integrality','Coupled','FixedOffset']}
        claims = {'full':('Checked.full',prop,pf.replace('\n','\n  '))}
        with tempfile.TemporaryDirectory() as tmp:
            report = certify({},Path(tmp)/'proofs',libs,claims,{})
        self.assertEqual((report['lean'],report['nanoda']),('PASS','PASS'))


if __name__=='__main__':
    unittest.main()
