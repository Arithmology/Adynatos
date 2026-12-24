"""Strict division gaps, projections, and rational families."""
import json
from math import gcd
from pathlib import Path
import shutil
import tempfile
import unittest

from theorems import ROOT, search, tool_env
from leanpipe import certify
import integrality
import pencil
import projection


class IntegralityTests(unittest.TestCase):
    def test_scaled_and_signed(self):
        # Clearing the complete polynomial quotient leaves a remainder of 1.
        d,n = [3,0,2],[1,0,2,0,1]
        g = integrality.gap(d,n)
        self.assertEqual(g['right']['m'],4)
        self.assertEqual(g['right']['q'],[1,0,2])
        self.assertIsNotNone(integrality.gap([-c for c in d],n))
        g['left']['low'][0] = 0
        with self.assertRaises(ValueError):
            integrality.exclusion(d,n,g)

    def test_signed_boundaries(self):
        for t in range(-12,13):
            for d in ([1,0,1],[2,1],[3,0,-1],[3,-5,2,-1]):
                value = sum(c*t**i for i,c in enumerate(d))
                for y in (-7,0,5):
                    n = [value*y-t**4,0,0,0,1]
                    self.assertIsNone(integrality.gap(d,n),(t,y,d))
        self.assertIsNone(integrality.gap([0],[1]))
        self.assertIsNone(integrality.gap([2,0,1],[0]))

    def test_projection(self):
        p = {'aa':1,'bb':-1,'cc':1,'':-2}
        cert = projection.discover(p)
        self.assertEqual(cert['form'],{'aa':1,'bb':-2})
        cert['degree'] = 3
        with self.assertRaises(ValueError):
            projection.emit(p,cert)
        self.assertIsNone(projection.discover({**p,'':-4}))
        self.assertIsNone(projection.discover({'aaa':1,'bbb':1,'ccc':1,'':-8}))

    def test_weighted_cubic(self):
        weights = [3,-1,-8,-1]
        p = [1,-5,2,4]
        cert = pencil.search(weights,p,p)
        d = cert['rows'][0]
        self.assertEqual(gcd(d[0],sum(d)),1)
        for t in range(-5,6):
            def ev(row):
                return sum(c*t**i for i,c in enumerate(row))
            point = [ev(row) for row in cert['rows']]
            x = point[cert['index']]
            self.assertEqual(pencil.polar(weights,point,point),0)
            self.assertNotEqual(x%point[0],0)
            self.assertEqual(ev(cert['U'])*point[0]+ev(cert['V'])*x,cert['C'])
        with self.assertRaises(ValueError):
            pencil.search(weights,p,[1,1,1,1])


@unittest.skipUnless(all(shutil.which(x,path=tool_env()['PATH']) for x in
                         ('lean','leanexport','nanoda_bin')),'Lean and Nanoda required')
class IntegralityProofs(unittest.TestCase):
    def test_search(self):
        cases = json.loads((ROOT/'benchmarks/integrality.json').read_text())
        with tempfile.TemporaryDirectory() as tmp:
            report = search(cases,3,Path(tmp)/'proofs')
        self.assertEqual((report['lean'],report['nanoda']),('PASS','PASS'))
        for key,row in report['results'].items():
            if key in ('touch','zero','integer'):
                self.assertEqual(row['status'],'UNKNOWN')
            else:
                self.assertEqual(row['status'],'PROVED')
                self.assertEqual(row['seed']['method'],'integrality')
                self.assertIn(row['seed']['name'],row['used'])

    def test_other_degrees(self):
        libs = {m:ROOT/'lean'/(m+'.lean') for m in ['AdynatosCatalogue','AdynatosResidues']}
        libs.update({m:ROOT/'lean'/(m+'.lean') for m in ['Jump','Dilation','Projection']})
        claims,inputs = {},{}
        for e,k in [(2,2),(4,3)]:
            p = {'a'*e:1,'b'*e:-1,'c'*e:1,'':-k}
            tag = f'Projection{e}'
            cert = projection.discover(p)
            prop,pf = projection.emit(p,cert)
            claims[tag] = (tag,prop,pf.replace('\n','\n  '))
            inputs[tag] = dict(poly=p,plan=cert)
        with tempfile.TemporaryDirectory() as tmp:
            audit = certify(inputs,Path(tmp)/'proofs',libs,claims,{})
        self.assertEqual((audit['lean'],audit['nanoda']),('PASS','PASS'))
