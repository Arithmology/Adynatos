"""Arithmetic discovery, proof replay and rejection of incomplete certificates."""
import json
from itertools import product
from math import gcd, isqrt
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from theorems import ROOT, search, tool_env
from pilots.three_cubes import windows
import forced


CASES = json.loads((ROOT/'benchmarks/forced.json').read_text())


class FactorSearch(unittest.TestCase):
    def test_signed_witnesses(self):
        for n,x,y in product([3,5,7,9],range(-8,9),range(-8,9)):
            k = x**n+y**n
            plan = forced.sweep(n,k)
            if not k:
                self.assertIsNone(plan)
                continue
            self.assertFalse(plan['closed'])
            u,v = plan['solution']
            self.assertEqual(u**n+v**n,k)
        self.assertEqual(forced.sweep(3,-61)['solution'],[-5,4])

    def test_coverage_and_limits(self):
        for n in (3,5,7):
            sums = {x**n+y**n for x,y in product(range(-32,33),repeat=2)}
            for target in range(1,301):
                plan = forced.sweep(n,target,prime_limit=1)
                self.assertEqual(plan['r'],1)
                self.assertEqual(plan['closed'],target not in sums)
        self.assertIsNone(forced.sweep(3,830698,limit=5))
        self.assertTrue(forced.sweep(3,830698,limit=6)['closed'])
        self.assertEqual(forced.sweep(3,29,limit=0)['rows'],[])
        with self.assertRaises(ValueError):
            forced.sweep(4,17)
        with self.assertRaises(ValueError):
            forced.emit({'aaa':1,'bbb':1,'':-28},'ab',forced.sweep(3,28))
        with self.assertRaises(ValueError):
            forced.emit({'aaa':1,'bbb':1,'':-27},'ab',forced.sweep(3,29))
        for n,k in [(3,1),(3,27),(3,0),(3,-1),(9,17),(2,17)]:
            self.assertIsNone(forced.family(n,k))

    def test_recognition(self):
        s = ['+',['^',['var',7],3],['^',['var',2],3]]
        for e in [['-',s,830698],['-',830698,s]]:
            seed = forced.discover([e])
            self.assertEqual(seed['args'],[7,2])
            self.assertEqual(seed['plan']['target'],830698)
        for t in [s,['-',s,28],['-',s,['var',8]],['^',s,19],['-',s[1],s[2]]]:
            self.assertIsNone(forced.discover([t]))

    def test_surviving_splits(self):
        # Every selected residual passes each local test. At least one split
        # satisfies the cofactor restriction, but its discriminant misses a square.
        residues = []
        for m in range(2,257):
            cubes = {i**3%m for i in range(m)}
            residues.append((m,{(x+y)%m for x in cubes for y in cubes}))
        for key,claim in CASES.items():
            if not key.startswith('level_'):
                continue
            k = int(key.split('_')[1])
            z = int(claim.split('(')[1].split(')')[0])
            N = k-z**3
            self.assertTrue(all(N%m in ok for m,ok in residues))
            plan = forced.sweep(3,N)
            self.assertTrue(plan['closed'])
            r = plan['r']
            for i in range(1,len(plan['rows'])+1):
                d = i*r
                q,rem = divmod(abs(N),d)
                if rem or min(q,d)<2 or gcd(d,q)!=1 or q%3!=1:
                    continue
                if any(q%j==0 and j%3!=1 for j in range(2,isqrt(q)+1)):
                    continue
                delta = 4*q-d*d
                if delta>0 and delta%27==0:
                    self.assertNotEqual(isqrt(delta//3)**2,delta//3)
                    break
            else:
                self.fail(key)


ENV = tool_env()


@unittest.skipUnless(all(shutil.which(x,path=ENV['PATH']) for x in
                         ('lean','leanexport','nanoda_bin')),'Lean and Nanoda required')
class FactorProofs(unittest.TestCase):
    def test_batch(self):
        with tempfile.TemporaryDirectory() as tmp:
            report = search(CASES,3,Path(tmp)/'proofs')
        self.assertEqual((report['lean'],report['nanoda']),('PASS','PASS'))
        for key,row in report['results'].items():
            if key.startswith('control_'):
                self.assertEqual(row['status'],'UNKNOWN')
                self.assertNotIn('seed',row)
            else:
                self.assertEqual(row['status'],'PROVED')
                self.assertEqual(row['seed']['method'],'forced')
                self.assertIn(row['seed']['name'],row['used'])

    def test_unbounded(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)/'proofs'
            windows.submit([(3,114),(3,282),(5,47),(7,79)],out)
            audit = json.loads((out/'audit.json').read_text())
            self.assertEqual((audit['lean'],audit['nanoda']),('PASS','PASS'))
            self.assertEqual(len(audit['roots']),4)
            goals = json.loads((out/'obligations.json').read_text())
            self.assertTrue(all(row['status']=='UNKNOWN' for row in goals.values()))

    def test_interval(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)/'proofs'
            windows.interval([114],100,out)
            audit = json.loads((out/'audit.json').read_text())
            self.assertEqual((audit['lean'],audit['nanoda']),('PASS','PASS'))
            self.assertIn('|z|≤100',audit['results']['114']['statement'])
            for mod in ['DivisorRange','CubeRange']:
                subprocess.run(['lean','-j2','-o',mod+'.olean',mod+'.lean'],cwd=out,env=ENV,check=True)
            controls = ('import CubeRange\nopen SignedCubes.Range Adynatos.DivisorRange\n'
                        'example : test 282 7=false := by decide +kernel\n'
                        'example : slice 282 (-5)=false := by decide +kernel\n'
                        'example : slice 27 3=false := by decide +kernel\n'
                        'example : check 4 1 3 6 830698 24=false := by decide +kernel\n'
                        'example : check 4 1 3 6 830698 25=true := by decide +kernel\n')
            subprocess.run(['lean','--stdin'],text=True,input=controls,cwd=out,env=ENV,check=True)

    def test_corruption(self):
        with tempfile.TemporaryDirectory() as tmp:
            for mod in ['Forced','Sweep']:
                src = ROOT/'lean'/(mod+'.lean')
                shutil.copy(src,tmp)
                subprocess.run(['lean','-j2','-o',mod+'.olean',src.name],cwd=tmp,env=ENV,check=True)
            plan = forced.sweep(3,1240)
            prop,pf = forced.emit({'aaa':1,'bbb':1,'':-1240},'ab',plan)
            src = ('import Sweep\nset_option maxHeartbeats 0\nexample : '+prop+' := by\n  '+
                   pf.replace('\n','\n  ')+'\n')
            for old,new in [('', ''),('rows:=[5]','rows:=[]'),('rows:=[5]','rows:=[4]'),
                            ('(e:=3)','(e:=2)')]:
                trial = src.replace(old,new)
                proc = subprocess.run(['lean','--stdin'],text=True,input=trial,cwd=tmp,
                                      env=ENV,capture_output=True)
                self.assertEqual(proc.returncode,int(bool(old)),proc.stdout)
                if old:
                    self.assertIn('decide',proc.stdout)


if __name__=='__main__':
    unittest.main()
