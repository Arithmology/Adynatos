"""Regression tests for the conjecture, certificate and shared proof search."""
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from theorems import ROOT, search, tool_env
import jump


class JumpTests(unittest.TestCase):
    def test_equation_orientation_and_order(self):
        # d*x*y*z = x²+y²+z² with d in the first binder.
        x, y, z, d = (['var',i] for i in [3,1,2,0])
        lhs = ['*',d,['*',x,['*',y,z]]]
        rhs = ['+',['^',x,2],['+',['^',z,2],['^',y,2]]]
        for l,r in [(lhs,rhs),(rhs,lhs)]:
            seed = jump.discover([['-',l,r]])
            self.assertEqual(seed['args'][0], 0)
            self.assertEqual(set(seed['args'][1:]), {1,2,3})
            self.assertEqual(seed['plan']['lower'],4)

    def test_unsupported(self):
        self.assertIsNone(jump.search({'aa':1,'bb':2,'abk':-1},'ab'))
        self.assertIsNone(jump.search({'aaa':1,'bbb':1,'abk':-1},'ab'))
        self.assertIsNone(jump.discover([['^',['var',0],31]]))
        self.assertIsNone(jump.search({'aa':1,'bb':1,'k':1},'ab'))
        self.assertIsNone(jump.search({'aa':1,'bb':1,'abk':-1},'ab',limit=2))

    def test_boundary_kept(self):
        p = {'aa':1,'bb':1,'abk':-1,'k':-1}
        plan = jump.search(p,'ab')
        self.assertIsNone(plan['positive'])
        self.assertIn('→ ∃', jump.emit(p,'ab',plan)[0])


ENV = tool_env()


@unittest.skipUnless(all(shutil.which(x,path=ENV['PATH']) for x in
                         ('lean','leanexport','nanoda_bin')), 'requires both proof checkers')
class CooperationTests(unittest.TestCase):
    def test_proof_exchange(self):
        cases = {}
        for file in ('cooperation', 'descent'):
            cases.update(json.loads((ROOT/'benchmarks'/(file+'.json')).read_text()))
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)/'proofs'
            audit = search(cases,3,out)
            self.assertEqual((audit['lean'], audit['nanoda']), ('PASS','PASS'))
            rows = audit['results']
            for k, row in rows.items():
                self.assertEqual(row['status'], 'UNKNOWN' if k.startswith('control_') else 'PROVED', k)
            for k,low in [('quotient_square',2),('markov',4),('four_variables',5),('cross_terms',7)]:
                self.assertEqual(rows[k]['seed']['plan']['lower'],low)
                self.assertIn(rows[k]['seed']['name'], rows[k]['used'])
            self.assertIn('intermediate equality',rows['squeeze']['used'])
            self.assertIn('cases Or',rows['both_branches']['used'])
            self.assertIn('Adynatos.Residues.difference',rows['joint']['used'])

    def test_structured_proof_reuse(self):
        cases = json.loads((ROOT/'benchmarks/structured.json').read_text())
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)/'proofs'
            audit = search(cases,3,out,ROOT/'examples/structured')
            self.assertEqual((audit['lean'], audit['nanoda']), ('PASS','PASS'))
            rows = audit['results']
            self.assertEqual(rows['control_assignment']['status'], 'UNKNOWN')
            proof = rows['either_assignment']
            self.assertEqual(proof['status'], 'PROVED')
            self.assertEqual({n for n in proof['used'] if n.startswith('Certified.')},
                             {'Certified.result3','Certified.result4'})

    def test_tampered_expansion(self):
        poly = {'aa':1,'bb':1,'abk':-1,'k':-1}
        plan = jump.search(poly,'ab')
        plan['separation'][''] += 1
        prop, proof = jump.emit(poly,'ab',plan)
        with tempfile.TemporaryDirectory() as tmp:
            for src in [ROOT/'lean/AdynatosCatalogue.lean',ROOT/'lean/Jump.lean']:
                shutil.copy(src,tmp)
                subprocess.run(['lean','-o',src.stem+'.olean',src.name],cwd=tmp,env=ENV,check=True)
            source = ('import Jump\nset_option maxHeartbeats 0\nexample : '+prop+
                      ' := by\n  '+proof.replace('\n','\n  '))
            result = subprocess.run(['lean','--stdin'],text=True,input=source,cwd=tmp,
                                    env=ENV,capture_output=True)
            self.assertNotEqual(result.returncode,0)
            self.assertIn('unsolved goals',result.stdout)


if __name__ == '__main__':
    unittest.main()
