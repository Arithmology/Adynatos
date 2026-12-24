"""Exercise generated descent proofs and distinguish a rational step from an integral one."""
import copy
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from theorems import ROOT, search, tool_env
import cubic
import dilation
import secant


class CubeWindowTests(unittest.TestCase):
    def test_both_branches_are_required(self):
        # w²+7=4u³ at (u,w)=(2,5) survives only the zero branch.
        self.assertIsNone(cubic.window(1,7))
        # w²+27=4u³ at (3,9) survives only the nonzero branch.
        self.assertIsNone(cubic.window(1,27))
        self.assertEqual(cubic.window(2,18),dict(a=2,b=18,L=3,M=2,V=1))
        self.assertIsNone(cubic.window(1,0))

    def test_witnesses(self):
        for x in range(1,9):
            for y in range(-5,6):
                n = x**3-y*y-y
                self.assertIsNone(cubic.search({'aaa':-1,'bb':1,'b':1,'':n}),(x,y))
        self.assertIsNone(cubic.discover([['^',['var',0],12]]))


class DilationTests(unittest.TestCase):
    def test_unproductive_prime(self):
        # Modulo 3 only b is forced, leaving the coefficient of c³ unchanged.
        poly = {'aaa':2,'bbb':1,'ccc':1,'abb':1,'bbc':2}
        self.assertEqual(dilation.forced(poly,'abc',3,3),{'b':0})
        plan = dilation.chain(poly,'abc',3)
        self.assertTrue(plan['closed'])
        self.assertEqual(plan['steps'][0]['modulus'],9)
        self.assertEqual(plan['scale'],{'a':3,'b':3,'c':3})

    def test_return_and_shift(self):
        plan = dilation.chain({'aaa':1,'bbbbbb':2,'cccccc':4},'abc',2)
        self.assertTrue(plan['closed'])
        self.assertEqual(plan['scale'],{'a':4,'b':2,'c':2})
        shifted = dilation.chain({'aaa':1,'aa':3,'a':3,'':1,'bbb':2,'ccc':4},'abc',2)
        self.assertTrue(shifted['closed'])
        self.assertEqual(shifted['shift'],{'a':1,'b':0,'c':0})

    def test_partial_chain_cannot_prove_descent(self):
        poly = {'aaa':1,'bbb':1,'ccc':1,'':-114}
        plan = dilation.chain(poly,'abc',3)
        self.assertEqual(len(plan['steps']),1)
        self.assertEqual(plan['steps'][0]['residues'],{'a':2,'b':2,'c':2})
        self.assertFalse(plan['closed'])
        with self.assertRaisesRegex(ValueError,'incomplete'):
            dilation.emit(poly,'abc',plan)
        # No modular solution is a different proof method.
        self.assertEqual(dilation.forced({'aaa':2,'':1},'a',2,2),{})

    def test_search_bounds(self):
        self.assertFalse(dilation.chain({'aaa':1,'bbb':2,'ccc':4},'abc',2,2)['closed'])
        self.assertIsNone(dilation.discover([['^',['var',0],12]]))

    def test_weights_and_malformed_anchors(self):
        weights = [2,-3,5]
        anchor = secant.search(weights,10,40,1,3)
        self.assertEqual(anchor,[1,1,-1,1])
        self.assertFalse(secant.contracts(weights,10,40,[1,1,1,1]))
        self.assertFalse(secant.contracts(weights,10,1,anchor))
        self.assertIsNone(secant.search([1,1,1],114,205,5))
        with self.assertRaises(ValueError):
            secant.search([0,1,1],10,40)

    def test_all_anchors(self):
        for k in json.loads((ROOT/'targets.json').read_text()):
            anchor = secant.search([1,1,1],k,205)
            self.assertIsNotNone(anchor,k)
            d,*p = anchor
            self.assertEqual(sum(v**3 for v in p),k*d**3)
            self.assertTrue(secant.contracts([1,1,1],k,205,anchor))


ENV = tool_env()


@unittest.skipUnless(all(shutil.which(x,path=ENV['PATH']) for x in
                         ('lean','leanexport','nanoda_bin')), 'requires both proof checkers')
class CubicProofTests(unittest.TestCase):
    def test_shifted_cube(self):
        cases = {
            'scaled': '∀ x y : ℤ, 2*(x+y)^2+2*(x+y)+5=(x+1)^3 → False',
            # Witness (1,0).
            'control': '∀ x y : ℤ, 2*(x+y)^2+2*(x+y)+4=(x+1)^3 → False',
        }
        with tempfile.TemporaryDirectory() as tmp:
            report = search(cases,3,Path(tmp)/'proofs')
        self.assertEqual((report['lean'],report['nanoda']),('PASS','PASS'))
        row = report['results']['scaled']
        self.assertEqual(row['status'],'PROVED')
        self.assertEqual(row['seed']['method'],'cubic')
        self.assertIn(row['seed']['name'],row['used'])
        self.assertEqual(report['results']['control']['status'],'UNKNOWN')
        self.assertNotIn('seed',report['results']['control'])

    def test_discovered_proofs_and_controls(self):
        cases = json.loads((ROOT/'benchmarks/dilation.json').read_text())
        cases['refined'] = '∀ x y z : ℤ, 2*x^3+y^3+z^3+x*y^2+2*y^2*z=0 → x≠0 → False'
        # Witness (1,0,-1).
        cases['control_refined'] = '∀ x y z : ℤ, 2*x^3+y^3+2*z^3+x*y^2+2*y^2*z=0 → x≠0 → False'
        with tempfile.TemporaryDirectory() as tmp:
            report = search(cases,3,Path(tmp)/'proofs')
            self.assertEqual((report['lean'],report['nanoda']),('PASS','PASS'))
            for name,row in report['results'].items():
                if name.startswith('control_'):
                    self.assertEqual(row['status'],'UNKNOWN',name)
                else:
                    self.assertEqual(row['status'],'PROVED',name)
                    self.assertEqual(row['seed']['method'],'dilation')
                    self.assertIn(row['seed']['name'],row['used'])
            # Even a valid seed must not close a false conclusion.
            self.assertTrue(report['results']['control_translated']['seed']['plan']['closed'])

    def test_reject_false_certificates(self):
        poly = {'aaa':1,'bbb':2,'ccc':4}
        plan = dilation.chain(poly,'abc',2)
        bad = copy.deepcopy(plan)
        bad['steps'][0]['residues']['a'] = 1
        with tempfile.TemporaryDirectory() as tmp:
            for src in [ROOT/'lean/AdynatosCatalogue.lean',ROOT/'lean/AdynatosResidues.lean',ROOT/'lean/Jump.lean',
                        ROOT/'lean/Dilation.lean',ROOT/'lean/Secant.lean']:
                shutil.copy(src,tmp)
                subprocess.run(['lean','-o',src.stem+'.olean',src.name],cwd=tmp,env=ENV,check=True)
            for test,expected in [(plan,0),(bad,1)]:
                prop,pf = dilation.emit(poly,'abc',test)
                text = 'import Dilation\nset_option maxHeartbeats 0\nexample : '+prop+' := by\n  '
                run = subprocess.run(['lean','--stdin'],input=text+pf.replace('\n','\n  '),
                                     text=True,cwd=tmp,env=ENV,capture_output=True)
                self.assertEqual(run.returncode,expected,run.stdout)
                if expected:
                    self.assertIn('decide',run.stdout)
            # A rational point alone gives no height certificate.
            for floor,expected in [(205,0),(5,1)]:
                text = ('import Secant\nexample : Adynatos.Secant.Anchor 1 1 1 114 '+
                        str(floor)+' 6 27 14 13 := by decide +kernel')
                run = subprocess.run(['lean','--stdin'],input=text,text=True,cwd=tmp,
                                     env=ENV,capture_output=True)
                self.assertEqual(run.returncode,expected,run.stdout)


if __name__ == '__main__':
    unittest.main()
