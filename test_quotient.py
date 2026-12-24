"""Variable divisors, integral moves, and independent kernel checks."""
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from theorems import ROOT, search, tool_env
import jump
import quotient
import tangent


class QuotientTests(unittest.TestCase):
    def test_lift(self):
        d = {'ab':4,'':-1}
        f = {'aaaa':16,'aa':-8,'':1}
        plan = quotient.lift(d,f)
        self.assertEqual(plan['multiplier'],'bb')
        self.assertEqual(plan['remainder'],{'aa':1,'bb':1,'ab':-2})
        self.assertEqual(jump.multiply({'bb':1},f),
                         jump.add(plan['remainder'],jump.multiply(d,plan['correction'])))
        self.assertIsNone(quotient.lift({'ab':1,'':-1},f))
        self.assertIsNone(quotient.lift({'':1},f))

    def test_norm(self):
        p = {'aa':1,'bb':-34,'':1}
        plan = quotient.norm(p)
        self.assertEqual((plan['r'],plan['s'],plan['m']),(35,6,2))
        self.assertEqual(quotient.norm({'bb':-1,'aa':34,'':-1})['order'],[1,0])
        self.assertIsNone(quotient.norm(p,limit=5))
        self.assertIsNone(quotient.norm(p,base_limit=1))
        self.assertIsNone(quotient.norm({**p,'':9}))  # x=5, y=1
        self.assertIsNone(quotient.norm({'aa':1,'bb':1,'':1}))

    def test_quotient_cycle(self):
        p = {'aa':5,'bb':-41,'':4}
        self.assertIsNone(quotient.norm(p))
        plan = quotient.cycle(p)
        length = len(plan['initial']) + len(plan['loop'])
        self.assertTrue(plan['loop'])
        self.assertIsNone(quotient.cycle(p,limit=length-1))
        self.assertEqual(quotient.cycle(p,limit=length),plan)
        self.assertEqual(quotient.cycle({'aa':41,'bb':-5,'':-4}),
                         dict(plan,order=[1,0]))
        for x,y in [(0,1),(1,1),(3,2),(20,7)]:
            self.assertIsNone(quotient.cycle({**p,'':41*y*y-5*x*x}))
        # A long prefix with no repetition is not a proof.
        self.assertIsNone(quotient.cycle({'aa':1,'bb':-61,'':1}))  # (29718,3805)

    def test_cancelled_binder(self):
        x,y,z = (['var',i] for i in range(3))
        p = ['+',['-',['^',x,2],['*',34,['^',y,2]]],1]
        self.assertEqual(quotient.discover([p],[])['args'],[0,1])
        self.assertIsNone(quotient.discover([['+',p,['-',z,z]]],[]))

    def test_integral_step(self):
        for a,x,y in [((1,1,1),(34,7,-23),(28,19,-11)),
                      ((1,1,1),(6,-3,1),(4,5,1)),((1,2,-3),(2,5,4),(4,1,0))]:
            move = tangent.descend(a,x)
            d = move['denominator']
            self.assertNotEqual(d,0)
            self.assertEqual(move['image'],y)
            self.assertEqual(move['numerators'],tuple(d*(i-j) for i,j in zip(x,y)))
            self.assertEqual(tangent.form(a,x),tangent.form(a,y))
            self.assertLess(max(map(abs,y)),max(map(abs,x)))
        self.assertIsNone(tangent.descend((1,1,1),(0,0,0)))
        self.assertIsNone(tangent.descend((1,1,1),(1,1,1)))
        with self.assertRaises(ValueError):
            tangent.descend((1,1,1),(6.0,-3,1))

    def test_simultaneous_obstruction(self):
        a = (1,1,1)
        axes = tangent.axes(2)
        self.assertEqual(len(set(axes)),49)
        self.assertEqual(sum(sum(h)%3==0 for h in axes),16)
        for k in json.loads((ROOT/'targets.json').read_text()):
            cert = tangent.obstruction(a,k)
            x,m = cert['point'],cert['modulus']
            self.assertEqual((tangent.form(a,x)-k)%m,0)
            self.assertTrue(all(tangent.blocked(a,x,h,m) for h in axes))
        self.assertIsNone(tangent.obstruction(a,114,moduli=(3,9)))
        with self.assertRaises(ValueError):
            tangent.axes(0)


ENV = tool_env()


@unittest.skipUnless(all(shutil.which(x,path=ENV['PATH']) for x in
                         ('lean','leanexport','nanoda_bin')), 'requires both proof checkers')
class QuotientProofs(unittest.TestCase):
    def test_discovery(self):
        cases = json.loads((ROOT/'benchmarks/quotients.json').read_text())
        cases['nonmonic'] = '∀ u v : ℤ, 17*v^2 = 2*u^2+2 → False'
        cases['cycle'] = '∀ u v : ℤ, 41*v^2 = 5*u^2+4 → False'
        cases['control_cycle'] = '∀ u v : ℤ, 41*v^2 = 5*u^2+9 → False'  # (20,7)
        required = {'nonmonic','imo_2007_5','imo_1988_6','unit_product','negative_pell',
                    'shifted_norm','norm_221','cycle'}
        with tempfile.TemporaryDirectory() as tmp:
            audit = search(cases,3,Path(tmp)/'proofs')
        self.assertEqual((audit['lean'],audit['nanoda']),('PASS','PASS'))
        self.assertEqual(set(cases),set(audit['results']))
        self.assertEqual(audit['results']['cycle']['seed']['plan']['kind'],'cycle')
        for k,row in audit['results'].items():
            if k in required:
                self.assertEqual(row['status'],'PROVED',k)
                self.assertEqual(row['seed']['method'],'quotient')
                self.assertIn(row['seed']['name'],row['used'])
            elif k.startswith('control_'):
                self.assertEqual(row['status'],'UNKNOWN',k)

    def test_tampering(self):
        with tempfile.TemporaryDirectory() as tmp:
            for src in [ROOT/'lean/AdynatosCatalogue.lean',ROOT/'lean/Jump.lean',ROOT/'lean/Tangent.lean']:
                shutil.copy(src,tmp)
                subprocess.run(['lean','-o',src.stem+'.olean',src.name],cwd=tmp,env=ENV,check=True)
            a = (1,1,1)
            cert = tangent.obstruction(a,114)
            _,prop,proof = tangent.claim('trial',a,114,cert)
            example = 'example : '+prop+' := by\n  '+proof
            step = ('example : Adynatos.Tangent.ExampleStep (1,1,1) 27480 (34,7,-23) '
                    '(0,1,-1) (28,19,-11) := by decide +kernel')
            for case,valid in [(example+'\n'+step,True),
                               (example.replace(tangent.vector(cert['point']),'(0,0,0)'),False),
                               (step.replace('(28,19,-11)','(28,19,-12)'),False)]:
                source = 'import Tangent\nset_option maxHeartbeats 0\n'+case
                result = subprocess.run(['lean','--stdin'],text=True,input=source,cwd=tmp,
                                        env=ENV,capture_output=True)
                self.assertEqual(result.returncode==0,valid,result.stdout)
                if not valid:
                    self.assertIn('decide',result.stdout)


if __name__ == '__main__':
    unittest.main()
