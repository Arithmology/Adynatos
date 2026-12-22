"""The search proposes an embedding, Lean rechecks every obligation."""
from itertools import product
from math import gcd
from pathlib import Path
import shutil
import tempfile
import unittest

from theorems import ROOT, norm_laws, paired_forms as p
from leanpipe import certify, tool_env


def poly(a,b,c,k):
    return {'aaa':a,'bbb':b,'ccc':c,'':-k}


def evaluate(columns,i,j=0):
    return tuple(a+b*i+c*j for a,b,c in zip(*columns,strict=True))


class PairDiscovery(unittest.TestCase):
    def test_exact(self):
        self.assertEqual(p.cube_root(-(10**35+1)**3),-10**35-1)
        self.assertIsNone(p.cube_root(10**105+1))
        self.assertEqual(p.direction(27,-4,2),(2,-1,3))
        self.assertIsNone(p.direction(27,-5,2))
        self.assertIsNone(p.bezout([(2,),(4,1)],2))  # Over F2 both vanish at zero.
        self.assertEqual(p.bezout([(2,),(3,)],0)[0][0]%3,2)

    def test_maps(self):
        for coeffs in [(125,85,68,2),(125,265,212,2),(5,9,10,12),
                       (848,500,1060,8),(-30,27,15,36),(9,262,131,12)]:
            plan = p.search(poly(*coeffs),norm_laws.LAWS)
            self.assertIsNotNone(plan,coeffs)
            d,e = plan['d'],plan['e']
            for row in product((-8,0,1,7),repeat=3):
                vs = [r+s*x for x,(r,s,_) in zip(row,plan['domain'],strict=True)]
                i,j,k = (row[axis] for axis in plan['axes'])
                a,b,c = evaluate(plan['left'],i)
                m = p.norm(d,a,b,c)
                n = p.norm(e,*evaluate(plan['right'],j,k))
                self.assertEqual(plan['content']*plan['scale']*(m-n),
                                 sum(a*x**3 for a,x in zip(coeffs,vs))-coeffs[3])
                def value(cs):
                    return sum(x*i**r for r,x in enumerate(cs))
                u,v,w = map(value,plan['adjugate'])
                self.assertEqual(u*(a*a-d*b*c)+v*(d*c*c-a*b)+w*(b*b-a*c),1)
                law = next(l for l in norm_laws.LAWS if l.module==plan['module'])
                self.assertEqual(plan['inv']*m+law.h*value(plan['cofactor']),1)

    def test_abstain(self):
        for row in [(125,355,284,2),(5,9,10,4),(1,1,1,114),(5,9,10,0)]:
            self.assertIsNone(p.search(poly(*row),norm_laws.LAWS))
        eq = poly(125,85,68,2)
        self.assertIsNone(p.search(eq,[]))
        self.assertIsNone(p.search(eq,norm_laws.LAWS,bound=1))
        self.assertIsNone(p.search(dict(eq,ab=1),norm_laws.LAWS))

    def test_predictors_on_units(self):
        from research.known_cubics import characters
        for law,first,second in [(norm_laws.LAWS[0],characters.plane,characters.derivative),
                                 (norm_laws.LAWS[1],characters.six,characters.two)]:
            for v in product(range(law.modulus),repeat=3):
                if gcd(law.h,p.norm(law.d,*v))==1:
                    self.assertEqual(law.first(*v),first(*v))
                if gcd(law.h,p.norm(law.e,*v))==1:
                    self.assertEqual(law.second(*v),second(*v))

    def test_imports(self):
        forbidden = {'Projection','IdealApplication','JointApplication','PrimeApplication',
                     'SurfaceReduction','Cases'}
        with tempfile.TemporaryDirectory() as work:
            for name,other in [('PairSix','PairTen'),('PairTen','PairSix')]:
                libs = norm_laws.libraries(work,[name])
                self.assertTrue({'PairLaw',name} <= set(libs))
                self.assertFalse((forbidden|{other}) & set(libs))
            with self.assertRaises(ValueError):
                norm_laws.libraries(work,['PrimeApplication'])

    @unittest.skipUnless(shutil.which('lean',path=tool_env()['PATH']),'Lean required')
    def test_false_character_fails_in_lean(self):
        # The real law reads zero. A corrupted Python predictor says one,
        # even though (0,1,0) solves the equation.
        law = p.Law(1,1,2,2,lambda *_:1,lambda *_:0,'localLaw','PairLaw')
        eq = poly(8,1,1,1)
        prop,proof = p.emit(eq,'abc',p.search(eq,[law],bound=2))
        proof = ('have localLaw : Adynatos.Pure.PairLaw.Cancels 1 1 2 2 (fun _ _ => 0) := by\n'
                 '  intro _ _ _ _ _ _\n  rfl\n'+proof).replace('\n','\n  ')
        libs = {m:ROOT/'lean'/(m+'.lean') for m in ['PureRing','PairedNorm','PairLaw']}
        with tempfile.TemporaryDirectory() as d:
            out = Path(d)/'evidence'
            with self.assertRaisesRegex(RuntimeError,'(?s)decide.*is false'):
                certify(eq,out,libs,{'fake':('Check.fake',prop,proof)},{},nanoda=False)
            self.assertFalse(out.exists())


if __name__=='__main__':
    unittest.main()
