"""Coverage, branch reuse and failure modes for finite alternatives."""
from itertools import product
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from theorems import ROOT, search, tool_env
import exhaustive
import jump
import patterns
import tangent
import tangent_cover
from pilots.three_cubes import primitive


class CaseSearch(unittest.TestCase):
    def test_signed_domain(self):
        for target in [29,-29]:
            poly = {'aaa':1,'bbb':1,'':-target}
            node = exhaustive.search(poly,[160],root=True)
            self.assertTrue(node['closed'])
            self.assertEqual(node['values'],[1,-1,29,-29])
            linear = jump.add({node['x']:1},node['f'],-1)
            self.assertEqual(jump.add(jump.multiply(linear,node['quotient']),
                                      {'':node['constant']}),poly)
            partial = exhaustive.search(poly,[2],root=True)
            self.assertFalse(partial['closed'])
            with self.assertRaisesRegex(ValueError,'unresolved'):
                exhaustive.emit(poly,'ab',partial)
        self.assertFalse(exhaustive.search({'aaa':1,'bbb':1},[160],root=True)['closed'])
        self.assertIsNone(exhaustive.discover([['^',['var',0],12]]))

    def test_integer_bounds(self):
        for a,b,n in product([1,3],range(-5,6),range(0,9)):
            node = exhaustive.squares({'aa':a,'a':b,'':-n},'a')
            roots = {x for x in range(-16,17) if a*x*x+b*x==n}
            self.assertTrue(roots<=set(node.get('values',[])))
        self.assertIsNone(exhaustive.squares({'aa':1,'bb':-1},'ab'))
        self.assertIsNone(exhaustive.squares({'aa':1,'ab':1,'bb':1},'ab'))

    def test_signed_root_bounds(self):
        # A double root meets the strict bound exactly one step too late
        # for the interval that omits it. A distant second root is allowed.
        for r,s in product(range(-6,7),repeat=2):
            poly = jump.multiply({'a':1,'':-r},{'a':1,'':-s})
            for plan in exhaustive.small_roots(poly,'a'):
                self.assertTrue({r,s}.intersection(plan['values']))
        poly = {'aa':1,'abb':1,'acc':1,'bb':1,'':10}
        plan = exhaustive.search(poly,[160],root=True)
        self.assertEqual((plan['rule'],plan['t'],plan['closed']),('smallRoot',4,True))
        self.assertFalse(exhaustive.search(poly,[2],root=True)['closed'])
        for term in ('aa','aaa','aab'):
            self.assertFalse(list(exhaustive.small_roots(jump.add(poly,{term:1}),'abc')))

    def test_vieta(self):
        poly = {'aa':1,'bb':1,'cc':-1,'abc':1,'':2}
        plan = exhaustive.vieta(poly,[160])
        self.assertTrue(plan['closed'])
        self.assertEqual(plan['bounds'],dict(a=4,b=4,c=4))
        self.assertEqual(len(plan['children']),21)
        partial = exhaustive.vieta(poly,[2])
        self.assertFalse(partial['closed'])
        with self.assertRaisesRegex(ValueError,'unresolved'):
            exhaustive.emit(poly,'abc',partial)
        for extra in ({'aa':2},{'ab':1},{'abbc':1}):
            self.assertIsNone(exhaustive.vieta({**poly,**extra},[160]))
        # A true equation at the strict threshold must keep an open branch.
        self.assertFalse(exhaustive.vieta({'aa':1,'bb':1,'cc':1,'abc':1,'':16},[160])['closed'])

    def test_vieta_budget(self):
        poly = {'aa':1,'bb':1,'cc':1,'abc':-1,'':158}
        # Threshold seven needs thirteen signed values on each of three axes.
        self.assertIsNone(exhaustive.vieta(poly,[38]))
        budget = [39]
        plan = exhaustive.vieta(poly,budget)
        self.assertTrue(plan['closed'])
        self.assertEqual((len(plan['children']),budget[0]),(39,0))
        # A squared coordinate can use the larger threshold independently.
        pair = {'aa':1,'bb':1,'cc':1,'aabc':-1,'':354}
        self.assertEqual(exhaustive.vieta(pair,[160])['bounds'],dict(a=7,b=3,c=3))

    def test_primitive_split(self):
        for d in (3,5,7):
            poly = {'u'*d:1,'v'*d:1}
            plan = exhaustive.primitive_split(poly)
            self.assertEqual((plan['r'],plan['c'],plan['n']),(-1,d,d-1))
            linear = {'u':1,'v':1}
            self.assertEqual(jump.multiply(linear,plan['q']),poly)
            self.assertEqual(jump.add(jump.multiply(linear,plan['t']),{'v'*(d-1):d}),plan['q'])
        self.assertIsNone(exhaustive.primitive_split({'uu':1,'vv':1}))
        self.assertIsNone(exhaustive.primitive_split({'uu':1,'uv':2,'vv':1}))
        for k in (3,6,24):
            self.assertIsNone(primitive.plan(k))
        for k in json.loads((ROOT/'targets.json').read_text()):
            self.assertEqual(len(primitive.plan(k)['exceptions']),3)

    def test_every_cell(self):
        a = (1,1,1)
        for k in [*json.loads((ROOT/'targets.json').read_text()),282]:
            plan = patterns.search(a,k)
            u,w = plan['views']
            m = plan['modulus']
            def label(v,x):
                p = v['p']
                return sum(1<<i for i,t in enumerate(x) if not t%p) if v['zeros'] else x[0]%p
            self.assertEqual({(label(u,x),label(w,x)) for x in plan['points']},
                             set(product(u['labels'],w['labels'])))
            for x in plan['points']:
                self.assertNotEqual(tangent.form(a,x),k)
                self.assertEqual((tangent.form(a,x)-k)%m,0)
                self.assertTrue(all(tangent.blocked(a,x,h,m) for h in tangent.axes(2)))
        self.assertEqual(tangent.form(a,(-5,4,7)),282)
        self.assertEqual(tangent_cover.search(282)['remaining'],[])
        self.assertIsNone(patterns.search(a,114,moduli=((2,2),(2,4))))


ENV = tool_env()


@unittest.skipUnless(all(shutil.which(x,path=ENV['PATH']) for x in
                         ('lean','leanexport','nanoda_bin')), 'requires both proof checkers')
class CaseProofs(unittest.TestCase):
    def test_end_to_end(self):
        cases = json.loads((ROOT/'benchmarks/exhaustive.json').read_text())
        cases['two_norms'] = '∀ x y u v : ℤ, (x^2-34*y^2+1)*(u^2+17-221*v^2)=0 → False'
        cases['control_norms'] = cases['two_norms'].replace('+1)', '+9)')
        cases['signed_root'] = '∀ u v w : ℤ, -u^2+u*(v^2+w^2)-v^2-10=0 → False'
        # u=3, v=3, w=0 solves the neighboring equation.
        cases['control_signed_root'] = cases['signed_root'].replace('-10=', '-9=')
        cases['triple'] = '∀ x y z : ℤ, 2+x^2+y^2+2*x*y*z+z^2=0 → False'
        cases['pair'] = '∀ x y z : ℤ, 3+x^2+y^2+2*x^2*y*z+z^2=0 → False'
        # The controls have witnesses (2,2,-2) and (2,1,-1).
        cases['control_triple'] = cases['triple'].replace('2+x', '4+x')
        cases['control_pair'] = cases['pair'].replace('3+x', '2+x')
        cases['larger'] = '∀ x y z : ℤ, x^2+y^2+z^2-x*y*z+158=0 → False'
        cases['wider'] = '∀ x y z : ℤ, x^2+y^2+z^2-x^2*y*z+26=0 → False'
        # Witnesses (3,13,13) and (2,4,4).
        cases['control_larger'] = cases['larger'].replace('158=', '160=')
        cases['control_wider'] = cases['wider'].replace('26=', '28=')
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)/'proofs'
            audit = search(cases,3,out)
            trace = json.loads((out/'exhaustive.json').read_text())
        self.assertEqual((audit['lean'],audit['nanoda']),('PASS','PASS'))
        for key,row in audit['results'].items():
            if key.startswith('control_'):
                self.assertEqual(row['status'],'UNKNOWN',key)
                self.assertFalse(trace[key][0]['plan']['closed'],key)
                self.assertNotIn('seed',row)
            else:
                self.assertEqual(row['status'],'PROVED',key)
                self.assertEqual(row['seed']['method'],'exhaustive')
                self.assertIn(row['seed']['name'],row['used'])
        self.assertEqual([c['rule'] for c in trace['two_norms'][0]['plan']['children']],['norm','norm'])
        self.assertEqual(trace['signed_root'][0]['plan']['rule'],'smallRoot')
        self.assertEqual(trace['larger'][0]['plan']['bounds'],dict(a=7,b=7,c=7))
        self.assertIn(25,[c.get('m') for c in trace['wider'][0]['plan']['children']])
        self.assertEqual(trace['triple'][0]['plan']['axes'],'abc')
        self.assertEqual(trace['pair'][0]['plan']['axes'],'bc')

    def test_proper_cover(self):
        # The result must also hold on a level containing a real solution.
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)/'proofs'
            primitive.submit([114,282],out)
            audit = json.loads((out/'audit.json').read_text())
            self.assertEqual((audit['lean'],audit['nanoda']),('PASS','PASS'))
            self.assertEqual(audit['results']['114']['statement'],'SignedCubes.ProperCover 114')
            goals = json.loads((out/'obligations.json').read_text())
            self.assertEqual(goals['114']['status'],'UNKNOWN')
            self.assertEqual(goals['282']['status'],'UNKNOWN')

    def test_deleted_case(self):
        with tempfile.TemporaryDirectory() as tmp:
            for mod in ['lean/AdynatosCatalogue','lean/AdynatosResidues','lean/Jump','lean/Quotient','lean/Exhaustive',
                        'lean/Tangent','lean/TangentCover','lean/Patterns']:
                src = ROOT/(mod+'.lean')
                shutil.copy(src,tmp)
                subprocess.run(['lean','-j2','-o',src.stem+'.olean',src.name],cwd=tmp,env=ENV,check=True)
            trial = patterns.search((1,1,1),114)
            _,prop,proof = patterns.claim('trial',trial)
            src = ('import Patterns\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n'
                   'example : '+prop+' := by\n  '+proof+'\n'
                   'example : Adynatos.Coverage.signedTest (-29) [1,-1,29,-29]=true := by decide +kernel\n')
            altered = [src.replace(',29,-29]',',29]'),src.replace('true,[1, 2, 4]','true,[1, 2]',1),
                       src.replace(tangent.vector(trial['points'][0]),'(0,0,0)')]
            for case in [src,*altered]:
                proc = subprocess.run(['lean','--stdin'],text=True,input=case,cwd=tmp,
                                      env=ENV,capture_output=True)
                self.assertEqual(proc.returncode,int(case!=src),proc.stdout)
                if case!=src:
                    self.assertIn('decide',proc.stdout)


if __name__ == '__main__':
    unittest.main()
