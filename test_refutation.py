"""Exhaustiveness, scope isolation and native proof replay."""
from itertools import product
from pathlib import Path
import shutil
import tempfile
import unittest

from theorems import ROOT,search,tool_env
import finite_rules
import product_rules
from leanpipe import certify
from recheck import recheck
from refutation import Leaf,Split,counts,discover,render


class RefutationSearch(unittest.TestCase):
    def test_scoped_reuse(self):
        # The contradiction depends on keys 1 and 2, never on 0.
        tests = [('even',[1,2]),('odd',[1,2])]
        def reject(ctx):
            if 1 in ctx and 2 in ctx:
                return (ctx[1]+ctx[2]+1)%2
        plan = discover([0,1,2],lambda ctx,k:range(2),reject,support=lambda i:tests[i][1])
        self.assertEqual(plan.tree.key,1)
        self.assertGreater(plan.pruned,0)
        self.assertEqual(counts(plan.tree),(3,4))

    def test_budget_and_uncovered(self):
        for tests in [[],[('odd',[0])],[('mono',[0,1])]]:
            r = finite_rules.attempt(2,tests)
            self.assertIsNone(r.tree)
            self.assertEqual(r.reason,'uncovered branch')
        r = finite_rules.attempt(2,[('odd',[0]),('even',[0])],budget=1)
        self.assertEqual((r.reason,r.tree),('budget',None))
        with self.assertRaises(ValueError):
            render(r.tree)

    def test_boolean_controls(self):
        tests = [('one',[0,1,2]),('mono',[0,1]),('even',[0,2]),('odd',[1,2]),
                 ('one',[0,0]),('mono',[1,2]),('odd',[0])]
        for mask in range(1<<len(tests)):
            active = [t for i,t in enumerate(tests) if mask>>i&1]
            # Independent truth table for the entire three-bit universe.
            def truth(row):
                x,y,z = row
                return [x+y+z==1,x!=y,x==z,y!=z,False,y!=z,x==1]
            possible = any(all(v for i,v in enumerate(truth(row)) if mask>>i&1)
                           for row in product(range(2),repeat=3))
            self.assertEqual(finite_rules.attempt(2,active).tree is None,possible,mask)

    def test_signed_and_zero(self):
        for x,y,z in product(range(-3,4),repeat=3):
            _,r = product_rules.attempt(1,lambda _:x+y+z,lambda _:x*y*z,[0])
            self.assertIsNone(r.tree,(x,y,z))
        for n in [0,1,2,17,10**40]:
            self.assertEqual(product_rules.radius(n**3),n)
            if n:
                self.assertEqual(product_rules.radius(n**3-1),n-1)

    def test_boundary_control(self):
        for B,closed in [(2,True),(3,False)]:
            _,r = product_rules.attempt(3,lambda t:2*t,lambda t:t**3-3,range(-B,B+1))
            self.assertEqual(r.tree is not None,closed)

    def test_parameter_cover(self):
        # A generator must be replayable after the bound has consumed it.
        _,r = product_rules.attempt(1,lambda _:3,lambda _:1,iter([0]))
        self.assertIsNone(r.tree)
        for k in range(9):
            def project(budget):
                return product_rules.project(3,lambda t:2*t,lambda t:t**3-k,9,budget)
            self.assertEqual(project(0)[0],list(range(9)))
            survivors,tree = project(10000)
            self.assertEqual(len(tree.children),9-len(survivors))
            expected = {(x+y+z)%9 for x,y,z in product(range(9),repeat=3)
                        if (x**3+y**3+z**3)%9==k}
            self.assertEqual(set(survivors),expected)

    def test_combined_projections(self):
        for k in (3,4,5,6):
            gs = product_rules.projections(3,lambda t:2*t,lambda t:t**3-k,range(2,10))
            if k in (4,5):
                self.assertEqual([(m,keep) for m,keep,_ in gs],[(9,[])])
            else:
                t = 3 if k==3 else 0
                self.assertTrue(all(t%m in keep for m,keep,_ in gs))

    def test_invalid_inputs(self):
        for width,tests in [(0,[]),(True,[]),(2,[('bad',[1])]),(2,[('one',[])]),
                            (2,[None]),(2,[('odd',[-1])]),(2,[('one',[True])])]:
            with self.assertRaises(ValueError):
                finite_rules.attempt(width,tests)
        with self.assertRaises(ValueError):
            render(Leaf(-1))
        with self.assertRaises(ValueError):
            render(Split('invalid',()))


ENV = tool_env()
@unittest.skipUnless(all(shutil.which(x,path=ENV['PATH']) for x in
                         ('lean','leanexport','nanoda_bin')),'Lean and Nanoda required')
class RefutationProofs(unittest.TestCase):
    def test_checked_and_replayed(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)/'proof'
            report = finite_rules.prove(2,[('odd',[0]),('even',[0])],out)
            self.assertEqual((report['status'],report['lean'],report['nanoda']),('PROVED','PASS','PASS'))
            recheck(out,quiet=True)
            with self.assertRaisesRegex(RuntimeError,'empty directory'):
                finite_rules.prove(2,[('odd',[0])],out)
            other = Path(tmp)/'open'
            self.assertEqual(finite_rules.prove(2,[('odd',[0])],other)['status'],'UNKNOWN')
            self.assertFalse(other.exists())

    def test_native_search(self):
        cases = dict(fixed='a+b+c=42 → a*b*c=367567200',sign='a+b+c= -13 → a*b*c= -720720',
                     control='a+b+c=30 → a*b*c=1000',swap='c*a*b=720720 → a+b+c=13')
        with tempfile.TemporaryDirectory() as tmp:
            audit = search({k:f'∀ a b c : ℤ, {v} → False' for k,v in cases.items()},3,Path(tmp)/'proofs')
        self.assertEqual((audit['lean'],audit['nanoda']),('PASS','PASS'))
        for name,row in audit['results'].items():
            if name=='control':
                self.assertEqual(row['status'],'UNKNOWN')
            else:
                self.assertEqual(row['status'],'PROVED')
                self.assertEqual(row['seed']['method'],'product_rules')

    def test_erased_survivor(self):
        # The zero product permits every parameter. Start with keep=[0,1]
        # and attempt to drop 0 while supplying the same empty subtree.
        libs = {n:ROOT/'lean'/(n+'.lean') for n in
                ['Refutation','FiniteRules','ProductRules','ProjectionRules']}
        keep,tree = product_rules.project(1,lambda t:t,lambda t:0,2)
        self.assertEqual(keep,[0,1])
        prop = ('Adynatos.Refutation.check (Adynatos.Refutation.Product.projection '
                f'⟨1,fun t => t,fun _ => 0⟩ 2 [1]) [] {render(tree)} = true')
        with tempfile.TemporaryDirectory() as tmp, self.assertRaisesRegex(RuntimeError,'decide'):
            certify({},Path(tmp)/'bad',libs,{'bad':('Checked.bad',prop,'decide +kernel')},{})

    def test_missing_and_misapplied(self):
        # Delete one child. Then try reusing the x=0 rejection at x=1
        # on a problem where x=1 really is allowed. Both must fail in Lean.
        libs = {n:ROOT/'lean'/(n+'.lean') for n in ['Refutation','FiniteRules']}
        for tree in [Split(0,(Leaf(0),)),Split(0,(Leaf(0),Leaf(0)))]:
            claim = 'Checked.bad',*finite_rules.emit(2,[('odd',[0])],tree)
            with tempfile.TemporaryDirectory() as tmp, self.assertRaisesRegex(RuntimeError,'decide'):
                certify({},Path(tmp)/'bad',libs,{'bad':claim},{})
