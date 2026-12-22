"""Checks on discovery, reduction scope, and proof replay."""
from itertools import product
from pathlib import Path
import copy
import shutil
import tempfile
import unittest

import reduce_claims as batch
from theorems import ROOT, search, tool_env
import eliminate
import frames
import jump
import linear_patches
import reductions
from leanpipe import certify
from recheck import recheck


BASE = {'aaa':1,'bbb':1,'ccc':1,'':-114}
GROWTH = {'abc':5,'a':-2,'b':-2,'c':-2,'':-3}


class Discovery(unittest.TestCase):
    def test_symbolic_offset(self):
        for k in (1,2,-27,10000):
            move = {'a':{'a':1,'b':1,'':1},'b':{'b':1,'c':1,'':-2},'c':{'c':1,'':k}}
            p = jump.substitute(BASE,move)
            cert = reductions.plan(p)
            f = cert['frame']
            self.assertEqual(f['parameter'],jump.add({'a':1,'b':2,'c':2},{'':k-1}))
            self.assertEqual((cert['closed'],cert['B'],cert['band']),(False,13,[11,32]))
            self.assertEqual(len(reductions.remaining(cert)),2)
            self.assertEqual(f['rhs'],[-114,0,0,1])

    def test_polynomial_roots(self):
        for a,b,c in product(range(-3,4),repeat=3):
            roots = frames.zeros(a,b,c)
            expected = {x for x in range(-8,9) if a+b*x+c*x*x==0}
            if roots is None:
                self.assertEqual((a,b,c),(0,0,0))
            else:
                self.assertEqual(roots,expected)

    def test_frame_identity(self):
        # Vary signs and coefficients, including the orientation of the source.
        for p in (GROWTH,BASE,frames.scale(GROWTH,-3),frames.scale(BASE,-2)):
            f = next(frames.frames(p))
            a,b,c = f['factors']
            t = f['parameter']
            self.assertEqual(jump.add(jump.add(a,b),c),frames.compose(f['total'],t))
            prod = jump.multiply(a,jump.multiply(b,c))
            rhs = frames.compose(f['rhs'],t)
            self.assertEqual(frames.scale(p,f['multiplier']),jump.add(frames.scale(prod,f['scale']),rhs,-1))

    def test_controls(self):
        for k in (-9,-2,-1,1,2,3,6,9):
            cert = reductions.plan({**BASE,'':-k})
            self.assertFalse(cert['closed'])
        for w in (-1,0,2,4):
            p = jump.add({m:c for m,c in GROWTH.items() if m},{'':-w})
            self.assertFalse(reductions.plan(p)['closed'])
        self.assertIsNone(reductions.plan({'aa':1,'bb':1}))
        self.assertIsNone(reductions.plan({'aaa':1,'bbb':1,'ccc':1,'ab':1,'':7}))

    def test_multipliers(self):
        systems = [
            [{'ac':1,'bb':-34,'':1},{'c':1,'a':-1}],
            [{'aac':1,'c':2,'aaaa':-1,'aa':-2,'':-1,'ab':1,'aaa':-1},{'b':1,'aa':-1}],
            [{'abc':5,'d':-2,'':-3},{'d':1,'a':-1,'b':-1,'c':-1}]]
        for kind,ps in zip(('quotient','integrality','reductions'),systems):
            for rows in (ps,ps[::-1]):
                cert = eliminate.plan(rows)
                self.assertEqual(cert['rule']['kind'],kind)
                out = {}
                for p,m in zip(rows,cert['multipliers']):
                    out = jump.add(out,jump.multiply(m,p))
                self.assertEqual(out,frames.scale(cert['poly'],cert['scale']))
                self.assertTrue(all(cert['multipliers']))
                for p in rows:
                    self.assertIsNone(eliminate.plan([p]))

    def test_sparse_names(self):
        rows = [{'ad':1,'':1,'ee':-34},{'d':1,'a':-1}]
        claim,_ = eliminate.emit(rows,'ade',eliminate.plan(rows))
        self.assertTrue(claim.startswith('∀ a d e : ℤ,'))
        with self.assertRaises(ValueError):
            eliminate.emit(rows,'abc',eliminate.plan(rows))

    def test_mutations(self):
        cert = reductions.plan(BASE)
        for key in ('multiplier','scale'):
            wrong = copy.deepcopy(cert)
            wrong['frame'][key] += 1
            with self.assertRaises(ValueError):
                reductions.emit(BASE,'abc',wrong)
        cs = linear_patches.plan(GROWTH)
        cs[0]['slope'] += 1
        with self.assertRaises(ValueError):
            linear_patches.emit(GROWTH,cs)

    def test_validation(self):
        for bad in [{},{'key':[]},{'bad key':[BASE]},{'x':[{'a':True}]},{'x':[{'ba':1}]},
                    {'x':[{'a':0}]},{'x':[{'f':1}]},{'x':[{'a':2**64}]}]:
            with self.assertRaises(RuntimeError):
                batch.validate(bad)

    def test_no_proof(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)/'none'
            audit,goals = batch.submit({'label':[{'aa':1,'bb':-1}]},out)
            self.assertEqual((audit['roots'],goals['label']['status']),([], 'UNKNOWN'))
            self.assertFalse(out.exists())

    def test_complete_branch_set(self):
        goals = dict(p=dict(branches={'first':'X','second':'Y'}),q=dict(branches={}))
        proofs = dict(first=dict(status='PROVED',statement='X',theorem='a'))
        self.assertEqual(list(batch.completed(goals,proofs)),[])
        proofs['second'] = dict(status='PROVED',statement='X',theorem='b')
        self.assertEqual(list(batch.completed(goals,proofs)),[])
        proofs['second'].update(status='UNKNOWN',statement='Y')
        self.assertEqual(list(batch.completed(goals,proofs)),[])
        proofs['second']['status'] = 'PROVED'
        self.assertEqual(list(batch.completed(goals,proofs)),[('p',['a','b'])])

    def test_label_independence(self):
        _,claims,goals = batch.propose({'blind':[BASE],'other':[BASE],'k114':[GROWTH]})
        self.assertEqual(claims['reduce_blind'][1:],claims['reduce_other'][1:])
        self.assertEqual(set(goals),{'blind','other'})
        self.assertIn('exclude_k114',claims)
        self.assertIn('local_k114',claims)


ENV = tool_env()
@unittest.skipUnless(all(shutil.which(x,path=ENV['PATH']) for x in
                         ('lean','leanexport','nanoda_bin')),'Lean and Nanoda required')
class Replay(unittest.TestCase):
    def test_scopes(self):
        cases = dict(p=[GROWTH],q=[BASE],control=[{**BASE,'':-6}])
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)/'proof'
            audit,open_goals = batch.submit(cases,out)
            self.assertEqual((audit['lean'],audit['nanoda']),('PASS','PASS'))
            self.assertEqual(set(open_goals),{'q','control'})
            self.assertEqual(len(open_goals['q']['branches']),2)
            self.assertEqual(set(audit['results']),{'local_p','exclude_p','reduce_q','reduce_control'})
            recheck(out,quiet=True)

    def test_native(self):
        cases = dict(p='∀ x y z : ℤ, 5*x*y*z=2*(x+y+z)+3 → False',
                     q='∀ x y z : ℤ, x*z+1=34*y^2 → z=x → False',
                     control='∀ x y z : ℤ, x*z+1=2*y^2 → z=x → False')
        with tempfile.TemporaryDirectory() as tmp:
            audit = search(cases,3,Path(tmp)/'out')
        self.assertEqual((audit['lean'],audit['nanoda']),('PASS','PASS'))
        for key,method in [('p','reductions'),('q','eliminate')]:
            self.assertEqual(audit['results'][key]['status'],'PROVED')
            self.assertEqual(audit['results'][key]['seed']['method'],method)
        self.assertEqual(audit['results']['control']['status'],'UNKNOWN')

    def test_follow(self):
        cases = batch.read(ROOT/'research/reductions/composition.json')
        _,claims,goals = batch.propose(cases)
        self.assertEqual(list(claims),['reduce_chain'])
        self.assertEqual(len(goals['chain']['branches']),2)
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)/'proof'
            sides,joined = batch.follow(cases,out,goals,3)
            self.assertEqual((sides['proved'],sides['unknown']),(2,0))
            self.assertEqual(joined['roots'],['Checked.close_chain'])
            self.assertTrue(joined['results']['chain']['statement'].endswith(' = 0 → False'))
            recheck(out/'closed',quiet=True)

    def test_unrelated_branch(self):
        plan = reductions.plan(BASE)
        prop,pf = reductions.conditional(BASE,plan)
        # Replacing the second obligation with the first leaves two
        # premises, but only one sign. Lean must reject the proof.
        pos,neg = reductions.remaining(plan)
        self.assertIn(neg,prop)
        bad = prop.replace(neg,pos)
        libs = {n:ROOT/'lean'/(n+'.lean') for n in [*reductions.MODULES,'FactorBand']}
        claim = 'Checked.bad',bad,pf.replace('\n','\n  ')
        with tempfile.TemporaryDirectory() as tmp, self.assertRaisesRegex(RuntimeError,'type mismatch|Type mismatch'):
            certify({},Path(tmp)/'out',libs,{'bad':claim},{})

    def test_forged_identity(self):
        # Bypass Python's plan validation. Lean must reject the false implication.
        p = reductions.plan(GROWTH)
        prop,proof = reductions.emit(GROWTH,'abc',p)
        bad = prop.replace('(-3)','(1)',1)
        self.assertNotEqual(bad,prop)
        libs = {n:ROOT/'lean'/(n+'.lean') for n in reductions.MODULES}
        claim = 'Checked.bad',bad,proof.replace('\n','\n  ')
        with tempfile.TemporaryDirectory() as tmp, self.assertRaisesRegex(RuntimeError,'linear_combination|ring'):
            certify({},Path(tmp)/'out',libs,{'bad':claim},{})
