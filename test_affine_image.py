"""Image equivalence, including singular matrices and nontrivial indices."""
from itertools import product
import json
from pathlib import Path
from random import Random
import shutil
import tempfile
import unittest

from research.known_cubics import images
from affine_image import discover
from leanpipe import certify, tool_env
from pure_order import norm
from recheck import recheck


def dot(x,y):
    return sum(a*b for a,b in zip(x,y,strict=True))


def apply(matrix,x,offset):
    return tuple(dot(row,x)+b for row,b in zip(matrix,offset,strict=True))


TOOLS = all(shutil.which(x,path=tool_env()['PATH']) for x in
            ('lean','leanexport','nanoda_bin'))


class IntegralImage(unittest.TestCase):
    def test_domain(self):
        for matrix,offset in [([],[]),([[]],[1]),([[2]],[]),([[1],[1,2]],[3,4]),
                              ([[True]],[1]),([[2]],[0.2])]:
            with self.assertRaises(ValueError):
                discover(matrix,offset)
        full = discover([[1]],[3])
        self.assertTrue(full.accepts([-10000]))
        for point in ([],[1,2],[True],[1.0]):
            with self.assertRaises(ValueError):
                full.accepts(point)

    def test_inverse(self):
        rng = Random(5413)
        for m,n,r in product(range(1,6),range(1,6),range(12)):
            M = [[rng.randrange(-9,10) for _ in range(n)] for _ in range(m)]
            if r%3==0:
                M[-1] = [r*t for t in M[0]]
            b = [rng.randrange(-8,9) for _ in range(m)]
            model = discover(M,b)
            y = apply(M,[rng.randrange(-100,101) for _ in range(n)],b)
            self.assertTrue(model.accepts(y))
            for z in (y,tuple(t+1 for t in y),tuple(b)):
                v = [(dot(row,z)+c)//d for d,row,c in model.pivots]
                x = [dot(row,v) for row in model.inverse]
                self.assertEqual(model.accepts(z),apply(M,x,b)==z)
                self.assertEqual(model.preimage(z),tuple(x) if model.accepts(z) else None)

    def test_index_and_rank(self):
        line = discover([[2,4],[4,8]],[1,0])
        self.assertTrue(line.accepts((-1,-4)))
        self.assertFalse(line.accepts((2,2)))  # On the rational line only.
        self.assertFalse(line.accepts((-1,4)))
        constant = discover([[0,0],[0,0]],[1,-1])
        self.assertEqual(constant.preimage((1,-1)),(0,0))
        self.assertIsNone(line.preimage((2,2)))
        self.assertTrue(constant.accepts((1,-1)))
        self.assertFalse(constant.accepts((-1,1)))

    def test_separate(self):
        models = images.images()
        for side,rows in ((True,images.LEFT),(False,images.RIGHT)):
            keys = set()
            for a,b in rows:
                self.assertEqual(models['first'].accepts(a),side)
                self.assertEqual(models['second'].accepts(b),not side)
                self.assertEqual(norm(2,*a),norm(10,*b))
                keys.add((tuple(x%5 for x in a),tuple(x%9 for x in b)))
            self.assertEqual(keys,set(images.shadows.requests()))

    @unittest.skipUnless(TOOLS,'Lean and Nanoda required')
    def test_unrelated_maps(self):
        examples = [([[2,4],[4,8]],[1,0]),([[0,0],[0,0]],[1,-1]),
                    ([[4,-2],[6,3],[10,1]],[2,7,-4]),([[1,-1,5]],[9])]
        claims = {}
        for i,model in enumerate(examples):
            statement,proof = discover(*model).lean()
            claims[str(i)] = (f'Check.lattice{i}',statement,proof.replace('\n','\n  '))
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)/'proofs'
            libs = {'PureRing':images.shadows.ROOT/'lean'/'PureRing.lean'}
            audit = certify(examples,out,libs,claims,{})
            self.assertEqual((audit['lean'],audit['nanoda']),('PASS','PASS'))

    @unittest.skipUnless(TOOLS,'Lean and Nanoda required')
    def test_export(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)/'proofs'
            audit = images.run(out)
            self.assertEqual((audit['lean'],audit['nanoda']),('PASS','PASS'))
            self.assertEqual(len(audit['roots']),9)
            self.assertEqual(json.loads((out/'obligations.json').read_text()),
                             dict(method_limit=['primeC'],cubic_refutations=[]))
            recheck(out,quiet=True)

    @unittest.skipUnless(TOOLS,'Lean and Nanoda required')
    def test_same_residues_wrong_side(self):
        models = images.images()
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)/'proofs'
            libs = images.libraries(tmp,models,left=images.RIGHT)
            with self.assertRaisesRegex(RuntimeError,'OneSide.lean'):
                certify({},out,libs,images.claims(models),{},nanoda=False)
            self.assertFalse(out.exists())
