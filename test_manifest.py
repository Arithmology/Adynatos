"""Manifest validation, faithful translation, search and input-bound replay."""
import gzip
import hashlib
import importlib.util
import json
from math import isqrt
from pathlib import Path
import shutil
import tempfile
import unittest

from declaration import compile_manifest, read
from manifest import check_types, compile_batch, manifest, prepare, verify
from theorems import ROOT, tool_env

EVEN = dict(version=1, unknowns={'a':'natural', 'b':'natural'},
            constraints=['even(a)', 'even(b)'], goal={'prove':'even(a + b)'})
PELL = dict(version=1, given={'d':34}, unknowns={'x':'integer','y':'integer'},
            constraints=['x^2-d*y^2=-1'], goal={'impossible':True})


class ManifestTests(unittest.TestCase):
    def test_compiler(self):
        row = compile_manifest(EVEN)
        self.assertEqual(row['compiled'],
                         '∀ v0 v1 : ℕ, (Even v0) → (Even v1) → (¬ (Even (v0 + v1))) → False')
        self.assertEqual(row['coordinates'][1], dict(object='b',indices=[],symbol='v1'))
        self.assertEqual(compile_manifest(PELL)['compiled'],
                         '∀ v0 v1 : ℤ, (((v0 ^ 2) - ((34 : ℤ) * (v1 ^ 2))) = (-(1 : ℤ))) → False')
        doc = dict(version=1, unknowns={'x':'positive_integer'}, given={'k':-2},
                   definitions={'q':{'value':'-x^2+k'}}, goal={'prove':'q<0'})
        self.assertEqual(compile_manifest(doc)['compiled'],
                         '∀ v0 : ℤ, (0 < v0) → (¬ (((-(v0 ^ 2)) + (-2 : ℤ)) < (0 : ℤ))) → False')

    def test_finite_domains(self):
        doc = dict(version=1, given={'I':'-1..n','n':4,'choices':[2,5]},
                   unknowns={'x':'I','y':'choices'}, goal={'prove':'divides(y,x^n) or x!=0'})
        self.assertEqual(compile_manifest(doc)['compiled'],
                         '∀ v0 v1 : ℤ, (-1 ≤ v0) → (v0 ≤ 4) → (v1 = (2 : ℤ) ∨ v1 = (5 : ℤ)) → '
                         '(¬ ((Dvd.dvd v1 (v0 ^ 4)) ∨ (v0 ≠ (0 : ℤ)))) → False')
        for domain in ['2..1','1..missing', [], [True], 'real', {'type':'function'}]:
            with self.subTest(domain=domain), self.assertRaises(ValueError):
                compile_manifest(dict(PELL, unknowns={'x':domain,'y':'integer'}))

    def test_invalid(self):
        for changes in [dict(version=True), dict(version=2), dict(statement='text'),
                        dict(budget=4), dict(goal={}), dict(goal={'count':'x'}),
                        dict(goal={'impossible':1}), dict(goal={'prove':'x=0','impossible':True}),
                        dict(unknowns={'x':'real'}), dict(unknowns={'x':'natural','y':'integer'}),
                        dict(given={'x':3}), dict(given={'d':True}), dict(constraints=[]),
                        dict(definitions={'f':{'value':'f+1'}}), dict(unknowns={'x)': 'integer'})]:
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                compile_manifest({**PELL, **changes})
        for expr in ['x^y=1', 'x^2^3=0', 'x^-1=0', 'x^33=0', 'a=0', 'x=0=1',
                     'x=0) → False', 'x=0\n#eval 1', 'x!=1 sorry', 'even(x)=1',
                     'x and y', 'x+(y=0)=0', 'prime(x)', 'x/2=0', 'not x', 'x^2', '']:
            with self.subTest(expr=expr), self.assertRaises(ValueError):
                compile_manifest({**PELL, 'constraints':[expr]})
        for doc in [{}, {'a\n#eval':EVEN}, {'a':EVEN,'b':{}}]:
            with self.assertRaises(ValueError):
                compile_batch(doc)

    def test_duplicate_json(self):
        with tempfile.TemporaryDirectory() as tmp:
            file = Path(tmp)/'case.json'
            file.write_text('{"goal":{"prove":"x","prove":"y"}}')
            with self.assertRaisesRegex(ValueError, 'duplicate'):
                read(file)

    def test_yaml(self):
        path = ROOT/'benchmarks/even.yaml'
        if importlib.util.find_spec('yaml') is None:
            with self.assertRaisesRegex(ValueError, 'PyYAML'):
                read(path)
            return
        self.assertEqual(read(path), EVEN)
        with tempfile.TemporaryDirectory() as tmp:
            file = Path(tmp)/'case.yaml'
            for text in ['x: {a: 1, a: 2}', 'x: &x [*x]', 'x: !!int 1', 'x: 1\n---\ny: 2']:
                file.write_text(text)
                with self.assertRaises(ValueError):
                    read(file)

    def test_frozen_batch(self):
        batches = {}
        for name, digest in [
            ('impossible100', '8cd16f9366855e5dd47ad1ac2158319ad5f5a3a6c34c64e9448d4a032e902672'),
            ('transfer100', '98a02129b98578fa9c4101f692f02bff9b81e659b65b37f9bba9ef96b0c0eb37'),
        ]:
            path = ROOT/'benchmarks'/(name+'.json')
            self.assertEqual(hashlib.sha256(path.read_bytes()).hexdigest(), digest)
            batches[name] = read(path)
            cases, targets = prepare(batches[name])
            self.assertEqual((len(targets), len(set(cases.values()))), (100,100))
        original, transfer = batches['impossible100'], batches['transfer100']
        shared = original.keys() & transfer.keys()
        self.assertEqual(len(shared), 20)
        for key in shared:
            self.assertEqual(original[key], transfer[key])

    def test_negative_pell_reference(self):
        # Independent continued fractions. No search code or certificates are used.
        docs = read(ROOT/'benchmarks/impossible100.json')
        found = []
        for d in range(35, 675):
            if any(d % (p*p) == 0 or (d % p == 0 and p % 4 == 3) for p in range(2,d+1)):
                continue
            root = a = isqrt(d)
            m, q, period = 0, 1, 0
            while a != 2*root:
                m = q*a - m
                q = (d - m*m)//q
                a = (root + m)//q
                period += 1
            if period % 2 == 0:
                found.append(f'x^2-{d}*y^2=-1')
        self.assertEqual(len(found), 16)
        self.assertEqual(found, [v['constraints'][0] for k,v in docs.items() if k.startswith('pell_')])


@unittest.skipUnless(all(shutil.which(x,path=tool_env()['PATH']) for x in
                         ('lean','leanexport','nanoda_bin')), 'requires both proof checkers')
class ManifestProofs(unittest.TestCase):
    def test_batch_and_replay(self):
        # Counterexamples respectively (0,0), (5,1), (0,0) and (1,1,1).
        docs = {'sum':EVEN, 'norm':PELL,
                'odd_sum':dict(EVEN, goal={'prove':'odd(a+b)'}),
                'square':dict(PELL, constraints=['x^2-d*y^2=-9']),
                'origin':dict(PELL, constraints=['x^3+2*y^3=0']),
                'unit':dict(version=1, unknowns={v:'positive_integer' for v in 'abc'},
                            constraints=['a^2+b^2+c^2=3*a*b*c'],goal={'impossible':True})}
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)/'proof'
            audit = manifest(docs, out, batch=True)
            self.assertEqual(audit['roots'], ['AdynatosClaim_sum','AdynatosClaim_norm'])
            self.assertEqual(verify(docs, out, batch=True),
                             dict(valid=True,binding='against_input',proved=2,unknown=4))
            with self.assertRaisesRegex(ValueError, 'changed'):
                verify(dict(docs, norm=dict(PELL, given={'d':35})), out, batch=True)
            # Even a different declaration of the *same* proposition has a distinct target.
            raw = gzip.decompress((out/'proof.ndjson.gz').read_bytes())
            other = dict(docs, norm=dict(PELL, given={}, constraints=['x^2-34*y^2=-1']))
            self.assertEqual(prepare(other)[0], prepare(docs)[0])
            with self.assertRaisesRegex(ValueError, 'recompiled'):
                check_types(raw, prepare(other)[1], {})
            roots = dict(zip(audit['roots'], reversed(list(prepare(docs)[1])[:2])))
            with self.assertRaisesRegex(ValueError, 'different proposition'):
                check_types(raw, prepare(docs)[1], roots)
            inputs = out/'inputs.json'
            inputs.write_text(json.dumps({}))
            with self.assertRaisesRegex(ValueError, 'changed'):
                verify(docs, out, batch=True)
