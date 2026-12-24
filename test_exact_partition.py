"""Coverage, both divisor orders, exact roots, and attempts to overstate a proof."""
from itertools import product
import json
from pathlib import Path
import shutil
import tempfile
import unittest

from theorems import ROOT,tool_env
import exact_partition as partition
from leanpipe import certify


def examples():
    return json.loads((ROOT/'benchmarks/exact_partition.json').read_text())


class PartitionTests(unittest.TestCase):
    def test_discovery(self):
        cases = examples()
        p = cases['pell_product']
        c = partition.plan(p)
        self.assertEqual((c['shear'],c['radius'],c['complete']),(1,26,True))
        self.assertFalse(partition.plan(p,radius=25)['complete'])
        self.assertTrue(partition.plan(cases['quartic_product'])['complete'])
        for key,s,b,a in [('represented_pell',4,2,1),('represented_quartic',2,1,1)]:
            p = cases[key]
            self.assertEqual(partition.value(p,s=s,b=b,a=a),0)
            c = partition.plan(p)
            self.assertFalse(c['complete'])
            d = b+c['shear']*a
            q = (s+d//2)//d
            self.assertIn((s,d,q,a),partition.survivors(c,s-q*d))

    def test_half_open_and_cofactors(self):
        for n in range(1,151):
            got = list(partition.divisors(n))
            self.assertEqual(sorted(got),[i for i in range(1,n+1) if n%i==0])
        for a,b,s in product(range(1,4),range(1,6),range(1,8)):
            if a>b:
                continue
            n = b*(s*s-2*a*a)
            cert = partition.plan({'bss':1,'aab':-2,'':-n},radius=5)
            q,r = divmod(s+b//2,b)
            r -= b//2
            self.assertFalse(cert['complete'])
            self.assertLess(cert['radius'],abs(r))
            self.assertIn((s,b,q,a),partition.survivors(cert,r))


ENV = tool_env()


@unittest.skipUnless(all(shutil.which(x,path=ENV['PATH']) for x in
                         ('lean','leanexport','nanoda_bin')),'Lean and Nanoda required')
class PartitionProofs(unittest.TestCase):
    def test_proof_and_controls(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)/'proofs'
            results = partition.submit(examples(),out)
            for tag,status in results.items():
                self.assertEqual(status,'UNKNOWN' if tag.startswith('represented') else 'PROVED')
            report = json.loads((out/'audit.json').read_text())
            self.assertEqual((report['lean'],report['nanoda']),('PASS','PASS'))
            self.assertEqual(set(json.loads((out/'obligations.json').read_text())),
                             {'represented_pell','represented_quartic'})
            # Change both the asserted band and the kernel check after search.
            p = examples()['represented_pell']
            prop,proof = partition.emit(p,partition.plan(p))
            self.assertIn('(0:ℤ) < |',prop)
            self.assertIn('(R:=0)',proof)
            forged = ('Bad',prop.replace('(0:ℤ) < |','(1:ℤ) < |'),proof.replace('(R:=0)','(R:=1)'))
            libs = {m:ROOT/'lean'/(m+'.lean') for m in ['Reduction','Sieve','Rules','ExactPartition']}
            with self.assertRaisesRegex(RuntimeError,'lean failed'):
                certify({},Path(tmp)/'bad',libs,{'tampered':forged},{})
